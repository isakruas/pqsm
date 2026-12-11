// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// The operating system layer on Windows (10 version 1803 or later, for
// AF_UNIX sockets). See pqsm/os.hpp.
//
// Private files and directories carry an explicit, protected access control
// list that grants access to the user, SYSTEM and Administrators only (the
// counterpart of mode 0700/0600 with root), and the user as owner. Paths are
// UTF-8 and are passed to the wide (UTF-16) system calls.
#include "pqsm/os.hpp"

#include <windows.h>
#include <aclapi.h>
#include <afunix.h>
#include <fcntl.h>
#include <io.h>
#include <mstcpip.h>
#include <sddl.h>

#include <atomic>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <thread>

#include "pqsm/crypto.hpp"

#ifndef SIO_AF_UNIX_GETPEERPID
#define SIO_AF_UNIX_GETPEERPID _WSAIOR(IOC_VENDOR, 256)
#endif
#ifndef SIO_UDP_CONNRESET
#define SIO_UDP_CONNRESET _WSAIOW(IOC_VENDOR, 12)
#endif

namespace pqsm::os {

const short kPollIn = POLLIN, kPollOut = POLLOUT, kPollErr = POLLERR, kPollHup = POLLHUP;

namespace {

// ------------------------------------------------------------- utilities

std::wstring widen(const std::string& s) {
  if (s.empty()) return {};
  const int n = ::MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s.data(), static_cast<int>(s.size()), nullptr, 0);
  if (n <= 0) throw Error("invalid UTF-8 in path " + s, ERROR_NO_UNICODE_TRANSLATION, false);
  std::wstring w(static_cast<std::size_t>(n), L'\0');
  ::MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s.data(), static_cast<int>(s.size()), w.data(), n);
  return w;
}

std::string narrow(const wchar_t* w, std::size_t len) {
  if (len == 0) return {};
  const int n = ::WideCharToMultiByte(CP_UTF8, 0, w, static_cast<int>(len), nullptr, 0, nullptr, nullptr);
  std::string s(static_cast<std::size_t>(n > 0 ? n : 0), '\0');
  if (n > 0) ::WideCharToMultiByte(CP_UTF8, 0, w, static_cast<int>(len), s.data(), n, nullptr, nullptr);
  return s;
}
std::string narrow(const std::wstring& w) { return narrow(w.data(), w.size()); }

std::string messageOf(DWORD code) {
  wchar_t* buf = nullptr;
  const DWORD n = ::FormatMessageW(FORMAT_MESSAGE_ALLOCATE_BUFFER | FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS,
                                   nullptr, code, 0, reinterpret_cast<wchar_t*>(&buf), 0, nullptr);
  std::string s = n ? narrow(buf, n) : "error " + std::to_string(code);
  if (buf) ::LocalFree(buf);
  while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' ' || s.back() == '.')) s.pop_back();
  return s;
}

bool isNotFound(DWORD e) { return e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND; }

[[noreturn]] void failWith(const std::string& what, DWORD e) {
  throw Error(what + ": " + messageOf(e), static_cast<int>(e), isNotFound(e));
}
[[noreturn]] void fail(const std::string& what) { failWith(what, ::GetLastError()); }

struct Handle {
  HANDLE h = INVALID_HANDLE_VALUE;
  explicit Handle(HANDLE x) : h(x) {}
  Handle(const Handle&) = delete;
  Handle& operator=(const Handle&) = delete;
  ~Handle() {
    if (h && h != INVALID_HANDLE_VALUE) ::CloseHandle(h);
  }
  bool ok() const { return h && h != INVALID_HANDLE_VALUE; }
};

// ------------------------------------------------- identity and security

// The SIDs that a private object may grant access to.
struct Sids {
  std::vector<std::uint8_t> user;  // the process's user
  PSID system = nullptr;
  PSID admins = nullptr;
  bool user_is_admin = false;  // the token has Administrators enabled (elevated)
  PSID userSid() { return user.data(); }
};

Sids& sids() {
  static Sids s = [] {
    Sids r;
    HANDLE tok = nullptr;
    if (!::OpenProcessToken(::GetCurrentProcess(), TOKEN_QUERY, &tok)) fail("OpenProcessToken");
    Handle t(tok);
    DWORD len = 0;
    ::GetTokenInformation(tok, TokenUser, nullptr, 0, &len);
    std::vector<std::uint8_t> buf(len);
    if (!::GetTokenInformation(tok, TokenUser, buf.data(), len, &len)) fail("GetTokenInformation");
    const PSID u = reinterpret_cast<TOKEN_USER*>(buf.data())->User.Sid;
    r.user.resize(::GetLengthSid(u));
    ::CopySid(static_cast<DWORD>(r.user.size()), r.user.data(), u);
    SID_IDENTIFIER_AUTHORITY nt = SECURITY_NT_AUTHORITY;
    ::AllocateAndInitializeSid(&nt, 1, SECURITY_LOCAL_SYSTEM_RID, 0, 0, 0, 0, 0, 0, 0, &r.system);
    ::AllocateAndInitializeSid(&nt, 2, SECURITY_BUILTIN_DOMAIN_RID, DOMAIN_ALIAS_RID_ADMINS, 0, 0, 0, 0, 0, 0, &r.admins);
    BOOL member = FALSE;
    if (::CheckTokenMembership(nullptr, r.admins, &member)) r.user_is_admin = member != FALSE;
    return r;
  }();
  return s;
}

bool isTrusted(PSID sid) {
  Sids& s = sids();
  return ::EqualSid(sid, s.userSid()) || ::EqualSid(sid, s.system) || ::EqualSid(sid, s.admins);
}

// A security descriptor: owner = the user, protected DACL granting full
// access to the user, SYSTEM and Administrators (inherited by children),
// plus read access for Everyone when `open`.
class PrivateSd {
 public:
  explicit PrivateSd(bool open = false) {
    Sids& s = sids();
    SID_IDENTIFIER_AUTHORITY world = SECURITY_WORLD_SID_AUTHORITY;
    if (open) ::AllocateAndInitializeSid(&world, 1, SECURITY_WORLD_RID, 0, 0, 0, 0, 0, 0, 0, &everyone_);
    const DWORD size = sizeof(ACL) + 4 * (sizeof(ACCESS_ALLOWED_ACE) + SECURITY_MAX_SID_SIZE);
    acl_.resize(size);
    PACL acl = reinterpret_cast<PACL>(acl_.data());
    const DWORD inherit = OBJECT_INHERIT_ACE | CONTAINER_INHERIT_ACE;
    if (!::InitializeAcl(acl, size, ACL_REVISION) ||
        !::AddAccessAllowedAceEx(acl, ACL_REVISION, inherit, GENERIC_ALL, s.userSid()) ||
        !::AddAccessAllowedAceEx(acl, ACL_REVISION, inherit, GENERIC_ALL, s.system) ||
        !::AddAccessAllowedAceEx(acl, ACL_REVISION, inherit, GENERIC_ALL, s.admins) ||
        (everyone_ && !::AddAccessAllowedAceEx(acl, ACL_REVISION, inherit, GENERIC_READ | GENERIC_EXECUTE, everyone_)))
      fail("building an access control list");
    if (!::InitializeSecurityDescriptor(&sd_, SECURITY_DESCRIPTOR_REVISION) ||
        !::SetSecurityDescriptorOwner(&sd_, s.userSid(), FALSE) || !::SetSecurityDescriptorDacl(&sd_, TRUE, acl, FALSE) ||
        !::SetSecurityDescriptorControl(&sd_, SE_DACL_PROTECTED, SE_DACL_PROTECTED))
      fail("building a security descriptor");
    sa_.nLength = sizeof sa_;
    sa_.lpSecurityDescriptor = &sd_;
    sa_.bInheritHandle = FALSE;
  }
  ~PrivateSd() {
    if (everyone_) ::FreeSid(everyone_);
  }
  PrivateSd(const PrivateSd&) = delete;
  PrivateSd& operator=(const PrivateSd&) = delete;
  SECURITY_ATTRIBUTES* sa() { return &sa_; }
  PACL acl() { return reinterpret_cast<PACL>(acl_.data()); }

 private:
  PSID everyone_ = nullptr;
  std::vector<std::uint8_t> acl_;
  SECURITY_DESCRIPTOR sd_{};
  SECURITY_ATTRIBUTES sa_{};
};

Privacy privacyOfHandle(HANDLE h, const std::string& path) {
  PSID owner = nullptr;
  PACL dacl = nullptr;
  PSECURITY_DESCRIPTOR sd = nullptr;
  const DWORD rc = ::GetSecurityInfo(h, SE_FILE_OBJECT, OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION, &owner,
                                     nullptr, &dacl, nullptr, &sd);
  if (rc != ERROR_SUCCESS) failWith("reading the access control list of " + path, rc);
  std::unique_ptr<void, decltype(&::LocalFree)> free_sd(sd, &::LocalFree);
  Sids& s = sids();
  Privacy p;
  // Objects created by an elevated process are owned by Administrators.
  p.owned_by_user = owner && (::EqualSid(owner, s.userSid()) || (s.user_is_admin && ::EqualSid(owner, s.admins)));
  if (!dacl) {
    p.open_to_others = true;  // no DACL: full access for everyone
    return p;
  }
  for (DWORD i = 0; i < dacl->AceCount; ++i) {
    void* ace = nullptr;
    if (!::GetAce(dacl, i, &ace)) continue;
    auto* hdr = static_cast<ACE_HEADER*>(ace);
    if (hdr->AceType != ACCESS_ALLOWED_ACE_TYPE) {
      if (hdr->AceType == ACCESS_DENIED_ACE_TYPE || hdr->AceType == SYSTEM_AUDIT_ACE_TYPE) continue;
      p.open_to_others = true;  // object or callback ACEs: not produced by this program
      continue;
    }
    auto* a = static_cast<ACCESS_ALLOWED_ACE*>(ace);
    const PSID sid = reinterpret_cast<PSID>(&a->SidStart);
    if (a->Mask == 0 || isTrusted(sid)) continue;
    // CREATOR OWNER on an inherit-only entry applies to the creator of a child.
    SID_IDENTIFIER_AUTHORITY creator = SECURITY_CREATOR_SID_AUTHORITY;
    PSID creator_owner = nullptr;
    ::AllocateAndInitializeSid(&creator, 1, SECURITY_CREATOR_OWNER_RID, 0, 0, 0, 0, 0, 0, 0, &creator_owner);
    const bool is_creator = creator_owner && ::EqualSid(sid, creator_owner);
    if (creator_owner) ::FreeSid(creator_owner);
    if (is_creator && (hdr->AceFlags & INHERIT_ONLY_ACE)) continue;
    p.open_to_others = true;
  }
  return p;
}

// Opens `path` itself (a directory or a reparse point is not followed).
HANDLE openNoFollow(const std::wstring& path, DWORD access) {
  return ::CreateFileW(path.c_str(), access, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, nullptr,
                       OPEN_EXISTING, FILE_FLAG_OPEN_REPARSE_POINT | FILE_FLAG_BACKUP_SEMANTICS, nullptr);
}

Kind kindOfAttributes(DWORD attr) {
  if (attr & FILE_ATTRIBUTE_REPARSE_POINT) return Kind::kOther;
  if (attr & FILE_ATTRIBUTE_DIRECTORY) return Kind::kDirectory;
  if (attr & FILE_ATTRIBUTE_DEVICE) return Kind::kOther;
  return Kind::kRegular;
}

// Retries a file operation that antivirus or indexing software can make
// fail for a moment (sharing violations, access denied on a file being scanned).
template <class F>
bool retrying(F f) {
  for (int i = 0;; ++i) {
    if (f()) return true;
    const DWORD e = ::GetLastError();
    if (i >= 50 || (e != ERROR_SHARING_VIOLATION && e != ERROR_ACCESS_DENIED && e != ERROR_LOCK_VIOLATION)) {
      ::SetLastError(e);
      return false;
    }
    ::Sleep(20);
  }
}

// ---------------------------------------------------------- Winsock init

struct WinsockInit {
  WinsockInit() {
    WSADATA d;
    if (::WSAStartup(MAKEWORD(2, 2), &d) != 0) std::abort();
  }
  ~WinsockInit() { ::WSACleanup(); }
};
void ensureWinsock() { static WinsockInit init; }

}  // namespace

// ----------------------------------------------------------------- sockets

void initSockets() { ensureWinsock(); }

Socket openSocket(int family, int type) {
  ensureWinsock();
  const SOCKET s = ::WSASocketW(family, type, 0, nullptr, 0, WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT);
  if (s != INVALID_SOCKET && type == SOCK_DGRAM) {
    // Without this, an ICMP port unreachable for an earlier datagram makes
    // the next recvfrom fail with WSAECONNRESET.
    BOOL off = FALSE;
    DWORD ret = 0;
    ::WSAIoctl(s, SIO_UDP_CONNRESET, &off, sizeof off, nullptr, 0, &ret, nullptr, nullptr);
  }
  return s;
}

Socket acceptSocket(Socket listener, sockaddr* addr, socklen_t* len) {
  const SOCKET s = ::accept(listener, addr, len);
  if (s != INVALID_SOCKET) ::SetHandleInformation(reinterpret_cast<HANDLE>(s), HANDLE_FLAG_INHERIT, 0);
  return s;
}

void closeSocket(Socket s) noexcept {
  if (s != INVALID_SOCKET) ::closesocket(s);
}

void setNonBlocking(Socket s) {
  u_long one = 1;
  if (::ioctlsocket(s, FIONBIO, &one) != 0) failWith("ioctlsocket FIONBIO", static_cast<DWORD>(::WSAGetLastError()));
}

void setReuseAddress(Socket s) { setIntOption(s, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, 1); }

bool setIntOption(Socket s, int level, int name, int value) {
  return ::setsockopt(s, level, name, reinterpret_cast<const char*>(&value), sizeof value) == 0;
}

namespace {
// IPPROTO_TCP options of Windows 10 1709 and later (values of ws2ipdef.h).
#if defined(TCP_KEEPIDLE)
constexpr int kKeepIdle = TCP_KEEPIDLE;
#else
constexpr int kKeepIdle = 3;
#endif
#if defined(TCP_KEEPINTVL)
constexpr int kKeepIntvl = TCP_KEEPINTVL;
#else
constexpr int kKeepIntvl = 17;
#endif
#if defined(TCP_KEEPCNT)
constexpr int kKeepCnt = TCP_KEEPCNT;
#else
constexpr int kKeepCnt = 16;
#endif
std::optional<int> intOption(Socket s, int level, int name) {
  DWORD v = 0;  // SO_KEEPALIVE reads as a BOOL, the TCP options as a DWORD
  int len = sizeof v;
  if (::getsockopt(s, level, name, reinterpret_cast<char*>(&v), &len) != 0) return std::nullopt;
  return static_cast<int>(v);
}
}  // namespace

bool setKeepAlive(Socket s, const KeepAlive& k) {
  bool ok = setIntOption(s, SOL_SOCKET, SO_KEEPALIVE, 1);
  ok = setIntOption(s, IPPROTO_TCP, kKeepIdle, k.idle_s) && ok;
  ok = setIntOption(s, IPPROTO_TCP, kKeepIntvl, k.interval_s) && ok;
  ok = setIntOption(s, IPPROTO_TCP, kKeepCnt, k.count) && ok;
  return ok;
}

std::optional<KeepAlive> keepAliveOf(Socket s) {
  const auto on = intOption(s, SOL_SOCKET, SO_KEEPALIVE);
  const auto idle = intOption(s, IPPROTO_TCP, kKeepIdle);
  const auto intvl = intOption(s, IPPROTO_TCP, kKeepIntvl);
  const auto cnt = intOption(s, IPPROTO_TCP, kKeepCnt);
  if (!on || !*on || !idle || !intvl || !cnt) return std::nullopt;
  return KeepAlive{*idle, *intvl, *cnt};
}

namespace {
int clampLen(std::size_t n) { return n > static_cast<std::size_t>(INT_MAX) ? INT_MAX : static_cast<int>(n); }
}  // namespace

std::ptrdiff_t sendSome(Socket s, const void* p, std::size_t n) {
  return ::send(s, static_cast<const char*>(p), clampLen(n), 0);
}
std::ptrdiff_t recvSome(Socket s, void* p, std::size_t n) { return ::recv(s, static_cast<char*>(p), clampLen(n), 0); }
std::ptrdiff_t sendTo(Socket s, const void* p, std::size_t n, const sockaddr* to, socklen_t len) {
  return ::sendto(s, static_cast<const char*>(p), clampLen(n), 0, to, len);
}
std::ptrdiff_t recvFrom(Socket s, void* p, std::size_t n, sockaddr* from, socklen_t* len, bool nowait) {
  if (nowait) {
    WSAPOLLFD f{s, POLLIN, 0};
    if (::WSAPoll(&f, 1, 0) <= 0) {
      ::WSASetLastError(WSAEWOULDBLOCK);
      return -1;
    }
  }
  return ::recvfrom(s, static_cast<char*>(p), clampLen(n), 0, from, len);
}

int socketError() { return ::WSAGetLastError(); }
bool isInterrupted(int err) { return err == WSAEINTR; }
bool isWouldBlock(int err) { return err == WSAEWOULDBLOCK; }
bool isInProgress(int err) { return err == WSAEWOULDBLOCK || err == WSAEINPROGRESS; }
std::string errorText(int err) { return messageOf(static_cast<DWORD>(err)); }

int pendingError(Socket s) {
  int e = 0;
  int len = sizeof e;
  if (::getsockopt(s, SOL_SOCKET, SO_ERROR, reinterpret_cast<char*>(&e), &len) != 0) return ::WSAGetLastError();
  return e;
}

int poll(PollFd* fds, std::size_t n, int timeout_ms) {
  if (n == 0) {
    ::Sleep(timeout_ms < 0 ? INFINITE : static_cast<DWORD>(timeout_ms));
    return 0;
  }
  return ::WSAPoll(fds, static_cast<ULONG>(n), timeout_ms);
}

namespace {
sockaddr_un localAddress(const std::string& path) {
  sockaddr_un a{};
  if (path.size() >= sizeof a.sun_path) throw std::runtime_error("control socket path too long: " + path);
  a.sun_family = AF_UNIX;
  std::memcpy(a.sun_path, path.c_str(), path.size() + 1);
  return a;
}
}  // namespace

Socket listenLocal(const std::string& path) {
  const sockaddr_un a = localAddress(path);
  const Socket s = openSocket(AF_UNIX, SOCK_STREAM);
  if (s == INVALID_SOCKET) failWith("socket", static_cast<DWORD>(::WSAGetLastError()));
  removeLocal(path);  // a stale socket of a previous run (the state lock is held)
  // The socket file inherits the private access control list of the state
  // directory: only the user, SYSTEM and Administrators can connect.
  if (::bind(s, reinterpret_cast<const sockaddr*>(&a), sizeof a) != 0 || ::listen(s, 16) != 0) {
    const int e = ::WSAGetLastError();
    ::closesocket(s);
    failWith("cannot listen on " + path, static_cast<DWORD>(e));
  }
  try {
    setNonBlocking(s);
  } catch (...) {
    ::closesocket(s);
    throw;
  }
  return s;
}

Socket connectLocal(const std::string& path) {
  const sockaddr_un a = localAddress(path);
  const Socket s = openSocket(AF_UNIX, SOCK_STREAM);
  if (s == INVALID_SOCKET) failWith("socket", static_cast<DWORD>(::WSAGetLastError()));
  if (::connect(s, reinterpret_cast<const sockaddr*>(&a), sizeof a) != 0) {
    const int e = ::WSAGetLastError();
    ::closesocket(s);
    failWith("cannot connect to " + path + " (is the daemon running?)", static_cast<DWORD>(e));
  }
  return s;
}

bool peerIsSameUser(Socket s) {
  ULONG pid = 0;
  DWORD ret = 0;
  if (::WSAIoctl(s, SIO_AF_UNIX_GETPEERPID, nullptr, 0, &pid, sizeof pid, &ret, nullptr, nullptr) != 0) return false;
  Handle proc(::OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid));
  if (!proc.ok()) return false;
  HANDLE tok = nullptr;
  if (!::OpenProcessToken(proc.h, TOKEN_QUERY, &tok)) return false;
  Handle t(tok);
  DWORD len = 0;
  ::GetTokenInformation(tok, TokenUser, nullptr, 0, &len);
  std::vector<std::uint8_t> buf(len);
  if (!::GetTokenInformation(tok, TokenUser, buf.data(), len, &len)) return false;
  return ::EqualSid(reinterpret_cast<TOKEN_USER*>(buf.data())->User.Sid, sids().userSid()) != FALSE;
}

void removeLocal(const std::string& path) noexcept {
  try {
    ::DeleteFileW(widen(path).c_str());
  } catch (...) {
  }
}

std::string addressText(const sockaddr* a) {
  char buf[INET6_ADDRSTRLEN] = "?";
  if (a->sa_family == AF_INET)
    ::inet_ntop(AF_INET, &reinterpret_cast<const sockaddr_in*>(a)->sin_addr, buf, sizeof buf);
  else if (a->sa_family == AF_INET6)
    ::inet_ntop(AF_INET6, &reinterpret_cast<const sockaddr_in6*>(a)->sin6_addr, buf, sizeof buf);
  return buf;
}

// ---------------------------------------------------------- process events

namespace {
// The wake socket: a UDP socket on the loopback that the handlers send one
// byte to. Named events let another process ask for a stop or a log reopen.
struct Events {
  SOCKET rx = INVALID_SOCKET, tx = INVALID_SOCKET;
  std::atomic<bool> stop{false}, reopen{false};
  HANDLE stop_event = nullptr, reopen_event = nullptr;
  void wake() {
    const char c = 1;
    ::send(tx, &c, 1, 0);
  }
};
Events* g_events = nullptr;

std::wstring eventName(const wchar_t* ns, const wchar_t* what, unsigned long pid) {
  return std::wstring(ns) + L"pqsm-" + what + L"-" + std::to_wstring(pid);
}

HANDLE createEvent(const wchar_t* what) {
  // Global names reach a daemon from other sessions (services); creating one
  // needs SeCreateGlobalPrivilege, so fall back to the session's namespace.
  const unsigned long pid = ::GetCurrentProcessId();
  HANDLE h = ::CreateEventW(nullptr, FALSE, FALSE, eventName(L"Global\\", what, pid).c_str());
  if (!h) h = ::CreateEventW(nullptr, FALSE, FALSE, eventName(L"Local\\", what, pid).c_str());
  if (!h) fail("CreateEvent");
  return h;
}

bool signalEvent(const wchar_t* what, unsigned long pid) {
  for (const wchar_t* ns : {L"Global\\", L"Local\\"}) {
    HANDLE h = ::OpenEventW(EVENT_MODIFY_STATE, FALSE, eventName(ns, what, pid).c_str());
    if (!h) continue;
    const BOOL ok = ::SetEvent(h);
    ::CloseHandle(h);
    if (ok) return true;
  }
  return false;
}

BOOL WINAPI onConsole(DWORD type) {
  if (!g_events) return FALSE;
  switch (type) {
    case CTRL_C_EVENT:
    case CTRL_BREAK_EVENT:
      g_events->stop.store(true);
      g_events->wake();
      return TRUE;
    case CTRL_CLOSE_EVENT:
    case CTRL_SHUTDOWN_EVENT:
      // The process ends when this returns: give the loop time to stop cleanly.
      g_events->stop.store(true);
      g_events->wake();
      ::Sleep(4000);
      return TRUE;
    default:
      return FALSE;
  }
}
}  // namespace

ProcessEvents& ProcessEvents::install() {
  static ProcessEvents e;
  return e;
}

ProcessEvents::ProcessEvents() {
  static Events ev;
  g_events = &ev;
  ev.rx = openSocket(AF_INET, SOCK_DGRAM);
  ev.tx = openSocket(AF_INET, SOCK_DGRAM);
  if (ev.rx == INVALID_SOCKET || ev.tx == INVALID_SOCKET) failWith("socket", static_cast<DWORD>(::WSAGetLastError()));
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  int len = sizeof a;
  if (::bind(ev.rx, reinterpret_cast<sockaddr*>(&a), sizeof a) != 0 ||
      ::getsockname(ev.rx, reinterpret_cast<sockaddr*>(&a), &len) != 0 ||
      ::connect(ev.tx, reinterpret_cast<sockaddr*>(&a), sizeof a) != 0)
    failWith("wake socket", static_cast<DWORD>(::WSAGetLastError()));
  setNonBlocking(ev.rx);
  ev.stop_event = createEvent(L"stop");
  ev.reopen_event = createEvent(L"reopen");
  ::SetConsoleCtrlHandler(&onConsole, TRUE);
  std::thread([] {
    HANDLE hs[2] = {g_events->stop_event, g_events->reopen_event};
    for (;;) {
      const DWORD r = ::WaitForMultipleObjects(2, hs, FALSE, INFINITE);
      if (r == WAIT_OBJECT_0) g_events->stop.store(true);
      else if (r == WAIT_OBJECT_0 + 1) g_events->reopen.store(true);
      else return;
      g_events->wake();
    }
  }).detach();
}

Socket ProcessEvents::fd() const { return g_events->rx; }
bool ProcessEvents::stopRequested() const { return g_events->stop.load(); }
bool ProcessEvents::takeLogReopen() { return g_events->reopen.exchange(false); }
void ProcessEvents::drain() {
  char buf[64];
  while (::recv(g_events->rx, buf, sizeof buf, 0) > 0) {
  }
}

bool requestStop(unsigned long pid) { return signalEvent(L"stop", pid); }
bool requestLogReopen(unsigned long pid) { return signalEvent(L"reopen", pid); }

// ------------------------------------------------------------------- files

Kind pathKind(const std::string& path) {
  WIN32_FILE_ATTRIBUTE_DATA d{};
  if (!::GetFileAttributesExW(widen(path).c_str(), GetFileExInfoStandard, &d)) {
    const DWORD e = ::GetLastError();
    if (isNotFound(e)) return Kind::kNone;
    failWith("stat " + path, e);
  }
  return kindOfAttributes(d.dwFileAttributes);
}

struct FileAccess {
  static void*& h(File& f) { return f.h_; }
  static std::string& path(File& f) { return f.path_; }
};

namespace {
File adopt(HANDLE h, const std::string& path) {
  File f;
  FileAccess::h(f) = h;
  FileAccess::path(f) = path;
  return f;
}
}  // namespace

File::File(File&& o) noexcept : h_(o.h_), path_(std::move(o.path_)) { o.h_ = nullptr; }
File& File::operator=(File&& o) noexcept {
  if (this != &o) {
    if (h_) ::CloseHandle(h_);
    h_ = o.h_;
    path_ = std::move(o.path_);
    o.h_ = nullptr;
  }
  return *this;
}
File::~File() {
  if (h_) ::CloseHandle(h_);
}
bool File::isOpen() const { return h_ != nullptr; }

std::size_t File::read(void* p, std::size_t n) {
  DWORD got = 0;
  const DWORD want = n > 0x40000000 ? 0x40000000 : static_cast<DWORD>(n);
  if (!::ReadFile(h_, p, want, &got, nullptr)) {
    if (::GetLastError() == ERROR_BROKEN_PIPE) return 0;
    fail("read " + path_);
  }
  return got;
}

void File::writeAll(const void* p, std::size_t n) {
  const auto* b = static_cast<const std::uint8_t*>(p);
  while (n) {
    DWORD put = 0;
    const DWORD want = n > 0x40000000 ? 0x40000000 : static_cast<DWORD>(n);
    if (!::WriteFile(h_, b, want, &put, nullptr) || put == 0) fail("write " + path_);
    b += put;
    n -= put;
  }
}

void File::sync() {
  if (!::FlushFileBuffers(h_)) fail("flush " + path_);
}

void File::close() {
  HANDLE h = h_;
  h_ = nullptr;
  if (h && !::CloseHandle(h)) fail("close " + path_);
}

Kind File::kind() const {
  BY_HANDLE_FILE_INFORMATION i{};
  if (!::GetFileInformationByHandle(h_, &i)) fail("stat " + path_);
  if (::GetFileType(h_) != FILE_TYPE_DISK) return Kind::kOther;
  return kindOfAttributes(i.dwFileAttributes);
}

std::uint64_t File::size() const {
  LARGE_INTEGER s{};
  if (!::GetFileSizeEx(h_, &s)) fail("stat " + path_);
  return static_cast<std::uint64_t>(s.QuadPart);
}

Privacy File::privacy() const { return privacyOfHandle(h_, path_); }

bool File::tryLock() {
  OVERLAPPED ov{};
  return ::LockFileEx(h_, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, MAXDWORD, MAXDWORD, &ov) != FALSE;
}

std::optional<File> openRead(const std::string& path) {
  HANDLE h = ::CreateFileW(widen(path).c_str(), GENERIC_READ | READ_CONTROL,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, nullptr, OPEN_EXISTING,
                           FILE_FLAG_OPEN_REPARSE_POINT | FILE_FLAG_BACKUP_SEMANTICS, nullptr);
  if (h == INVALID_HANDLE_VALUE) {
    const DWORD e = ::GetLastError();
    if (isNotFound(e)) return std::nullopt;
    failWith("open " + path, e);
  }
  return adopt(h, path);
}

File createPrivate(const std::string& path) {
  PrivateSd sd;
  HANDLE h = ::CreateFileW(widen(path).c_str(), GENERIC_WRITE | READ_CONTROL, FILE_SHARE_READ | FILE_SHARE_DELETE, sd.sa(),
                           CREATE_NEW, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OPEN_REPARSE_POINT, nullptr);
  if (h == INVALID_HANDLE_VALUE) fail("create " + path);
  return adopt(h, path);
}

File openAppend(const std::string& path) {
  PrivateSd sd;
  HANDLE h = ::CreateFileW(widen(path).c_str(), FILE_APPEND_DATA | READ_CONTROL,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, sd.sa(), OPEN_ALWAYS,
                           FILE_ATTRIBUTE_NORMAL, nullptr);
  if (h == INVALID_HANDLE_VALUE) fail("cannot open log file " + path);
  return adopt(h, path);
}

File openLockFile(const std::string& path) {
  PrivateSd sd;
  HANDLE h = ::CreateFileW(widen(path).c_str(), GENERIC_READ | GENERIC_WRITE | READ_CONTROL,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, sd.sa(), OPEN_ALWAYS,
                           FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OPEN_REPARSE_POINT, nullptr);
  if (h == INVALID_HANDLE_VALUE) fail("open " + path);
  return adopt(h, path);
}

bool makePrivateDir(const std::string& path) {
  PrivateSd sd;
  if (::CreateDirectoryW(widen(path).c_str(), sd.sa())) return true;
  const DWORD e = ::GetLastError();
  if (e == ERROR_ALREADY_EXISTS) return false;
  failWith("mkdir " + path, e);
}

Privacy privacyOf(const std::string& path) {
  Handle h(openNoFollow(widen(path), READ_CONTROL));
  if (!h.ok()) fail("stat " + path);
  return privacyOfHandle(h.h, path);
}

void setOpenToOthers(const std::string& path, bool open) {
  PrivateSd sd(open);
  std::wstring w = widen(path);
  const DWORD rc = ::SetNamedSecurityInfoW(w.data(), SE_FILE_OBJECT,
                                           DACL_SECURITY_INFORMATION | PROTECTED_DACL_SECURITY_INFORMATION, nullptr,
                                           nullptr, sd.acl(), nullptr);
  if (rc != ERROR_SUCCESS) failWith("changing the access control list of " + path, rc);
}

std::string makeTempDir(const std::string& prefix) {
  wchar_t buf[MAX_PATH + 1];
  const DWORD n = ::GetTempPathW(MAX_PATH + 1, buf);
  if (n == 0 || n > MAX_PATH) fail("GetTempPath");
  std::string base = narrow(buf, n);
  while (!base.empty() && (base.back() == '\\' || base.back() == '/')) base.pop_back();
  for (int i = 0; i < 100; ++i) {
    std::uint8_t r[6];
    randomBytes(r, sizeof r);
    const std::string p = base + "\\" + prefix + "-" + toHex(ByteView(r, sizeof r));
    if (makePrivateDir(p)) return p;
  }
  throw Error("cannot create a temporary directory in " + base, 0, false);
}

void replaceFile(const std::string& from, const std::string& to) {
  const std::wstring f = widen(from), t = widen(to);
  if (!retrying([&] { return ::MoveFileExW(f.c_str(), t.c_str(), MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH) != 0; }))
    fail("rename " + from);
}

namespace {
// Deletes with POSIX semantics where the file system offers them (the name
// disappears at once even if another process has the file open).
bool removeEntry(const std::string& path, bool dir) {
  const std::wstring w = widen(path);
  Handle h(INVALID_HANDLE_VALUE);
  if (!retrying([&] {
        h.h = openNoFollow(w, DELETE);
        return h.ok();
      })) {
    const DWORD e = ::GetLastError();
    if (isNotFound(e)) return false;
    failWith(std::string(dir ? "rmdir " : "unlink ") + path, e);
  }
  FILE_DISPOSITION_INFO_EX ex{};
  ex.Flags = FILE_DISPOSITION_FLAG_DELETE | FILE_DISPOSITION_FLAG_POSIX_SEMANTICS | FILE_DISPOSITION_FLAG_IGNORE_READONLY_ATTRIBUTE;
  if (::SetFileInformationByHandle(h.h, FileDispositionInfoEx, &ex, sizeof ex)) return true;
  FILE_DISPOSITION_INFO legacy{};
  legacy.DeleteFile = TRUE;
  if (::SetFileInformationByHandle(h.h, FileDispositionInfo, &legacy, sizeof legacy)) return true;
  fail(std::string(dir ? "rmdir " : "unlink ") + path);
}
}  // namespace

bool removeFile(const std::string& path) { return removeEntry(path, false); }
bool removeDir(const std::string& path) { return removeEntry(path, true); }

void syncDir(const std::string& path) {
  // Renames are made durable by MOVEFILE_WRITE_THROUGH and NTFS journals its
  // metadata; flushing the directory as well is done where it is allowed.
  Handle h(::CreateFileW(widen(path).c_str(), GENERIC_READ | GENERIC_WRITE,
                         FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, nullptr, OPEN_EXISTING,
                         FILE_FLAG_BACKUP_SEMANTICS, nullptr));
  if (!h.ok()) {
    const DWORD e = ::GetLastError();
    if (isNotFound(e)) failWith("open directory " + path, e);
    return;
  }
  ::FlushFileBuffers(h.h);
}

std::vector<std::string> listDir(const std::string& path) {
  WIN32_FIND_DATAW d{};
  HANDLE h = ::FindFirstFileW((widen(path) + L"\\*").c_str(), &d);
  if (h == INVALID_HANDLE_VALUE) fail("opendir " + path);
  std::vector<std::string> out;
  do {
    std::string n = narrow(d.cFileName, std::wcslen(d.cFileName));
    if (n != "." && n != "..") out.push_back(n);
  } while (::FindNextFileW(h, &d));
  const DWORD e = ::GetLastError();
  ::FindClose(h);
  if (e != ERROR_NO_MORE_FILES) failWith("readdir " + path, e);
  return out;
}

// ---------------------------------------------------------------- process

unsigned long processId() { return ::GetCurrentProcessId(); }

std::tm utcTime(std::time_t t) {
  std::tm tm{};
  ::gmtime_s(&tm, &t);
  return tm;
}

void setBinaryStdio() {
  ::_setmode(::_fileno(stdin), _O_BINARY);
  ::_setmode(::_fileno(stdout), _O_BINARY);
  ::_setmode(::_fileno(stderr), _O_BINARY);
  ::SetConsoleOutputCP(CP_UTF8);
}

SecretBytes readPassphrase(const char* prompt) {
  Handle in(::CreateFileW(L"CONIN$", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, nullptr,
                          OPEN_EXISTING, 0, nullptr));
  Handle out(::CreateFileW(L"CONOUT$", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, nullptr,
                           OPEN_EXISTING, 0, nullptr));
  DWORD mode = 0;
  if (!in.ok() || !out.ok() || !::GetConsoleMode(in.h, &mode))
    throw std::runtime_error("no passphrase: set passphrase_file in the configuration or PQSM_PASSPHRASE, or run on a terminal");
  ::SetConsoleMode(in.h, (mode | ENABLE_LINE_INPUT) & ~static_cast<DWORD>(ENABLE_ECHO_INPUT));
  const std::wstring p = widen(prompt);
  DWORD n = 0;
  ::WriteConsoleW(out.h, p.data(), static_cast<DWORD>(p.size()), &n, nullptr);
  std::wstring line;
  wchar_t buf[256];
  for (;;) {
    DWORD got = 0;
    if (!::ReadConsoleW(in.h, buf, 256, &got, nullptr) || got == 0) break;
    line.append(buf, got);
    if (line.find(L'\n') != std::wstring::npos) break;
  }
  cleanse(buf, sizeof buf);
  ::SetConsoleMode(in.h, mode);
  ::WriteConsoleW(out.h, L"\r\n", 2, &n, nullptr);
  const std::size_t end = line.find_first_of(L"\r\n");
  if (end != std::wstring::npos) line.resize(end);
  std::string utf8 = narrow(line);
  cleanse(line.data(), line.size() * sizeof(wchar_t));
  SecretBytes s(ByteView(reinterpret_cast<const std::uint8_t*>(utf8.data()), utf8.size()));
  cleanse(utf8.data(), utf8.size());
  return s;
}

namespace {
std::string env(const wchar_t* name) {
  wchar_t buf[32768];
  const DWORD n = ::GetEnvironmentVariableW(name, buf, 32768);
  if (n == 0 || n >= 32768) return {};
  return narrow(buf, n);
}
}  // namespace

std::string defaultNodeConfig() {
  const std::string a = env(L"APPDATA");
  return (a.empty() ? std::string(".") : a) + "\\pqsm\\node.conf";
}
std::string defaultRelayConfig() {
  const std::string p = env(L"ProgramData");
  return (p.empty() ? std::string("C:\\ProgramData") : p) + "\\pqsm\\relay.conf";
}

void sleepMs(unsigned ms) { ::Sleep(ms); }

}  // namespace pqsm::os
