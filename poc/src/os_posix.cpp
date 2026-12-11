// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// The operating system layer on POSIX systems (Linux, macOS). See pqsm/os.hpp.
// Linux-only calls (accept4, pipe2, SOCK_CLOEXEC, MSG_NOSIGNAL, SO_PEERCRED)
// are used on Linux; elsewhere the portable equivalents. Building with
// -DPQSM_PORTABLE_POSIX uses the portable path on Linux too (for testing it).
#include "pqsm/os.hpp"

#include <arpa/inet.h>
#include <dirent.h>
#include <fcntl.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/un.h>
#include <termios.h>
#include <unistd.h>

#include <atomic>
#include <cerrno>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <thread>

#include "pqsm/crypto.hpp"

#if defined(__linux__) && !defined(PQSM_PORTABLE_POSIX)
#define PQSM_LINUX_CALLS 1
#else
#define PQSM_LINUX_CALLS 0
#endif

namespace pqsm::os {

static_assert(sizeof(PollFd) == sizeof(pollfd) && offsetof(PollFd, fd) == offsetof(pollfd, fd) &&
              offsetof(PollFd, events) == offsetof(pollfd, events) && offsetof(PollFd, revents) == offsetof(pollfd, revents));
const short kPollIn = POLLIN, kPollOut = POLLOUT, kPollErr = POLLERR, kPollHup = POLLHUP;

namespace {

[[noreturn]] void fail(const std::string& what) {
  const int e = errno;
  throw Error(what + ": " + std::strerror(e), e, e == ENOENT);
}

[[maybe_unused]] void setCloexec(int fd) { ::fcntl(fd, F_SETFD, ::fcntl(fd, F_GETFD) | FD_CLOEXEC); }

// Sockets of other systems do not take MSG_NOSIGNAL: SO_NOSIGPIPE where it exists.
[[maybe_unused]] void noSigpipe([[maybe_unused]] int fd) {
#if defined(SO_NOSIGPIPE)
  int one = 1;
  ::setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
}

#if defined(MSG_NOSIGNAL)
constexpr int kSendFlags = MSG_NOSIGNAL;
#else
constexpr int kSendFlags = 0;
#endif

sockaddr_un localAddress(const std::string& path) {
  sockaddr_un a{};
  if (path.size() >= sizeof a.sun_path) throw std::runtime_error("control socket path too long: " + path);
  a.sun_family = AF_UNIX;
  std::memcpy(a.sun_path, path.c_str(), path.size() + 1);
  return a;
}

}  // namespace

// ----------------------------------------------------------------- sockets

void initSockets() {}

Socket openSocket(int family, int type) {
#if PQSM_LINUX_CALLS
  return ::socket(family, type | SOCK_CLOEXEC, 0);
#else
  const int fd = ::socket(family, type, 0);
  if (fd >= 0) {
    setCloexec(fd);
    noSigpipe(fd);
  }
  return fd;
#endif
}

Socket acceptSocket(Socket listener, sockaddr* addr, socklen_t* len) {
#if PQSM_LINUX_CALLS
  return ::accept4(listener, addr, len, SOCK_CLOEXEC);
#else
  const int fd = ::accept(listener, addr, len);
  if (fd >= 0) {
    setCloexec(fd);
    noSigpipe(fd);
  }
  return fd;
#endif
}

void closeSocket(Socket s) noexcept {
  if (s >= 0) ::close(s);
}

void setNonBlocking(Socket s) {
  const int fl = ::fcntl(s, F_GETFL, 0);
  if (fl < 0 || ::fcntl(s, F_SETFL, fl | O_NONBLOCK) != 0) fail("fcntl O_NONBLOCK");
}

void setReuseAddress(Socket s) { setIntOption(s, SOL_SOCKET, SO_REUSEADDR, 1); }

bool setIntOption(Socket s, int level, int name, int value) {
  return ::setsockopt(s, level, name, &value, sizeof value) == 0;
}

namespace {
// The idle time before the first probe: TCP_KEEPIDLE (Linux, BSDs), TCP_KEEPALIVE (macOS).
#if defined(TCP_KEEPIDLE)
constexpr int kKeepIdle = TCP_KEEPIDLE;
#else
constexpr int kKeepIdle = TCP_KEEPALIVE;
#endif
std::optional<int> intOption(Socket s, int level, int name) {
  int v = 0;
  socklen_t len = sizeof v;
  if (::getsockopt(s, level, name, &v, &len) != 0) return std::nullopt;
  return v;
}
}  // namespace

bool setKeepAlive(Socket s, const KeepAlive& k) {
  bool ok = setIntOption(s, SOL_SOCKET, SO_KEEPALIVE, 1);
  ok = setIntOption(s, IPPROTO_TCP, kKeepIdle, k.idle_s) && ok;
  ok = setIntOption(s, IPPROTO_TCP, TCP_KEEPINTVL, k.interval_s) && ok;
  ok = setIntOption(s, IPPROTO_TCP, TCP_KEEPCNT, k.count) && ok;
  return ok;
}

std::optional<KeepAlive> keepAliveOf(Socket s) {
  const auto on = intOption(s, SOL_SOCKET, SO_KEEPALIVE);
  const auto idle = intOption(s, IPPROTO_TCP, kKeepIdle);
  const auto intvl = intOption(s, IPPROTO_TCP, TCP_KEEPINTVL);
  const auto cnt = intOption(s, IPPROTO_TCP, TCP_KEEPCNT);
  if (!on || !*on || !idle || !intvl || !cnt) return std::nullopt;
  return KeepAlive{*idle, *intvl, *cnt};
}

std::ptrdiff_t sendSome(Socket s, const void* p, std::size_t n) { return ::send(s, p, n, kSendFlags); }
std::ptrdiff_t recvSome(Socket s, void* p, std::size_t n) { return ::recv(s, p, n, 0); }
std::ptrdiff_t sendTo(Socket s, const void* p, std::size_t n, const sockaddr* to, socklen_t len) {
  return ::sendto(s, p, n, kSendFlags, to, len);
}
std::ptrdiff_t recvFrom(Socket s, void* p, std::size_t n, sockaddr* from, socklen_t* len, bool nowait) {
  return ::recvfrom(s, p, n, nowait ? MSG_DONTWAIT : 0, from, len);
}

int socketError() { return errno; }
bool isInterrupted(int err) { return err == EINTR; }
bool isWouldBlock(int err) { return err == EAGAIN || err == EWOULDBLOCK; }
bool isInProgress(int err) { return err == EINPROGRESS; }
std::string errorText(int err) { return std::strerror(err); }

int pendingError(Socket s) {
  int e = 0;
  socklen_t len = sizeof e;
  if (::getsockopt(s, SOL_SOCKET, SO_ERROR, &e, &len) != 0) return errno;
  return e;
}

int poll(PollFd* fds, std::size_t n, int timeout_ms) {
  const int r = ::poll(reinterpret_cast<pollfd*>(fds), static_cast<nfds_t>(n), timeout_ms);
  if (r < 0 && errno == EINTR) {
    for (std::size_t i = 0; i < n; ++i) fds[i].revents = 0;
    return 0;
  }
  return r;
}

Socket listenLocal(const std::string& path) {
  const sockaddr_un a = localAddress(path);
  const int fd = openSocket(AF_UNIX, SOCK_STREAM);
  if (fd < 0) fail("socket");
  ::unlink(path.c_str());  // a stale socket of a previous run (the state lock is held)
  const mode_t old = ::umask(0177);
  const int rc = ::bind(fd, reinterpret_cast<const sockaddr*>(&a), sizeof a);
  ::umask(old);
  if (rc != 0 || ::chmod(path.c_str(), 0600) != 0 || ::listen(fd, 16) != 0) {
    const int e = errno;
    ::close(fd);
    errno = e;
    fail("cannot listen on " + path);
  }
  try {
    setNonBlocking(fd);
  } catch (...) {
    ::close(fd);
    throw;
  }
  return fd;
}

Socket connectLocal(const std::string& path) {
  const sockaddr_un a = localAddress(path);
  const int fd = openSocket(AF_UNIX, SOCK_STREAM);
  if (fd < 0) fail("socket");
  if (::connect(fd, reinterpret_cast<const sockaddr*>(&a), sizeof a) != 0) {
    const int e = errno;
    ::close(fd);
    errno = e;
    fail("cannot connect to " + path + " (is the daemon running?)");
  }
  return fd;
}

bool peerIsSameUser(Socket s) {
#if defined(SO_PEERCRED) && defined(__linux__)
  ucred cr{};
  socklen_t len = sizeof cr;
  if (::getsockopt(s, SOL_SOCKET, SO_PEERCRED, &cr, &len) != 0) return false;
  return cr.uid == ::geteuid();
#else
  uid_t uid = 0;
  gid_t gid = 0;
  if (::getpeereid(s, &uid, &gid) != 0) return false;
  return uid == ::geteuid();
#endif
}

void removeLocal(const std::string& path) noexcept { ::unlink(path.c_str()); }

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
int g_pipe[2] = {-1, -1};
std::atomic<bool> g_stop{false}, g_reopen{false};

void onSignal(int sig) {
  if (sig == SIGHUP) g_reopen.store(true);
  else g_stop.store(true);
  const int saved = errno;
  char c = 1;
  [[maybe_unused]] ssize_t k = ::write(g_pipe[1], &c, 1);
  errno = saved;
}
}  // namespace

ProcessEvents& ProcessEvents::install() {
  static ProcessEvents e;
  return e;
}

ProcessEvents::ProcessEvents() {
#if PQSM_LINUX_CALLS
  if (::pipe2(g_pipe, O_CLOEXEC | O_NONBLOCK) != 0) fail("pipe");
#else
  if (::pipe(g_pipe) != 0) fail("pipe");
  for (int fd : g_pipe) {
    setCloexec(fd);
    setNonBlocking(fd);
  }
#endif
  struct sigaction sa {};
  sa.sa_handler = &onSignal;
  sigemptyset(&sa.sa_mask);
  ::sigaction(SIGINT, &sa, nullptr);
  ::sigaction(SIGTERM, &sa, nullptr);
  ::sigaction(SIGHUP, &sa, nullptr);
  struct sigaction ign {};
  ign.sa_handler = SIG_IGN;
  ::sigaction(SIGPIPE, &ign, nullptr);
}

Socket ProcessEvents::fd() const { return g_pipe[0]; }
bool ProcessEvents::stopRequested() const { return g_stop.load(); }
bool ProcessEvents::takeLogReopen() { return g_reopen.exchange(false); }
void ProcessEvents::drain() {
  char buf[64];
  while (::read(g_pipe[0], buf, sizeof buf) > 0) {
  }
}

bool requestStop(unsigned long pid) { return ::kill(static_cast<pid_t>(pid), SIGTERM) == 0; }
bool requestLogReopen(unsigned long pid) { return ::kill(static_cast<pid_t>(pid), SIGHUP) == 0; }

// ------------------------------------------------------------------- files

Kind pathKind(const std::string& path) {
  struct stat st {};
  if (::lstat(path.c_str(), &st) != 0) {
    if (errno == ENOENT || errno == ENOTDIR) return Kind::kNone;
    fail("stat " + path);
  }
  if (S_ISDIR(st.st_mode)) return Kind::kDirectory;
  if (S_ISREG(st.st_mode)) return Kind::kRegular;
  return Kind::kOther;
}

namespace {
Privacy privacyOfStat(const struct stat& st) {
  return {st.st_uid == ::geteuid(), (st.st_mode & 077) != 0};
}
File adopt(int fd, const std::string& path);
}  // namespace

struct FileAccess {
  static int& fd(File& f) { return f.fd_; }
  static std::string& path(File& f) { return f.path_; }
};

namespace {
File adopt(int fd, const std::string& path) {
  File f;
  FileAccess::fd(f) = fd;
  FileAccess::path(f) = path;
  return f;
}
}  // namespace

File::File(File&& o) noexcept : fd_(o.fd_), path_(std::move(o.path_)) { o.fd_ = -1; }
File& File::operator=(File&& o) noexcept {
  if (this != &o) {
    if (fd_ >= 0) ::close(fd_);
    fd_ = o.fd_;
    path_ = std::move(o.path_);
    o.fd_ = -1;
  }
  return *this;
}
File::~File() {
  if (fd_ >= 0) ::close(fd_);
}
bool File::isOpen() const { return fd_ >= 0; }

std::size_t File::read(void* p, std::size_t n) {
  for (;;) {
    const ssize_t k = ::read(fd_, p, n);
    if (k >= 0) return static_cast<std::size_t>(k);
    if (errno != EINTR) fail("read " + path_);
  }
}

void File::writeAll(const void* p, std::size_t n) {
  const auto* b = static_cast<const std::uint8_t*>(p);
  while (n) {
    const ssize_t k = ::write(fd_, b, n);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) fail("write " + path_);
    b += k;
    n -= static_cast<std::size_t>(k);
  }
}

void File::sync() {
#if defined(__APPLE__)
  // fsync on macOS does not reach the storage device; F_FULLFSYNC does.
  if (::fcntl(fd_, F_FULLFSYNC) == 0) return;
#endif
  if (::fsync(fd_) != 0) fail("fsync " + path_);
}

void File::close() {
  const int fd = fd_;
  fd_ = -1;
  if (fd >= 0 && ::close(fd) != 0) fail("close " + path_);
}

Kind File::kind() const {
  struct stat st {};
  if (::fstat(fd_, &st) != 0) fail("stat " + path_);
  if (S_ISDIR(st.st_mode)) return Kind::kDirectory;
  if (S_ISREG(st.st_mode)) return Kind::kRegular;
  return Kind::kOther;
}

std::uint64_t File::size() const {
  struct stat st {};
  if (::fstat(fd_, &st) != 0) fail("stat " + path_);
  return static_cast<std::uint64_t>(st.st_size);
}

Privacy File::privacy() const {
  struct stat st {};
  if (::fstat(fd_, &st) != 0) fail("stat " + path_);
  return privacyOfStat(st);
}

bool File::tryLock() { return ::flock(fd_, LOCK_EX | LOCK_NB) == 0; }

std::optional<File> openRead(const std::string& path) {
  const int fd = ::open(path.c_str(), O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
  if (fd < 0) {
    if (errno == ENOENT) return std::nullopt;
    fail("open " + path);
  }
  return adopt(fd, path);
}

File createPrivate(const std::string& path) {
  const int fd = ::open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
  if (fd < 0) fail("create " + path);
  return adopt(fd, path);
}

File openAppend(const std::string& path) {
  const int fd = ::open(path.c_str(), O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
  if (fd < 0) fail("cannot open log file " + path);
  return adopt(fd, path);
}

File openLockFile(const std::string& path) {
  const int fd = ::open(path.c_str(), O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC, 0600);
  if (fd < 0) fail("open " + path);
  return adopt(fd, path);
}

bool makePrivateDir(const std::string& path) {
  if (::mkdir(path.c_str(), 0700) == 0) return true;
  if (errno == EEXIST) return false;
  fail("mkdir " + path);
}

Privacy privacyOf(const std::string& path) {
  struct stat st {};
  if (::lstat(path.c_str(), &st) != 0) fail("stat " + path);
  return privacyOfStat(st);
}

void setOpenToOthers(const std::string& path, bool open) {
  const bool dir = pathKind(path) == Kind::kDirectory;
  const mode_t m = dir ? (open ? 0755 : 0700) : (open ? 0644 : 0600);
  if (::chmod(path.c_str(), m) != 0) fail("chmod " + path);
}

std::string makeTempDir(const std::string& prefix) {
  const char* t = std::getenv("TMPDIR");
  std::string tmpl = std::string(t && *t ? t : "/tmp") + "/" + prefix + "-XXXXXX";
  if (!::mkdtemp(tmpl.data())) fail("mkdtemp " + tmpl);
  return tmpl;
}

void replaceFile(const std::string& from, const std::string& to) {
  if (::rename(from.c_str(), to.c_str()) != 0) fail("rename " + from);
}

bool removeFile(const std::string& path) {
  if (::unlink(path.c_str()) == 0) return true;
  if (errno == ENOENT) return false;
  fail("unlink " + path);
}

bool removeDir(const std::string& path) {
  if (::rmdir(path.c_str()) == 0) return true;
  if (errno == ENOENT) return false;
  fail("rmdir " + path);
}

void syncDir(const std::string& path) {
  const int fd = ::open(path.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  if (fd < 0) fail("open directory " + path);
  File f = adopt(fd, "directory " + path);
  f.sync();
}

std::vector<std::string> listDir(const std::string& path) {
  DIR* d = ::opendir(path.c_str());
  if (!d) fail("opendir " + path);
  std::vector<std::string> out;
  while (struct dirent* e = ::readdir(d)) {
    std::string n = e->d_name;
    if (n != "." && n != "..") out.push_back(n);
  }
  ::closedir(d);
  return out;
}

// ---------------------------------------------------------------- process

unsigned long processId() { return static_cast<unsigned long>(::getpid()); }

std::tm utcTime(std::time_t t) {
  std::tm tm{};
  ::gmtime_r(&t, &tm);
  return tm;
}

void setBinaryStdio() {}

SecretBytes readPassphrase(const char* prompt) {
  const int fd = ::open("/dev/tty", O_RDWR | O_CLOEXEC);
  if (fd < 0)
    throw std::runtime_error("no passphrase: set passphrase_file in the configuration or PQSM_PASSPHRASE, or run on a terminal");
  termios old{};
  const bool tty = ::tcgetattr(fd, &old) == 0;
  if (tty) {
    termios t = old;
    t.c_lflag &= ~static_cast<tcflag_t>(ECHO);
    ::tcsetattr(fd, TCSAFLUSH, &t);
  }
  [[maybe_unused]] ssize_t w = ::write(fd, prompt, std::strlen(prompt));
  std::string line;
  char c;
  while (::read(fd, &c, 1) == 1 && c != '\n') line.push_back(c);
  if (tty) ::tcsetattr(fd, TCSAFLUSH, &old);
  w = ::write(fd, "\n", 1);
  ::close(fd);
  if (!line.empty() && line.back() == '\r') line.pop_back();
  SecretBytes out(ByteView(reinterpret_cast<const std::uint8_t*>(line.data()), line.size()));
  cleanse(line.data(), line.size());
  return out;
}

std::string defaultNodeConfig() {
  const char* home = std::getenv("HOME");
  return std::string(home ? home : ".") + "/.config/pqsm/node.conf";
}
std::string defaultRelayConfig() { return "/etc/pqsm/relay.conf"; }

void sleepMs(unsigned ms) { std::this_thread::sleep_for(std::chrono::milliseconds(ms)); }

}  // namespace pqsm::os
