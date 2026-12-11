// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// The operating system layer: everything the library and the programs need
// from the system, behind one interface. src/os_posix.cpp implements it on
// Linux and macOS, src/os_windows.cpp on Windows; no other file includes a
// system header or tests the platform.
//
// Sockets: TCP, UDP, readiness polling, and the local (AF_UNIX) control
// socket with a check that the peer runs as the same user.
// Files: private directories and files (POSIX: owner and mode 0700/0600;
// Windows: owner and an access control list that grants access only to
// the user, SYSTEM and Administrators), durable atomic replacement, an
// exclusive lock.
// Processes: the stop request (SIGINT/SIGTERM, Ctrl+C/Ctrl+Break/console
// close, or the stop event of `requestStop`), the log reopen request
// (SIGHUP, or the event of `requestLogReopen`), the passphrase prompt.
#pragma once

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#else
#include <netdb.h>
#include <netinet/in.h>
#include <sys/socket.h>
#endif

#include <cstddef>
#include <cstdint>
#include <ctime>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "pqsm/bytes.hpp"

namespace pqsm::os {

// ------------------------------------------------------------------ errors

// A failed system call: `what()` is "<operation> <path>: <system message>".
struct Error : std::runtime_error {
  Error(const std::string& what, int code, bool not_found) : std::runtime_error(what), code(code), not_found(not_found) {}
  int code;
  bool not_found;  // the file or directory does not exist
};

// ----------------------------------------------------------------- sockets

#if defined(_WIN32)
using Socket = SOCKET;
inline constexpr Socket kInvalidSocket = INVALID_SOCKET;
using PollFd = WSAPOLLFD;
#else
using Socket = int;
inline constexpr Socket kInvalidSocket = -1;
struct PollFd {
  Socket fd;
  short events;
  short revents;
};
#endif
// Poll events (the values of the platform).
extern const short kPollIn, kPollOut, kPollErr, kPollHup;

// Initializes the socket library (Windows); openSocket does it too.
void initSockets();
// A socket of `family` and `type` (SOCK_STREAM or SOCK_DGRAM), not inherited
// by child processes and never raising SIGPIPE. kInvalidSocket on failure
// (socketError() tells why).
Socket openSocket(int family, int type);
// Accepts a connection on a listening socket (same properties as openSocket);
// kInvalidSocket if none is waiting or on failure.
Socket acceptSocket(Socket listener, sockaddr* addr, socklen_t* len);
void closeSocket(Socket s) noexcept;
// Throws Error.
void setNonBlocking(Socket s);
// Lets a listener bind a port in TIME_WAIT, without letting another
// process bind the same port (SO_REUSEADDR on POSIX, SO_EXCLUSIVEADDRUSE on Windows).
void setReuseAddress(Socket s);
// A boolean or integer socket option; false on failure.
bool setIntOption(Socket s, int level, int name, int value);

// TCP keepalive: after `idle_s` seconds without traffic the system sends a
// probe every `interval_s` seconds, and fails the connection (a read error)
// after `count` unanswered probes. It finds a connection that died without
// a FIN or RST (a NAT or load balancer that dropped it, a peer that lost
// power), and the probes keep such middleboxes from dropping an idle one.
struct KeepAlive {
  int idle_s = 0;
  int interval_s = 0;
  int count = 0;
  bool operator==(const KeepAlive&) const = default;
};
// The settings used on the TCP connections of the node and the relay.
inline constexpr KeepAlive kTcpKeepAlive{60, 15, 4};
// False if the system refused one of the options.
bool setKeepAlive(Socket s, const KeepAlive& k);
// The settings of a TCP socket; nullopt if keepalive is off or unreadable.
std::optional<KeepAlive> keepAliveOf(Socket s);

// Transfers; < 0 on error (socketError() tells why).
std::ptrdiff_t sendSome(Socket s, const void* p, std::size_t n);
std::ptrdiff_t recvSome(Socket s, void* p, std::size_t n);
std::ptrdiff_t sendTo(Socket s, const void* p, std::size_t n, const sockaddr* to, socklen_t len);
// With `nowait`, < 0 (would block) if no datagram is waiting.
std::ptrdiff_t recvFrom(Socket s, void* p, std::size_t n, sockaddr* from, socklen_t* len, bool nowait);

// The error of the last failed socket call, and its classification.
int socketError();
bool isInterrupted(int err);
bool isWouldBlock(int err);
// A non-blocking connect that is under way.
bool isInProgress(int err);
std::string errorText(int err);
// The result of a non-blocking connect once the socket is writable: 0 or an error.
int pendingError(Socket s);

// Waits for events; returns the number of ready entries, 0 on timeout,
// < 0 on error (an interruption by a signal returns 0).
int poll(PollFd* fds, std::size_t n, int timeout_ms);

// Local stream sockets (the control socket of pqsm-node): a socket file at
// `path` that only the user can connect to (it replaces a stale one).
Socket listenLocal(const std::string& path);
Socket connectLocal(const std::string& path);
// True if the peer of an accepted local socket runs as the same user as
// this process (POSIX: SO_PEERCRED or getpeereid; Windows: the user of the
// peer process, from SIO_AF_UNIX_GETPEERPID).
bool peerIsSameUser(Socket s);
void removeLocal(const std::string& path) noexcept;

// The numeric address of a socket address (without port).
std::string addressText(const sockaddr* a);

// --------------------------------------------------------------- the wake

// A socket the event loops poll for the process's stop and log reopen
// requests. Installing it once per process sets up the handlers.
class ProcessEvents {
 public:
  static ProcessEvents& install();
  Socket fd() const;
  bool stopRequested() const;
  // True once after each log reopen request.
  bool takeLogReopen();
  // Empties the wake socket.
  void drain();

 private:
  ProcessEvents();
};
// Asks the process `pid` (a pqsm daemon) to stop cleanly, or to reopen its
// log file. On POSIX these are SIGTERM and SIGHUP; on Windows the named
// events the daemon waits on. False if the process cannot be reached.
bool requestStop(unsigned long pid);
bool requestLogReopen(unsigned long pid);

// ------------------------------------------------------------------- files

enum class Kind { kNone, kDirectory, kRegular, kOther };
// What `path` is, without following a final symbolic link or reparse point.
Kind pathKind(const std::string& path);

struct Privacy {
  bool owned_by_user = false;   // owner is the effective user
  bool open_to_others = false;  // some access for anyone but the user (and, on Windows, SYSTEM and Administrators)
};

// An open file.
class File {
 public:
  File() = default;
  File(File&& o) noexcept;
  File& operator=(File&& o) noexcept;
  File(const File&) = delete;
  File& operator=(const File&) = delete;
  ~File();
  bool isOpen() const;
  // Throw Error (`path` names the file in messages).
  std::size_t read(void* p, std::size_t n);  // 0 at end of file
  void writeAll(const void* p, std::size_t n);
  void sync();
  void close();
  Kind kind() const;
  std::uint64_t size() const;
  Privacy privacy() const;
  // An exclusive lock for the lifetime of the open file; false if another
  // process holds it.
  bool tryLock();

 private:
  friend struct FileAccess;
#if defined(_WIN32)
  void* h_ = nullptr;
#else
  int fd_ = -1;
#endif
  std::string path_;
};

// Opens an existing file for reading, not following a final symbolic link
// or reparse point. nullopt if it does not exist; throws Error otherwise.
std::optional<File> openRead(const std::string& path);
// Creates a new private file (fails if it exists).
File createPrivate(const std::string& path);
// Opens or creates a private file for appending (a log file).
File openAppend(const std::string& path);
// Opens or creates a private file (a lock file).
File openLockFile(const std::string& path);

// Creates a private directory; false if `path` already exists.
bool makePrivateDir(const std::string& path);
Privacy privacyOf(const std::string& path);
// Makes `path` accessible to others, or private again (used by tests).
void setOpenToOthers(const std::string& path, bool open);
// A new private directory under the temporary directory (used by tests).
std::string makeTempDir(const std::string& prefix);

// Renames `from` over `to` atomically (and durably on Windows).
void replaceFile(const std::string& from, const std::string& to);
// False if it did not exist.
bool removeFile(const std::string& path);
bool removeDir(const std::string& path);
// Makes created, renamed and removed entries of a directory durable.
void syncDir(const std::string& path);
// Entries without "." and "..", unsorted.
std::vector<std::string> listDir(const std::string& path);

// ---------------------------------------------------------------- process

unsigned long processId();
std::tm utcTime(std::time_t t);
// stdin, stdout and stderr carry bytes unchanged (no newline translation),
// and the console shows UTF-8.
void setBinaryStdio();
// Reads a line from the terminal without echo; throws if there is none.
SecretBytes readPassphrase(const char* prompt);
// Defaults when no -c option or environment variable names a configuration:
// POSIX: $HOME/.config/pqsm/node.conf and /etc/pqsm/relay.conf;
// Windows: %APPDATA%\pqsm\node.conf and %ProgramData%\pqsm\relay.conf.
std::string defaultNodeConfig();
std::string defaultRelayConfig();
// Sleeps for `ms` milliseconds.
void sleepMs(unsigned ms);

}  // namespace pqsm::os
