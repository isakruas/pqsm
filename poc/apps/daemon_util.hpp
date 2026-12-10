// Shared by pqsm-node and pqsm-relay: logging, the clock, signals,
// passphrases and small file helpers. Header-only, used by the programs.
#pragma once

#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <termios.h>
#include <unistd.h>

#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <mutex>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>

#include "pqsm/bytes.hpp"
#include "pqsm/crypto.hpp"
#include "pqsm/node.hpp"

namespace pqsm::app {

// --------------------------------------------------------------- logging

// Log lines carry no secret: the programs log only Node Identifiers,
// message types, sizes, counts, addresses and reasons.
class Logger {
 public:
  enum Level { kDebug = 0, kInfo = 1, kWarn = 2, kError = 3 };
  static Level parse(const std::string& s) {
    if (s == "debug") return kDebug;
    if (s == "warn") return kWarn;
    if (s == "error") return kError;
    return kInfo;
  }
  void open(const std::string& path, Level level) {
    path_ = path;
    level_ = level;
    reopen();
  }
  void reopen() {
    if (path_.empty()) return;
    const int fd = ::open(path_.c_str(), O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
    if (fd < 0) throw std::runtime_error("cannot open log file " + path_ + ": " + std::strerror(errno));
    if (fd_ >= 0) ::close(fd_);
    fd_ = fd;
  }
  void log(Level l, const std::string& text) {
    if (l < level_) return;
    static const char* names[] = {"debug", "info", "warn", "error"};
    const std::time_t t = std::time(nullptr);
    std::tm tm{};
    gmtime_r(&t, &tm);
    char ts[32];
    std::strftime(ts, sizeof ts, "%Y-%m-%dT%H:%M:%SZ", &tm);
    std::string line = std::string(ts) + " " + names[l] + " " + text + "\n";
    const int fd = fd_ >= 0 ? fd_ : 2;
    std::size_t off = 0;
    while (off < line.size()) {
      ssize_t k = ::write(fd, line.data() + off, line.size() - off);
      if (k < 0 && errno == EINTR) continue;
      if (k <= 0) break;
      off += static_cast<std::size_t>(k);
    }
  }
  void debug(const std::string& t) { log(kDebug, t); }
  void info(const std::string& t) { log(kInfo, t); }
  void warn(const std::string& t) { log(kWarn, t); }
  void error(const std::string& t) { log(kError, t); }

 private:
  std::string path_;
  Level level_ = kInfo;
  int fd_ = -1;
};

// ----------------------------------------------------------------- clock

// The system clock; for tests, the system clock plus the number of seconds
// in the file named by PQSM_TEST_CLOCK_FILE (re-read at most every 20 ms of
// real time), so that tests can move time forward by days without waiting.
inline Clock makeClock() {
  const char* f = std::getenv("PQSM_TEST_CLOCK_FILE");
  if (!f || !*f) return systemNow;
  std::string path = f;
  struct Cache {
    std::uint64_t offset = 0;
    std::chrono::steady_clock::time_point read{};
    bool valid = false;
  };
  auto cache = std::make_shared<Cache>();
  return [path, cache]() -> std::uint64_t {
    const auto now = std::chrono::steady_clock::now();
    if (!cache->valid || now - cache->read >= std::chrono::milliseconds(20)) {
      std::ifstream in(path);
      std::uint64_t v = 0;
      if (in >> v) {
        // The test clock never goes backwards.
        if (!cache->valid || v > cache->offset) cache->offset = v;
        cache->valid = true;
      } else if (!cache->valid) {
        throw std::runtime_error("cannot read the test clock file " + path);
      }
      cache->read = now;
    }
    return systemNow() + cache->offset;
  };
}
inline bool testClock() {
  const char* f = std::getenv("PQSM_TEST_CLOCK_FILE");
  return f && *f;
}

// --------------------------------------------------------------- signals

// SIGINT and SIGTERM stop the daemon cleanly, SIGHUP reopens the log file;
// all of them wake the event loop through a pipe.
class Signals {
 public:
  static Signals& install() {
    static Signals s;
    return s;
  }
  int fd() const { return pipe_[0]; }
  bool stopRequested() const { return stop_.load(); }
  bool takeHangup() { return hup_.exchange(false); }
  void drain() {
    char buf[64];
    while (::read(pipe_[0], buf, sizeof buf) > 0) {
    }
  }

 private:
  Signals() {
    if (::pipe2(pipe_, O_CLOEXEC | O_NONBLOCK) != 0) throw std::runtime_error("pipe failed");
    self() = this;
    struct sigaction sa {};
    sa.sa_handler = &Signals::handler;
    sigemptyset(&sa.sa_mask);
    ::sigaction(SIGINT, &sa, nullptr);
    ::sigaction(SIGTERM, &sa, nullptr);
    ::sigaction(SIGHUP, &sa, nullptr);
    struct sigaction ign {};
    ign.sa_handler = SIG_IGN;
    ::sigaction(SIGPIPE, &ign, nullptr);
  }
  static Signals*& self() {
    static Signals* p = nullptr;
    return p;
  }
  static void handler(int sig) {
    Signals* s = self();
    if (!s) return;
    if (sig == SIGHUP) s->hup_.store(true);
    else s->stop_.store(true);
    const int saved = errno;
    char c = 1;
    [[maybe_unused]] ssize_t k = ::write(s->pipe_[1], &c, 1);
    errno = saved;
  }
  int pipe_[2]{-1, -1};
  std::atomic<bool> stop_{false}, hup_{false};
};

// ------------------------------------------------------------ passphrase

// Reads a whole file (a passphrase or a key file); one trailing newline of
// a passphrase file is removed.
inline SecretBytes readSecretFile(const std::string& path) {
  const int fd = ::open(path.c_str(), O_RDONLY | O_CLOEXEC);
  if (fd < 0) throw std::runtime_error("cannot open passphrase file " + path + ": " + std::strerror(errno));
  struct stat st {};
  if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
    ::close(fd);
    throw std::runtime_error("passphrase file " + path + " is not a regular file");
  }
  if (st.st_mode & 077) {
    ::close(fd);
    throw std::runtime_error("passphrase file " + path + " is accessible by others (chmod 600 it)");
  }
  if (st.st_size > 4096) {
    ::close(fd);
    throw std::runtime_error("passphrase file " + path + " is larger than 4096 bytes");
  }
  SecretBytes out(static_cast<std::size_t>(st.st_size));
  std::size_t off = 0;
  while (off < out.size()) {
    ssize_t k = ::read(fd, out.data() + off, out.size() - off);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) break;
    off += static_cast<std::size_t>(k);
  }
  ::close(fd);
  if (off != out.size()) throw std::runtime_error("cannot read passphrase file " + path);
  std::size_t n = out.size();
  if (n && out.data()[n - 1] == '\n') --n;
  if (n && out.data()[n - 1] == '\r') --n;
  if (n == 0) throw std::runtime_error("passphrase file " + path + " is empty");
  return SecretBytes(ByteView(out.data(), n));
}

inline SecretBytes promptPassphrase(const char* prompt) {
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
  SecretBytes out(ByteView(reinterpret_cast<const std::uint8_t*>(line.data()), line.size()));
  cleanse(line.data(), line.size());
  if (out.size() == 0) throw std::runtime_error("empty passphrase");
  return out;
}

// passphrase_file, then $PQSM_PASSPHRASE, then the terminal (twice when
// `confirm`, for a new store).
inline SecretBytes obtainPassphrase(const std::string& file, bool confirm) {
  if (!file.empty()) return readSecretFile(file);
  if (const char* e = std::getenv("PQSM_PASSPHRASE"); e && *e)
    return SecretBytes(ByteView(reinterpret_cast<const std::uint8_t*>(e), std::strlen(e)));
  SecretBytes p = promptPassphrase("Passphrase: ");
  if (confirm) {
    SecretBytes q = promptPassphrase("Passphrase again: ");
    if (p.size() != q.size() || !constantTimeEqual(p.view(), q.view())) throw std::runtime_error("the passphrases differ");
  }
  return p;
}

inline std::string readTextFile(const std::string& path) {
  std::ifstream in(path, std::ios::binary);
  if (!in) throw std::runtime_error("cannot read " + path);
  std::ostringstream o;
  o << in.rdbuf();
  return o.str();
}

}  // namespace pqsm::app
