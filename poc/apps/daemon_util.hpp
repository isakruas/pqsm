// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Shared by pqsm-node and pqsm-relay: logging, the clock, signals,
// passphrases and small file helpers. Header-only, used by the programs.
#pragma once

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
#include "pqsm/os.hpp"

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
    os::File f = os::openAppend(path_);
    std::lock_guard<std::mutex> g(mu_);
    file_ = std::move(f);
  }
  void log(Level l, const std::string& text) {
    if (l < level_) return;
    static const char* names[] = {"debug", "info", "warn", "error"};
    const std::time_t t = std::time(nullptr);
    const std::tm tm = os::utcTime(t);
    char ts[32];
    std::strftime(ts, sizeof ts, "%Y-%m-%dT%H:%M:%SZ", &tm);
    const std::string line = std::string(ts) + " " + names[l] + " " + text + "\n";
    std::lock_guard<std::mutex> g(mu_);
    if (file_.isOpen()) {
      try {
        file_.writeAll(line.data(), line.size());
      } catch (const os::Error&) {
      }
      return;
    }
    std::fwrite(line.data(), 1, line.size(), stderr);
    std::fflush(stderr);
  }
  void debug(const std::string& t) { log(kDebug, t); }
  void info(const std::string& t) { log(kInfo, t); }
  void warn(const std::string& t) { log(kWarn, t); }
  void error(const std::string& t) { log(kError, t); }

 private:
  std::string path_;
  Level level_ = kInfo;
  os::File file_;
  std::mutex mu_;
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

// The stop request (SIGINT and SIGTERM; on Windows Ctrl+C, Ctrl+Break, the
// console closing, or os::requestStop) stops the daemon cleanly; the log
// reopen request (SIGHUP, or os::requestLogReopen) reopens the log file.
// Both wake the event loop through fd().
class Signals {
 public:
  static Signals& install() {
    static Signals s;
    return s;
  }
  os::Socket fd() const { return ev_.fd(); }
  bool stopRequested() const { return ev_.stopRequested(); }
  bool takeHangup() { return ev_.takeLogReopen(); }
  void drain() { ev_.drain(); }

 private:
  Signals() : ev_(os::ProcessEvents::install()) {}
  os::ProcessEvents& ev_;
};

// ------------------------------------------------------------ passphrase

// Reads a whole file (a passphrase or a key file); one trailing newline of
// a passphrase file is removed.
inline SecretBytes readSecretFile(const std::string& path) {
  std::optional<os::File> f = os::openRead(path);
  if (!f) throw std::runtime_error("cannot open passphrase file " + path + ": no such file");
  if (f->kind() != os::Kind::kRegular) throw std::runtime_error("passphrase file " + path + " is not a regular file");
  if (f->privacy().open_to_others)
    throw std::runtime_error("passphrase file " + path + " is accessible by others (chmod 600 it)");
  const std::uint64_t size = f->size();
  if (size > 4096) throw std::runtime_error("passphrase file " + path + " is larger than 4096 bytes");
  SecretBytes out(static_cast<std::size_t>(size));
  std::size_t off = 0;
  while (off < out.size()) {
    const std::size_t k = f->read(out.data() + off, out.size() - off);
    if (k == 0) break;
    off += k;
  }
  if (off != out.size()) throw std::runtime_error("cannot read passphrase file " + path);
  std::size_t n = out.size();
  if (n && out.data()[n - 1] == '\n') --n;
  if (n && out.data()[n - 1] == '\r') --n;
  if (n == 0) throw std::runtime_error("passphrase file " + path + " is empty");
  return SecretBytes(ByteView(out.data(), n));
}

inline SecretBytes promptPassphrase(const char* prompt) {
  SecretBytes out = os::readPassphrase(prompt);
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
