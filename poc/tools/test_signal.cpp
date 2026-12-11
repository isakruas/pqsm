// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// pqsm_test_signal PID stop|reopen: asks a running pqsm daemon to stop
// cleanly or to reopen its log file (os::requestStop, os::requestLogReopen:
// SIGTERM and SIGHUP on POSIX, the daemon's named events on Windows). Used
// by the end-to-end tests; PID is the "pid" line of the daemon's ready file.
#include <cstdio>
#include <cstdlib>
#include <string>

#include "pqsm/os.hpp"

int main(int argc, char** argv) {
  if (argc != 3) {
    std::fputs("usage: pqsm_test_signal PID stop|reopen\n", stderr);
    return 2;
  }
  const unsigned long pid = std::strtoul(argv[1], nullptr, 10);
  const std::string what = argv[2];
  bool ok;
  if (what == "stop") ok = pqsm::os::requestStop(pid);
  else if (what == "reopen") ok = pqsm::os::requestLogReopen(pid);
  else {
    std::fputs("usage: pqsm_test_signal PID stop|reopen\n", stderr);
    return 2;
  }
  if (!ok) {
    std::fprintf(stderr, "pqsm_test_signal: cannot reach process %lu\n", pid);
    return 1;
  }
  return 0;
}
