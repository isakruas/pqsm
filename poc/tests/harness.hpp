// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Minimal self-contained test harness.
#pragma once

#include <cstdio>
#include <exception>
#include <functional>
#include <string>
#include <vector>

namespace th {
struct Case {
  const char* name;
  std::function<void()> fn;
};
inline std::vector<Case>& cases() {
  static std::vector<Case> c;
  return c;
}
inline int& failures() {
  static int f = 0;
  return f;
}
inline int& checks() {
  static int c = 0;
  return c;
}
struct Reg {
  Reg(const char* n, std::function<void()> f) { cases().push_back({n, std::move(f)}); }
};
inline void fail(const char* file, int line, const std::string& msg) {
  ++failures();
  std::fprintf(stderr, "  FAIL %s:%d: %s\n", file, line, msg.c_str());
}
inline int run() {
  int failed_cases = 0;
  for (auto& c : cases()) {
    int before = failures();
    try {
      c.fn();
    } catch (const std::exception& e) {
      fail(__FILE__, __LINE__, std::string("exception: ") + e.what());
    }
    bool ok = failures() == before;
    if (!ok) ++failed_cases;
    std::printf("[%s] %s\n", ok ? " OK " : "FAIL", c.name);
  }
  std::printf("%zu cases, %d checks, %d failed cases\n", cases().size(), checks(), failed_cases);
  return failed_cases ? 1 : 0;
}
}  // namespace th

#define TH_CAT2(a, b) a##b
#define TH_CAT(a, b) TH_CAT2(a, b)
#define TEST(name)                                                   \
  static void TH_CAT(test_fn_, __LINE__)();                          \
  static th::Reg TH_CAT(test_reg_, __LINE__)(name, TH_CAT(test_fn_, __LINE__)); \
  static void TH_CAT(test_fn_, __LINE__)()
#define CHECK(cond)                                         \
  do {                                                      \
    ++th::checks();                                         \
    if (!(cond)) th::fail(__FILE__, __LINE__, #cond);       \
  } while (0)
#define CHECK_MSG(cond, msg)                                                   \
  do {                                                                         \
    ++th::checks();                                                            \
    if (!(cond)) th::fail(__FILE__, __LINE__, std::string(#cond " -- ") + (msg)); \
  } while (0)
#define CHECK_THROWS(expr)                                    \
  do {                                                        \
    ++th::checks();                                           \
    bool threw_ = false;                                      \
    try {                                                     \
      (void)(expr);                                           \
    } catch (...) {                                           \
      threw_ = true;                                          \
    }                                                         \
    if (!threw_) th::fail(__FILE__, __LINE__, "expected exception: " #expr); \
  } while (0)
#define TEST_MAIN() \
  int main() { return th::run(); }
