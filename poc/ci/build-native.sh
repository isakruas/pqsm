#!/bin/sh
# SPDX-FileCopyrightText: 2026 Isak Ruas
# SPDX-License-Identifier: AGPL-3.0-only
# Builds the PQSM programs without Docker: BoringSSL at the pinned commit
# (BORINGSSL_COMMIT), then this directory with -Werror, then the tests.
# Used for macOS and for Windows (llvm-mingw, in the shell of Git for
# Windows); Linux uses the Docker image (run.sh).
#
#   ci/build-native.sh WORK_DIR
#
# Environment:
#   CC, CXX          compilers (default: the system's)
#   CMAKE_ARGS       more CMake arguments for both builds (e.g. a cross toolchain)
#   PQSM_CMAKE_ARGS  more CMake arguments for this directory only (e.g. -DPQSM_STATIC=ON)
#   SKIP_TESTS=1     build only
#   CTEST_ARGS       more ctest arguments
# The programs end up in WORK_DIR/pqsm/.
set -eu
# Only BoringSSL's headers and library: nothing from the environment.
unset CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH OBJC_INCLUDE_PATH LIBRARY_PATH
HERE=$(cd "$(dirname "$0")/.." && pwd)
WORK=$1
COMMIT=$(cat "$HERE/BORINGSSL_COMMIT")
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)
# Paths for native programs (C:/... in the shell of Git for Windows).
npath() { if command -v cygpath > /dev/null 2>&1; then cygpath -m "$1"; else printf '%s' "$1"; fi; }

SRC="$WORK/boringssl-src"
if [ ! -d "$SRC/.git" ]; then
  git init -q "$SRC"
  git -C "$SRC" fetch -q --depth 1 https://boringssl.googlesource.com/boringssl "$COMMIT"
  git -C "$SRC" checkout -q FETCH_HEAD
fi
test "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT"

echo "=== BoringSSL $COMMIT ==="
# shellcheck disable=SC2086
cmake -S "$(npath "$SRC")" -B "$(npath "$WORK/boringssl-build")" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DBUILD_TESTING=OFF ${CMAKE_ARGS:-} > /dev/null
ninja -C "$WORK/boringssl-build" crypto
rm -rf "$WORK/boringssl"
mkdir -p "$WORK/boringssl/lib" "$WORK/boringssl/include"
cp -r "$SRC/include/openssl" "$WORK/boringssl/include/"
cp "$WORK/boringssl-build/libcrypto.a" "$WORK/boringssl/lib/"

echo "=== PQSM (-Wall -Wextra -Wpedantic -Werror) ==="
# shellcheck disable=SC2086
cmake -S "$(npath "$HERE")" -B "$(npath "$WORK/pqsm")" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DBORINGSSL_ROOT="$(npath "$WORK/boringssl")" -DBORINGSSL_SRC="$(npath "$SRC")" ${CMAKE_ARGS:-} ${PQSM_CMAKE_ARGS:-} > /dev/null
ninja -C "$WORK/pqsm"
if [ "${SKIP_TESTS:-}" != 1 ]; then
  echo "=== tests ==="
  # shellcheck disable=SC2086
  ctest --test-dir "$(npath "$WORK/pqsm")" --output-on-failure --timeout 1800 ${CTEST_ARGS:-}
fi
echo "=== done ==="
