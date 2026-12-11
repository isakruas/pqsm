#!/bin/sh
# SPDX-FileCopyrightText: 2026 Isak Ruas
# SPDX-License-Identifier: AGPL-3.0-only
# Build and test the PQSM implementation inside the Docker image (BoringSSL pinned).
#   ./run.sh            build image, then: g++ and clang++ builds (-Werror) + ctest,
#                       ASan/UBSan build + ctest, libFuzzer run (FUZZ_SECONDS, default 120)
#   FUZZ_SECONDS=0 ./run.sh   skip fuzzing
# Inside the container (BORINGSSL_ROOT set) it runs the steps directly.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
FUZZ_SECONDS=${FUZZ_SECONDS:-120}

if [ -z "${BORINGSSL_ROOT:-}" ]; then
  docker build -t pqsm-poc "$HERE"
  exec docker run --rm -e FUZZ_SECONDS="$FUZZ_SECONDS" -v "$HERE":/src -w /src pqsm-poc ./run.sh
fi

cd "$HERE"
# Symbolized reports of the sanitizers and of libFuzzer.
for s in $(command -v llvm-symbolizer) /usr/lib/llvm-*/bin/llvm-symbolizer; do
  [ -x "$s" ] && { export ASAN_SYMBOLIZER_PATH="$s"; break; }
done
echo "BoringSSL commit: $(cat "$BORINGSSL_ROOT/COMMIT")"
for CXX in g++ clang++; do
  echo "=== $CXX: build (-Wall -Wextra -Wpedantic -Werror) and test ==="
  cmake -S . -B "build/$CXX" -G Ninja -DCMAKE_CXX_COMPILER="$CXX" -DCMAKE_BUILD_TYPE=RelWithDebInfo >/dev/null
  ninja -C "build/$CXX"
  ctest --test-dir "build/$CXX" --output-on-failure
done

echo "=== clang++ with -fsanitize=address,undefined: build and test ==="
cmake -S . -B build/asan -G Ninja -DCMAKE_CXX_COMPILER=clang++ -DCMAKE_BUILD_TYPE=Debug -DPQSM_SANITIZE=ON >/dev/null
ninja -C build/asan
ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
  ctest --test-dir build/asan --output-on-failure --timeout 1800

if [ "$FUZZ_SECONDS" -gt 0 ]; then
  echo "=== libFuzzer: decode + receive for ${FUZZ_SECONDS}s ==="
  cmake -S . -B build/fuzz -G Ninja -DCMAKE_CXX_COMPILER=clang++ -DCMAKE_BUILD_TYPE=RelWithDebInfo -DPQSM_FUZZ=ON >/dev/null
  ninja -C build/fuzz fuzz_receive pqsm_gen_vectors
  mkdir -p build/fuzz/corpus
  ./build/fuzz/pqsm_gen_vectors --corpus build/fuzz/corpus
  ./build/fuzz/fuzz_receive -max_total_time="$FUZZ_SECONDS" -max_len=20000 -print_final_stats=1 \
    -artifact_prefix=build/fuzz/ build/fuzz/corpus
fi
echo "=== all done ==="
