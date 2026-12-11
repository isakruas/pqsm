#!/bin/sh
# Builds and tests statically linked Linux programs (musl, Alpine) for one
# Docker platform; they run on any Linux distribution of that architecture.
#   ci/build-linux-static.sh PLATFORM WORK_DIR    (e.g. linux/arm64 build/static-arm64)
# A platform other than the host's needs QEMU registered (binfmt).
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
PLATFORM=$1
WORK=$2
ALPINE=alpine:3.23
exec docker run --rm --platform "$PLATFORM" -v "$HERE/..":/repo -w /repo/poc -e CTEST_ARGS="${CTEST_ARGS:-}" "$ALPINE" sh -c "
  set -e
  apk add -q build-base cmake samurai git linux-headers coreutils grep tar
  echo \"machine: \$(uname -m)\"
  CMAKE_ARGS=-DPQSM_STATIC=ON ci/build-native.sh '$WORK'
"
