# SPDX-FileCopyrightText: 2026 Isak Ruas
# SPDX-License-Identifier: AGPL-3.0-only
# Build environment for the PQSM implementation.
# BoringSSL is pinned to a specific commit of its main branch.
FROM debian:trixie

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        ca-certificates git cmake ninja-build clang lld llvm libclang-rt-dev g++ golang-go perl python3 \
    && rm -rf /var/lib/apt/lists/*

# Fetch exactly the pinned commit (no branch tip): the one in BORINGSSL_COMMIT.
COPY BORINGSSL_COMMIT /opt/BORINGSSL_COMMIT
RUN BORINGSSL_COMMIT=$(cat /opt/BORINGSSL_COMMIT) \
    && git init -q /opt/boringssl-src \
    && cd /opt/boringssl-src \
    && git fetch -q --depth 1 https://boringssl.googlesource.com/boringssl ${BORINGSSL_COMMIT} \
    && git checkout -q FETCH_HEAD \
    && test "$(git rev-parse HEAD)" = "${BORINGSSL_COMMIT}"

RUN cmake -S /opt/boringssl-src -B /opt/boringssl-build -G Ninja \
        -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ \
        -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DBUILD_TESTING=OFF \
    && ninja -C /opt/boringssl-build crypto \
    && mkdir -p /opt/boringssl/lib /opt/boringssl/include \
    && cp -r /opt/boringssl-src/include/openssl /opt/boringssl/include/ \
    && cp /opt/boringssl-build/libcrypto.a /opt/boringssl/lib/ \
    && cp /opt/BORINGSSL_COMMIT /opt/boringssl/COMMIT

ENV BORINGSSL_ROOT=/opt/boringssl BORINGSSL_SRC=/opt/boringssl-src
