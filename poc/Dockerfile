# Build environment for the PQSM proof of concept.
# BoringSSL is pinned to a specific commit of its main branch.
FROM debian:trixie

ARG BORINGSSL_COMMIT=e03ce00244c9e38f60a52245d3c8a4e4669780ea

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        ca-certificates git cmake ninja-build clang lld libclang-rt-dev g++ golang-go perl python3 \
    && rm -rf /var/lib/apt/lists/*

# Fetch exactly the pinned commit (no branch tip).
RUN git init -q /opt/boringssl-src \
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
    && echo "${BORINGSSL_COMMIT}" > /opt/boringssl/COMMIT

ENV BORINGSSL_ROOT=/opt/boringssl BORINGSSL_SRC=/opt/boringssl-src
