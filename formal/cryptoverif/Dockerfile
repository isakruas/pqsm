# CryptoVerif 2.13 (https://cryptoverif.inria.fr), built from source with the
# OCaml compiler of the Alpine distribution. The tarball is pinned by SHA-256.
FROM alpine:3.21
RUN apk add --no-cache ocaml build-base curl m4
ARG CV_VERSION=2.13
ARG CV_SHA256=e6edb422a065bd7d59a452110c1b200104b74d87418eb3e5113a3ff18ec538f5
WORKDIR /opt
RUN curl -fsSL -o cv.tar.gz https://cryptoverif.inria.fr/cryptoverif${CV_VERSION}.tar.gz \
 && echo "${CV_SHA256}  cv.tar.gz" | sha256sum -c - \
 && tar xzf cv.tar.gz && rm cv.tar.gz \
 && cd cryptoverif${CV_VERSION} && ./build \
 && ln -s /opt/cryptoverif${CV_VERSION} /opt/cryptoverif
ENV PATH=/opt/cryptoverif:$PATH
WORKDIR /work
