# PQSM proof of concept (C++20, BoringSSL)

A proof-of-concept implementation of `draft-ruas-cfrg-pqsm` (the
specification in `../draft-ruas-cfrg-pqsm.md`). Cryptography comes from
BoringSSL, pinned to commit `e03ce00244c9e38f60a52245d3c8a4e4669780ea`. The
PoC uses BoringSSL's HPKE with X-Wing (KEM `0x647A`, MLKEM768-X25519),
HKDF-SHA256 and ChaCha20-Poly1305, plus its Ed25519 and ML-DSA-65. The PoC
contains no HPKE or KEM code of its own.

## Scope

| Suite | Status |
|:-----:|--------|
| 0x01 Ed25519, MLKEM768-X25519 | implemented |
| 0x02 ML-DSA-65 + Ed25519, MLKEM768-X25519 | implemented |
| 0x03 Ed25519, MLKEM768-P256 | **not implemented**: BoringSSL has no HPKE KEM for MLKEM768-P256 |
| 0x04 ML-DSA-87 + Ed25519, MLKEM1024-P384 | **not implemented**: BoringSSL has no HPKE KEM for MLKEM1024-P384 |

Messages with suite 0x03 or 0x04 are rejected as "suite not supported"
(Outer Header rule, receive step 1), by nodes and by the relay alike.

## Build and test

Everything builds and runs inside the Docker image (Debian trixie, clang 19,
g++ 14, BoringSSL built at the pinned commit). Docker is rootless here, so
do not pass `--user`.

```sh
./run.sh                    # builds the image, then:
                            #  g++ and clang++ builds (-Wall -Wextra -Wpedantic -Werror) + ctest
                            #  clang++ -fsanitize=address,undefined build + ctest
                            #  libFuzzer run (FUZZ_SECONDS, default 120)
FUZZ_SECONDS=0 ./run.sh     # without fuzzing
```

To work by hand:

```sh
docker build -t pqsm-poc .
docker run --rm -v "$PWD":/src -w /src pqsm-poc sh -c \
  'cmake -S . -B build/clang -G Ninja -DCMAKE_CXX_COMPILER=clang++ && ninja -C build/clang && ctest --test-dir build/clang'
```

## Layout

* `include/pqsm/`, `src/`: library `pqsm`. It contains the codecs for every
  structure (`wire`), signatures, NodeID, prekeys and HPKE wrappers
  (`crypto`, all RAII; secrets are wiped). It also contains `Node`, with
  the 12 receive steps, and `Relay`.
* `demo/inproc_demo.cpp`: two nodes and a relay in one process. They
  exchange all three content types over both prekey kinds, for every
  implemented suite.
* `demo/tcp_demo.cpp`, `demo/run_tcp_demo.sh`: one relay process and two
  node processes on localhost, with uint32 length framing.
* `tests/`: a self-contained test harness run by ctest.
  * `test_kat`: official known-answer tests.
  * `test_wire`: codecs and length rules.
  * `test_node`: receive steps 1-11, bundle rules, relay and prekey lifecycle.
  * `test_security`: replay, one-time prekey reuse (including a malicious
    relay), forged signatures, envelope swapping, exhaustive single-byte
    corruption and cross-suite signature stripping.
  * `test_vectors`: checks that the vectors reproduce.
* `fuzz/fuzz_receive.cpp`: a libFuzzer target. It runs every decoder,
  `Node::receive`, `processBundle` and `Relay::handle` on the input. It
  also seals the input as an Inner Message to the test node, which makes
  receive steps 7-11 reachable.
* `tools/extract_kats.py`: extracts `tests/kat_vectors.inc` from the IETF
  text documents. `tools/gen_vectors.cpp` writes `test-vectors.json`.

## Known-answer tests

All of these run against BoringSSL:

* draft-ietf-hpke-pq-05 Appendix A.5, MLKEM768-X25519 with HKDF-SHA256 and
  ChaCha20Poly1305. The test checks DeriveKeyPair (pkRm, skRm), `enc`
  from ikmE, all 10 encryptions and all 5 exports. These are the same
  algorithms as suites 0x01 and 0x02.
* draft-ietf-hpke-pq-05 A.2 (ML-KEM-768) and A.3 (ML-KEM-1024).
* draft-irtf-cfrg-concrete-hybrid-kems-03 Appendix A.2, all 10
  MLKEM768-X25519 vectors (key derivation, EncapsDerand, Decaps).
* RFC 9180 A.1.1, A.2.1 and A.3.1 (base mode).
* RFC 8032 7.1 TEST 1-3. The test also checks that S + L is rejected.

## Test vectors

`test-vectors.json` comes from `pqsm_gen_vectors test-vectors.json`, and
`test_vectors` checks that it reproduces byte for byte. For each suite it
contains:

* the identity seeds and keys, and the NodeIDs;
* every prekey, with its ikm, private key, public key and record;
* the Publish messages and three Bundles;
* three Sealed Messages: Data and Data Request (alice to bob, through bob's
  one-time prekeys) and an Acknowledgment (bob to alice, through alice's
  signed prekey). Each one lists `ikmE`, `info`, `aad`, `enc`, the Inner
  Message, the ciphertext and the full bytes.

Determinism works as follows:

* Seeds: `seed(node,label,n) = SHA256("PQSM-PoC-test-seed" || 0x00 || node
  || 0x00 || label || 0x00 || uint32(i))` for i = 0, 1, ..., truncated to
  n bytes.
* Ed25519: from the RFC 8032 seed. Ed25519 signing is always deterministic.
* ML-DSA-65: the key comes from the FIPS 204 seed. Signatures use the
  deterministic variant (rnd = 0^32), and **only for vectors**. BoringSSL's
  public API signs hedged only, so the generator calls its exported
  internal `BCM_mldsa65_sign_internal` (`src/det_sign.cpp`). Protocol use
  is always hedged.
* Prekeys: HPKE `DeriveKeyPair(ikm)` (`EVP_HPKE_KEY_derive`).
* Encapsulation: `EVP_HPKE_CTX_setup_sender_with_seed_for_testing` with a
  64-byte `ikmE` (ML-KEM m || X25519 ephemeral secret). This is
  EncapsDerand.
* The clock is fixed at 1798761600 (2027-01-01).

With these, every key, encapsulation and signature in the file is
deterministic.

## Implementation notes

The PoC follows the revised specification:

* The Inner Message overhead is 45 bytes.
* Step 2 handles a Bundle as a Bundle and rejects every other non-Sealed
  type. A Bundle that does not answer an outstanding Fetch is rejected.
  A Bundle answers the Fetch for `N = NodeID(suite, ik)` with the
  Bundle's suite. The Fetch stays outstanding until a Bundle answering it
  is accepted.
* The relay rejects a Publish whose kinds are wrong. It skips duplicate
  `prekey_id`s, including duplicates inside one Publish. It never puts an
  expired record in a Bundle.

The PoC also follows these rules from the specification:

* A Prekey Record of kind 0x01 is valid only if `not_after <= now +
  2592000`.
* Key validity requires the length to be `Npk` and the FIPS 203 Section
  7.2 check to pass; the X25519 part can be any 32 bytes.
* Ed25519 verification is cofactorless (BoringSSL's verifier).
* The relay rejects a Sealed Message that is too short.
* A sender does not reuse a one-time prekey it has already encrypted to.
* `makePublish` splits the one-time prekeys so that each `body_length`
  is at most 65535 (at most 49 one-time prekeys per Publish for suite
  0x01, and 12 for suite 0x02).

The TCP relay binds a connection to the NodeID of the Publish it sent.
Retrieval is out of scope in the specification, and this binding is
unauthenticated.

BoringSSL behaviour: its X-Wing returns an error when the X25519 output is
all zero (a small-order point). The hybrid-KEM drafts have no such check.
Such a message is rejected at step 6.
