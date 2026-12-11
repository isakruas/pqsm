// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Known-answer tests against the official vectors of draft-ietf-hpke-pq-05
// (Appendix A), draft-irtf-cfrg-concrete-hybrid-kems-03 (Appendix A.2,
// MLKEM768-X25519), RFC 9180 (Appendix A, base mode) and RFC 8032 (7.1),
// all run against BoringSSL's implementations.
#include <openssl/bytestring.h>
#include <openssl/curve25519.h>
#include <openssl/hpke.h>
#include <openssl/xwing.h>

#include <map>
#include <memory>
#include <string>
#include <vector>

#include "pqsm/crypto.hpp"
#include "harness.hpp"

using namespace pqsm;

struct HpkeEncKat {
  int seq;
  const char *pt, *aad, *ct;
};
struct HpkeExpKat {
  const char* ctx;
  int L;
  const char* value;
};
struct HpkeKat {
  const char* name;
  int kem_id, kdf_id, aead_id;
  const char *info, *ikmE, *ikmR, *pkRm, *skRm, *enc;
  std::vector<HpkeEncKat> encs;
  std::vector<HpkeExpKat> exps;
};
struct HybridKat {
  const char *seed, *randomness, *ek, *dk, *ct, *ss;
};
struct Ed25519Kat {
  const char *sk, *pk, *msg, *sig;
};

#include "kat_vectors.inc"

namespace {

const EVP_HPKE_KEM* kemById(int id) {
  switch (id) {
    case 0x0020: return EVP_hpke_x25519_hkdf_sha256();
    case 0x0010: return EVP_hpke_p256_hkdf_sha256();
    case 0x647a: return EVP_hpke_xwing();
    case 0x0041: return EVP_hpke_mlkem768();
    case 0x0042: return EVP_hpke_mlkem1024();
  }
  return nullptr;
}
const EVP_HPKE_KDF* kdfById(int id) {
  switch (id) {
    case 1: return EVP_hpke_hkdf_sha256();
    case 2: return EVP_hpke_hkdf_sha384();
  }
  return nullptr;
}
const EVP_HPKE_AEAD* aeadById(int id) {
  switch (id) {
    case 1: return EVP_hpke_aes_128_gcm();
    case 2: return EVP_hpke_aes_256_gcm();
    case 3: return EVP_hpke_chacha20_poly1305();
  }
  return nullptr;
}

using KeyPtr = std::unique_ptr<EVP_HPKE_KEY, decltype(&EVP_HPKE_KEY_free)>;
using CtxPtr = std::unique_ptr<EVP_HPKE_CTX, decltype(&EVP_HPKE_CTX_free)>;

void runHpke(const HpkeKat& k) {
  const EVP_HPKE_KEM* kem = kemById(k.kem_id);
  const EVP_HPKE_KDF* kdf = kdfById(k.kdf_id);
  const EVP_HPKE_AEAD* aead = aeadById(k.aead_id);
  CHECK_MSG(kem && kdf && aead, k.name);
  if (!kem || !kdf || !aead) return;
  Bytes info = fromHex(k.info), ikmE = fromHex(k.ikmE), ikmR = fromHex(k.ikmR);

  // DeriveKeyPair(ikmR) -> (skRm, pkRm)
  KeyPtr key(EVP_HPKE_KEY_new(), &EVP_HPKE_KEY_free);
  CHECK(EVP_HPKE_KEY_derive(key.get(), kem, ikmR.data(), ikmR.size()));
  Bytes pk(EVP_HPKE_MAX_PUBLIC_KEY_LENGTH), sk(EVP_HPKE_MAX_PRIVATE_KEY_LENGTH);
  size_t n = 0;
  CHECK(EVP_HPKE_KEY_public_key(key.get(), pk.data(), &n, pk.size()));
  pk.resize(n);
  CHECK(EVP_HPKE_KEY_private_key(key.get(), sk.data(), &n, sk.size()));
  sk.resize(n);
  CHECK_MSG(toHex(pk) == k.pkRm, std::string(k.name) + ": pkRm");
  CHECK_MSG(toHex(sk) == k.skRm, std::string(k.name) + ": skRm");

  // SetupBaseS with the vector's encapsulation randomness -> enc.
  CtxPtr s(EVP_HPKE_CTX_new(), &EVP_HPKE_CTX_free);
  Bytes enc(EVP_HPKE_MAX_ENC_LENGTH);
  CHECK(EVP_HPKE_CTX_setup_sender_with_seed_for_testing(s.get(), enc.data(), &n, enc.size(), kem, kdf, aead,
                                                        pk.data(), pk.size(), info.data(), info.size(),
                                                        ikmE.data(), ikmE.size()));
  enc.resize(n);
  CHECK_MSG(toHex(enc) == k.enc, std::string(k.name) + ": enc");

  CtxPtr r(EVP_HPKE_CTX_new(), &EVP_HPKE_CTX_free);
  CHECK(EVP_HPKE_CTX_setup_recipient(r.get(), key.get(), kdf, aead, enc.data(), enc.size(), info.data(),
                                     info.size()));

  std::map<int, const HpkeEncKat*> bySeq;
  int maxSeq = 0;
  for (const auto& e : k.encs) {
    bySeq[e.seq] = &e;
    maxSeq = std::max(maxSeq, e.seq);
  }
  for (int seq = 0; seq <= maxSeq; ++seq) {
    auto it = bySeq.find(seq);
    Bytes pt = it != bySeq.end() ? fromHex(it->second->pt) : Bytes{0x00};
    Bytes aad = it != bySeq.end() ? fromHex(it->second->aad) : Bytes{};
    Bytes ct(pt.size() + EVP_HPKE_MAX_OVERHEAD);
    CHECK(EVP_HPKE_CTX_seal(s.get(), ct.data(), &n, ct.size(), pt.data(), pt.size(), aad.data(), aad.size()));
    ct.resize(n);
    if (it != bySeq.end()) CHECK_MSG(toHex(ct) == it->second->ct, std::string(k.name) + ": ct seq " + std::to_string(seq));
    Bytes back(ct.size());
    CHECK(EVP_HPKE_CTX_open(r.get(), back.data(), &n, back.size(), ct.data(), ct.size(), aad.data(), aad.size()));
    back.resize(n);
    CHECK(back == pt);
  }
  for (const auto& e : k.exps) {
    Bytes ctx = fromHex(e.ctx), out(static_cast<size_t>(e.L));
    CHECK(EVP_HPKE_CTX_export(r.get(), out.data(), out.size(), ctx.data(), ctx.size()));
    CHECK_MSG(toHex(out) == e.value, std::string(k.name) + ": export");
  }
}

}  // namespace

TEST("HPKE KATs (draft-ietf-hpke-pq-05 A.2/A.3/A.5, RFC 9180 A.1.1/A.2.1/A.3.1)") {
  CHECK(kHpkeKats.size() == 6);
  for (const auto& k : kHpkeKats) {
    std::printf("    %s: %zu encryptions, %zu exports\n", k.name, k.encs.size(), k.exps.size());
    runHpke(k);
  }
}

TEST("MLKEM768-X25519 KATs (draft-irtf-cfrg-concrete-hybrid-kems-03 A.2) via BoringSSL X-Wing") {
  CHECK(kXwingKats.size() == 10);
  for (const auto& v : kXwingKats) {
    Bytes seed = fromHex(v.seed), rnd = fromHex(v.randomness);
    CHECK(toHex(seed) == v.dk);  // decapsulation key = seed
    XWING_private_key priv;
    CBS cbs;
    CBS_init(&cbs, seed.data(), seed.size());
    CHECK(XWING_parse_private_key(&priv, &cbs));
    uint8_t ek[XWING_PUBLIC_KEY_BYTES];
    CHECK(XWING_public_from_private(ek, &priv));
    CHECK(toHex(ByteView(ek, sizeof ek)) == v.ek);
    CHECK(rnd.size() == 64);
    uint8_t ct[XWING_CIPHERTEXT_BYTES], ss[XWING_SHARED_SECRET_BYTES], ss2[XWING_SHARED_SECRET_BYTES];
    CHECK(XWING_encap_external_entropy(ct, ss, ek, rnd.data()));
    CHECK(toHex(ByteView(ct, sizeof ct)) == v.ct);
    CHECK(toHex(ByteView(ss, sizeof ss)) == v.ss);
    CHECK(XWING_decap(ss2, fromHex(v.ct).data(), &priv));
    CHECK(toHex(ByteView(ss2, sizeof ss2)) == v.ss);
  }
}

TEST("Ed25519 KATs (RFC 8032 7.1 TEST 1-3) and strict S < L") {
  for (const auto& v : kEd25519Kats) {
    Bytes seed = fromHex(v.sk), msg = fromHex(v.msg);
    Identity id = Identity::fromSeeds(Suite::kEd25519_XWing, seed, {});
    CHECK(toHex(id.publicKey()) == v.pk);
    Bytes sig = id.sign(msg);
    CHECK(toHex(sig) == v.sig);
    CHECK(verify(Suite::kEd25519_XWing, id.publicKey(), msg, sig));
    // S' = S + L (little endian): same group element, must be rejected.
    static const uint8_t L[32] = {0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7,
                                  0xa2, 0xde, 0xf9, 0xde, 0x14, 0,    0,    0,    0,    0,    0,
                                  0,    0,    0,    0,    0,    0,    0,    0,    0,    0x10};
    Bytes mal = sig;
    unsigned carry = 0;
    for (int i = 0; i < 32; ++i) {
      unsigned t = mal[32 + i] + L[i] + carry;
      mal[32 + i] = static_cast<uint8_t>(t);
      carry = t >> 8;
    }
    CHECK(carry == 0);
    CHECK(!verify(Suite::kEd25519_XWing, id.publicKey(), msg, mal));
  }
}

TEST("ML-DSA-65 + Ed25519: context PQSM-v1, hedged and deterministic") {
  Bytes msg = {1, 2, 3};
  Identity id = Identity::generate(Suite::kMlDsa65Ed25519_XWing);
  CHECK(id.publicKey().size() == 1984);
  Bytes h1 = id.sign(msg), h2 = id.sign(msg);
  CHECK(h1.size() == 3373);
  CHECK(h1 != h2);  // hedged: fresh randomness per signature
  CHECK(verify(Suite::kMlDsa65Ed25519_XWing, id.publicKey(), msg, h1));
  Bytes d1 = id.sign(msg, SignMode::kDeterministic), d2 = id.sign(msg, SignMode::kDeterministic);
  CHECK(d1 == d2);
  CHECK(verify(Suite::kMlDsa65Ed25519_XWing, id.publicKey(), msg, d1));
  // Wrong context: verifying with BoringSSL directly under an empty context fails.
  Bytes bad = d1;
  bad[0] ^= 1;  // ML-DSA part corrupted, Ed25519 part valid -> must fail
  CHECK(!verify(Suite::kMlDsa65Ed25519_XWing, id.publicKey(), msg, bad));
  bad = d1;
  bad.back() ^= 1;  // Ed25519 part corrupted, ML-DSA part valid -> must fail
  CHECK(!verify(Suite::kMlDsa65Ed25519_XWing, id.publicKey(), msg, bad));
}

TEST("BoringSSL X-Wing: small-order X25519 ciphertext component is an explicit decapsulation error") {
  // draft-irtf-cfrg-hybrid-kems / X-Wing do not check for an all-zero X25519
  // output; BoringSSL's X25519() does and makes XWING_decap fail. Documented
  // deviation (only reachable by a malicious sender; the message is rejected
  // at receive step 6 instead of failing AEAD authentication).
  KemKeyPair kp = KemKeyPair::generate();
  Bytes info = {1};
  auto s = HpkeSender::setup(kp.publicKey(), info);
  CHECK(s.has_value());
  Bytes ct = s->seal({}, Bytes{42});
  Bytes enc = s->enc();
  std::fill(enc.end() - 32, enc.end(), 0);  // u = 0 is a small-order point
  CHECK(!openBase(kp, enc, info, {}, ct).has_value());
}

TEST("validKemPublicKey: length and ML-KEM-768 modulus check") {
  KemKeyPair kp = KemKeyPair::generate();
  Bytes pk = kp.publicKey();
  CHECK(validKemPublicKey(pk));
  CHECK(!validKemPublicKey(ByteView(pk).first(pk.size() - 1)));
  Bytes bad = pk;
  bad[0] = 0xff;
  bad[1] |= 0x0f;  // first 12-bit coefficient = 0xfff >= q = 3329
  CHECK(!validKemPublicKey(bad));
  Bytes x = pk;
  std::fill(x.end() - 32, x.end(), 0);  // any 32 bytes are a valid X25519 key
  CHECK(validKemPublicKey(x));
}

TEST_MAIN()
