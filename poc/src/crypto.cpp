// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/crypto.hpp"

#include <openssl/aead.h>
#include <openssl/bytestring.h>
#include <openssl/evp.h>
#include <openssl/hkdf.h>
#include <openssl/digest.h>
#include <openssl/curve25519.h>
#include <openssl/hpke.h>
#include <openssl/mem.h>
#include <openssl/mldsa.h>
#include <openssl/mlkem.h>
#include <openssl/rand.h>
#include <openssl/sha.h>

#include <stdexcept>

#include "det_sign.hpp"

namespace pqsm {

void cleanse(void* p, std::size_t n) noexcept { OPENSSL_cleanse(p, n); }

std::string toHex(ByteView b) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(b.size() * 2);
  for (auto c : b) {
    s.push_back(k[c >> 4]);
    s.push_back(k[c & 15]);
  }
  return s;
}

Bytes fromHex(std::string_view h) {
  if (h.size() % 2) throw std::invalid_argument("odd hex length");
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    throw std::invalid_argument("bad hex digit");
  };
  Bytes out(h.size() / 2);
  for (std::size_t i = 0; i < out.size(); ++i)
    out[i] = static_cast<std::uint8_t>(nib(h[2 * i]) << 4 | nib(h[2 * i + 1]));
  return out;
}

Bytes sha256(ByteView data) {
  Bytes out(SHA256_DIGEST_LENGTH);
  SHA256(data.data(), data.size(), out.data());
  return out;
}

void randomBytes(std::uint8_t* out, std::size_t n) {
  if (!RAND_bytes(out, n)) throw std::runtime_error("RAND_bytes failed");
}

NodeId computeNodeId(Suite s, ByteView ik) {
  Writer w;
  w.str("PQSM-v1-node-id").u8(0x00).u8(u8(s)).raw(ik);
  Bytes h = sha256(w.out);
  NodeId id;
  std::copy(h.begin(), h.end(), id.begin());
  return id;
}

// ---------------------------------------------------------------- Identity

void Identity::MlDsaDeleter::operator()(MLDSA65_private_key* k) const noexcept {
  OPENSSL_cleanse(k, sizeof(*k));
  delete k;
}

Identity::Identity(Identity&&) noexcept = default;
Identity& Identity::operator=(Identity&&) noexcept = default;
Identity::~Identity() = default;

static void ed25519FromSeed(SecretBytes& sk, Bytes& pk, ByteView seed) {
  if (seed.size() != 32) throw std::invalid_argument("Ed25519 seed must be 32 bytes");
  sk = SecretBytes(64);
  std::uint8_t pub[32];
  ED25519_keypair_from_seed(pub, sk.data(), seed.data());
  pk.assign(pub, pub + 32);
}

Identity Identity::fromSeeds(Suite s, ByteView ed_seed, ByteView mldsa_seed) {
  Identity id;
  id.suite_ = s;
  Bytes ed_pk;
  ed25519FromSeed(id.ed25519_sk_, ed_pk, ed_seed);
  if (params(s).hybrid_signature) {
    if (mldsa_seed.size() != MLDSA_SEED_BYTES) throw std::invalid_argument("ML-DSA seed must be 32 bytes");
    id.mldsa_seed_ = SecretBytes(mldsa_seed);
    id.mldsa_sk_.reset(new MLDSA65_private_key);
    if (!MLDSA65_private_key_from_seed(id.mldsa_sk_.get(), mldsa_seed.data(), mldsa_seed.size()))
      throw std::runtime_error("MLDSA65_private_key_from_seed failed");
    MLDSA65_public_key pub;
    if (!MLDSA65_public_from_private(&pub, id.mldsa_sk_.get()))
      throw std::runtime_error("MLDSA65_public_from_private failed");
    CBB cbb;
    std::uint8_t* der = nullptr;
    std::size_t len = 0;
    if (!CBB_init(&cbb, MLDSA65_PUBLIC_KEY_BYTES) || !MLDSA65_marshal_public_key(&cbb, &pub) ||
        !CBB_finish(&cbb, &der, &len)) {
      CBB_cleanup(&cbb);
      throw std::runtime_error("MLDSA65_marshal_public_key failed");
    }
    id.pk_.assign(der, der + len);
    OPENSSL_free(der);
  }
  id.pk_.insert(id.pk_.end(), ed_pk.begin(), ed_pk.end());
  if (id.pk_.size() != params(s).Nik) throw std::logic_error("identity key size mismatch");
  return id;
}

Identity Identity::generate(Suite s) {
  SecretBytes ed(32), ml(32);
  randomBytes(ed.data(), ed.size());
  randomBytes(ml.data(), ml.size());
  return fromSeeds(s, ed.view(), ml.view());
}

Identity Identity::publicOnly(Suite s, ByteView pk) {
  if (pk.size() != params(s).Nik) throw std::invalid_argument("identity public key has the wrong length");
  Identity id;
  id.suite_ = s;
  id.pk_.assign(pk.begin(), pk.end());
  return id;
}

SecretBytes Identity::exportSeeds() const {
  if (!hasPrivateKey()) throw std::logic_error("identity private key has been deleted");
  SecretBytes out(32 + mldsa_seed_.size());
  std::copy_n(ed25519_sk_.data(), 32, out.data());
  if (mldsa_seed_.size()) std::copy_n(mldsa_seed_.data(), mldsa_seed_.size(), out.data() + 32);
  return out;
}

void Identity::deletePrivateKey() noexcept {
  ed25519_sk_.wipe();
  mldsa_seed_.wipe();
  mldsa_sk_.reset();  // the deleter wipes the key
}

Bytes Identity::sign(ByteView msg, SignMode mode) const {
  if (!hasPrivateKey()) throw std::logic_error("identity private key has been deleted");
  Bytes sig;
  if (mldsa_sk_) {
    sig.resize(MLDSA65_SIGNATURE_BYTES);
    int ok = 0;
    if (mode == SignMode::kHedged) {
      ok = MLDSA65_sign(sig.data(), mldsa_sk_.get(), msg.data(), msg.size(),
                        reinterpret_cast<const std::uint8_t*>(kMlDsaContext.data()), kMlDsaContext.size());
    } else {
      ok = detail::mldsa65SignDeterministic(sig.data(), mldsa_sk_.get(), msg, view(kMlDsaContext));
    }
    if (!ok) throw std::runtime_error("ML-DSA-65 signing failed");
  }
  std::uint8_t ed[64];
  if (!ED25519_sign(ed, msg.data(), msg.size(), ed25519_sk_.data()))
    throw std::runtime_error("Ed25519 signing failed");
  sig.insert(sig.end(), ed, ed + 64);
  return sig;
}

bool verify(Suite s, ByteView ik, ByteView msg, ByteView sig) {
  const SuiteParams& p = params(s);
  if (ik.size() != p.Nik || sig.size() != p.Nsig) return false;
  // Ed25519 component: BoringSSL's ED25519_verify rejects S >= L and uses the
  // cofactorless equation: it computes R' = [S]B - [k]A' and compares its
  // encoding with R (crypto/curve25519/curve25519.cc, ed25519_verify()).
  ByteView ed_pk = ik.last(32), ed_sig = sig.last(64);
  bool ok_ed = ED25519_verify(msg.data(), msg.size(), ed_sig.data(), ed_pk.data()) == 1;
  if (!p.hybrid_signature) return ok_ed;
  bool ok_ml = false;
  CBS cbs;
  CBS_init(&cbs, ik.data(), MLDSA65_PUBLIC_KEY_BYTES);
  MLDSA65_public_key pub;
  if (MLDSA65_parse_public_key(&pub, &cbs) && CBS_len(&cbs) == 0) {
    ok_ml = MLDSA65_verify(&pub, sig.data(), MLDSA65_SIGNATURE_BYTES, msg.data(), msg.size(),
                           reinterpret_cast<const std::uint8_t*>(kMlDsaContext.data()),
                           kMlDsaContext.size()) == 1;
  }
  return ok_ml && ok_ed;  // both components must be valid
}

// -------------------------------------------------------------- KemKeyPair

KemKeyPair::KemKeyPair() : key_(EVP_HPKE_KEY_new()) {
  if (!key_) throw std::bad_alloc();
}
KemKeyPair::KemKeyPair(KemKeyPair&& o) noexcept : key_(o.key_) { o.key_ = nullptr; }
KemKeyPair& KemKeyPair::operator=(KemKeyPair&& o) noexcept {
  if (this != &o) {
    if (key_) EVP_HPKE_KEY_free(key_);  // EVP_HPKE_KEY_cleanup zeroizes
    key_ = o.key_;
    o.key_ = nullptr;
  }
  return *this;
}
KemKeyPair::~KemKeyPair() {
  if (key_) EVP_HPKE_KEY_free(key_);
}

KemKeyPair KemKeyPair::generate() {
  KemKeyPair k;
  if (!EVP_HPKE_KEY_generate(k.key_, EVP_hpke_xwing())) throw std::runtime_error("EVP_HPKE_KEY_generate failed");
  return k;
}
KemKeyPair KemKeyPair::derive(ByteView ikm) {
  KemKeyPair k;
  if (!EVP_HPKE_KEY_derive(k.key_, EVP_hpke_xwing(), ikm.data(), ikm.size()))
    throw std::runtime_error("EVP_HPKE_KEY_derive failed");
  return k;
}
KemKeyPair KemKeyPair::fromPrivate(ByteView sk) {
  KemKeyPair k;
  if (!EVP_HPKE_KEY_init(k.key_, EVP_hpke_xwing(), sk.data(), sk.size()))
    throw std::runtime_error("EVP_HPKE_KEY_init failed");
  return k;
}
Bytes KemKeyPair::publicKey() const {
  Bytes out(EVP_HPKE_MAX_PUBLIC_KEY_LENGTH);
  std::size_t n = 0;
  if (!EVP_HPKE_KEY_public_key(key_, out.data(), &n, out.size())) throw std::runtime_error("public key");
  out.resize(n);
  return out;
}
SecretBytes KemKeyPair::privateKey() const {
  SecretBytes out(EVP_HPKE_MAX_PRIVATE_KEY_LENGTH);
  std::size_t n = 0;
  if (!EVP_HPKE_KEY_private_key(key_, out.data(), &n, out.size())) throw std::runtime_error("private key");
  out.resize(n);
  return out;
}

bool validKemPublicKey(ByteView pk) {
  if (pk.size() != EVP_HPKE_KEM_public_key_len(EVP_hpke_xwing())) return false;
  CBS cbs;
  CBS_init(&cbs, pk.data(), MLKEM768_PUBLIC_KEY_BYTES);
  auto* pub = new MLKEM768_public_key;
  bool ok = MLKEM768_parse_public_key(pub, &cbs) && CBS_len(&cbs) == 0;
  delete pub;
  return ok;
}

// ------------------------------------------------------------------- HPKE

HpkeSender::HpkeSender() : ctx_(EVP_HPKE_CTX_new()) {
  if (!ctx_) throw std::bad_alloc();
}
HpkeSender::HpkeSender(HpkeSender&& o) noexcept : ctx_(o.ctx_), enc_(std::move(o.enc_)), used_(o.used_) {
  o.ctx_ = nullptr;
}
HpkeSender& HpkeSender::operator=(HpkeSender&& o) noexcept {
  if (this != &o) {
    if (ctx_) EVP_HPKE_CTX_free(ctx_);
    ctx_ = o.ctx_;
    o.ctx_ = nullptr;
    enc_ = std::move(o.enc_);
    used_ = o.used_;
  }
  return *this;
}
HpkeSender::~HpkeSender() {
  if (ctx_) EVP_HPKE_CTX_free(ctx_);  // EVP_HPKE_CTX_cleanup wipes the AEAD key
}

std::optional<HpkeSender> HpkeSender::setup(ByteView pkR, ByteView info, std::optional<ByteView> seed) {
  HpkeSender s;
  s.enc_.resize(EVP_HPKE_MAX_ENC_LENGTH);
  std::size_t enc_len = 0;
  int ok;
  if (seed) {
    ok = EVP_HPKE_CTX_setup_sender_with_seed_for_testing(
        s.ctx_, s.enc_.data(), &enc_len, s.enc_.size(), EVP_hpke_xwing(), EVP_hpke_hkdf_sha256(),
        EVP_hpke_chacha20_poly1305(), pkR.data(), pkR.size(), info.data(), info.size(), seed->data(),
        seed->size());
  } else {
    ok = EVP_HPKE_CTX_setup_sender(s.ctx_, s.enc_.data(), &enc_len, s.enc_.size(), EVP_hpke_xwing(),
                                   EVP_hpke_hkdf_sha256(), EVP_hpke_chacha20_poly1305(), pkR.data(),
                                   pkR.size(), info.data(), info.size());
  }
  if (!ok) return std::nullopt;
  s.enc_.resize(enc_len);
  return std::optional<HpkeSender>(std::move(s));
}

Bytes HpkeSender::seal(ByteView aad, ByteView pt) {
  if (used_) throw std::logic_error("HPKE context already used for one message");
  used_ = true;
  Bytes out(pt.size() + EVP_HPKE_CTX_max_overhead(ctx_));
  std::size_t n = 0;
  if (!EVP_HPKE_CTX_seal(ctx_, out.data(), &n, out.size(), pt.data(), pt.size(), aad.data(), aad.size()))
    throw std::runtime_error("EVP_HPKE_CTX_seal failed");
  out.resize(n);
  return out;
}

std::optional<SecretBytes> openBase(const KemKeyPair& skR, ByteView enc, ByteView info, ByteView aad,
                                    ByteView ct) {
  EVP_HPKE_CTX* ctx = EVP_HPKE_CTX_new();
  if (!ctx) throw std::bad_alloc();
  std::unique_ptr<EVP_HPKE_CTX, decltype(&EVP_HPKE_CTX_free)> guard(ctx, &EVP_HPKE_CTX_free);
  if (!EVP_HPKE_CTX_setup_recipient(ctx, skR.get(), EVP_hpke_hkdf_sha256(), EVP_hpke_chacha20_poly1305(),
                                    enc.data(), enc.size(), info.data(), info.size()))
    return std::nullopt;
  SecretBytes pt(ct.size());
  std::size_t n = 0;
  if (!EVP_HPKE_CTX_open(ctx, pt.data(), &n, pt.size(), ct.data(), ct.size(), aad.data(), aad.size()))
    return std::nullopt;
  pt.resize(n);
  return std::optional<SecretBytes>(std::move(pt));
}

// ------------------------------------------------------- storage at rest

SecretBytes scrypt(ByteView password, ByteView salt, unsigned log2_n, std::uint32_t r, std::uint32_t p,
                   std::size_t out_len) {
  if (log2_n == 0 || log2_n > 30) throw std::invalid_argument("scrypt: log2(N) out of range");
  // Memory needed: 128 * r * N bytes, plus 128 * r * p; allow it explicitly.
  const std::uint64_t n = 1ull << log2_n;
  const std::size_t max_mem = static_cast<std::size_t>(128ull * r * (n + p) + (1u << 20));
  SecretBytes out(out_len);
  if (!EVP_PBE_scrypt(reinterpret_cast<const char*>(password.data()), password.size(), salt.data(), salt.size(), n,
                      r, p, max_mem, out.data(), out.size()))
    throw std::runtime_error("EVP_PBE_scrypt failed (parameters or memory)");
  return out;
}

SecretBytes hkdfSha256(ByteView ikm, ByteView salt, ByteView info, std::size_t out_len) {
  SecretBytes out(out_len);
  if (!HKDF(out.data(), out.size(), EVP_sha256(), ikm.data(), ikm.size(), salt.data(), salt.size(), info.data(),
            info.size()))
    throw std::runtime_error("HKDF failed");
  return out;
}

namespace {
struct AeadCtx {
  EVP_AEAD_CTX ctx;
  explicit AeadCtx(ByteView key) {
    if (key.size() != kAeadKeyLen) throw std::invalid_argument("AEAD key must be 32 bytes");
    if (!EVP_AEAD_CTX_init(&ctx, EVP_aead_xchacha20_poly1305(), key.data(), key.size(), kAeadTagLen, nullptr))
      throw std::runtime_error("EVP_AEAD_CTX_init failed");
  }
  ~AeadCtx() { EVP_AEAD_CTX_cleanup(&ctx); }
  AeadCtx(const AeadCtx&) = delete;
  AeadCtx& operator=(const AeadCtx&) = delete;
};
}  // namespace

Bytes aeadSeal(ByteView key, ByteView nonce, ByteView aad, ByteView pt) {
  if (nonce.size() != kAeadNonceLen) throw std::invalid_argument("AEAD nonce must be 24 bytes");
  AeadCtx c(key);
  Bytes out(pt.size() + kAeadTagLen);
  std::size_t n = 0;
  if (!EVP_AEAD_CTX_seal(&c.ctx, out.data(), &n, out.size(), nonce.data(), nonce.size(), pt.data(), pt.size(),
                         aad.data(), aad.size()))
    throw std::runtime_error("EVP_AEAD_CTX_seal failed");
  out.resize(n);
  return out;
}

std::optional<SecretBytes> aeadOpen(ByteView key, ByteView nonce, ByteView aad, ByteView ct) {
  if (nonce.size() != kAeadNonceLen || ct.size() < kAeadTagLen) return std::nullopt;
  AeadCtx c(key);
  SecretBytes out(ct.size());
  std::size_t n = 0;
  if (!EVP_AEAD_CTX_open(&c.ctx, out.data(), &n, out.size(), nonce.data(), nonce.size(), ct.data(), ct.size(),
                         aad.data(), aad.size()))
    return std::nullopt;
  out.resize(n);
  return std::optional<SecretBytes>(std::move(out));
}

bool constantTimeEqual(ByteView a, ByteView b) {
  return a.size() == b.size() && CRYPTO_memcmp(a.data(), b.data(), a.size()) == 0;
}

}  // namespace pqsm
