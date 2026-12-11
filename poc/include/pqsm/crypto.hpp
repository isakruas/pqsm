// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Cryptographic building blocks for PQSM, on top of BoringSSL.
// All BoringSSL objects are owned by RAII types; secret material is wiped.
#pragma once

#include <memory>
#include <optional>

#include "pqsm/bytes.hpp"
#include "pqsm/suite.hpp"

struct evp_hpke_key_st;
struct evp_hpke_ctx_st;
struct MLDSA65_private_key;

namespace pqsm {

Bytes sha256(ByteView data);
void randomBytes(std::uint8_t* out, std::size_t n);

// NodeID = SHA256("PQSM-v1-node-id" || 0x00 || uint8(Suite) || IK)
NodeId computeNodeId(Suite s, ByteView ik);

// Signing mode. kHedged is the default for every protocol use; kDeterministic
// (ML-DSA with rnd = 0^32) exists only to produce reproducible test vectors.
// Ed25519 (RFC 8032) is deterministic by construction.
enum class SignMode { kHedged, kDeterministic };

inline constexpr std::string_view kMlDsaContext = "PQSM-v1";

// Long-term identity key pair of a node for one suite ("Signatures").
class Identity {
 public:
  // Fresh random identity.
  static Identity generate(Suite s);
  // Deterministic identity: Ed25519 from a 32-byte RFC 8032 private key
  // (seed) and, for suite 0x02, ML-DSA-65 from a 32-byte FIPS 204 seed xi.
  static Identity fromSeeds(Suite s, ByteView ed25519_seed, ByteView mldsa_seed);
  // An identity of which only the public key is known (its private key was
  // deleted). Throws std::invalid_argument if `pk` is not Nik bytes.
  static Identity publicOnly(Suite s, ByteView pk);

  Identity(Identity&&) noexcept;
  Identity& operator=(Identity&&) noexcept;
  Identity(const Identity&) = delete;
  Identity& operator=(const Identity&) = delete;
  ~Identity();

  Suite suite() const { return suite_; }
  // Encoded identity public key IK (Nik bytes): ed25519_pk, or
  // mldsa_pk || ed25519_pk.
  const Bytes& publicKey() const { return pk_; }
  // Sign(sk, msg): Ed25519 signature, or ML-DSA(ctx="PQSM-v1") || Ed25519.
  // Throws std::logic_error once the private key has been deleted.
  Bytes sign(ByteView msg, SignMode mode = SignMode::kHedged) const;
  // Deletes (wipes) the private key; the public key stays available
  // ("Retiring One's Own Identity Key").
  void deletePrivateKey() noexcept;
  bool hasPrivateKey() const noexcept { return ed25519_sk_.size() != 0; }
  // The seeds from which the private key is derived: the 32-byte Ed25519
  // seed, followed for suite 0x02 by the 32-byte ML-DSA-65 seed. Used only
  // to store the key encrypted at rest. Throws std::logic_error once deleted.
  SecretBytes exportSeeds() const;

 private:
  struct MlDsaDeleter {
    void operator()(MLDSA65_private_key* k) const noexcept;
  };
  Identity() = default;
  Suite suite_ = Suite::kEd25519_XWing;
  SecretBytes ed25519_sk_;  // 64 bytes: seed || public key (BoringSSL format)
  SecretBytes mldsa_seed_;  // 32 bytes, suite 0x02 only
  std::unique_ptr<MLDSA65_private_key, MlDsaDeleter> mldsa_sk_;
  Bytes pk_;
};

// Verify(pk, msg, sig) for the suite; for 0x02 both components must verify.
// Length mismatches return false.
bool verify(Suite s, ByteView ik, ByteView msg, ByteView sig);

// An HPKE KEM key pair of the suite's KEM (X-Wing = MLKEM768-X25519).
class KemKeyPair {
 public:
  static KemKeyPair generate();              // GenerateKeyPair()
  static KemKeyPair derive(ByteView ikm);    // DeriveKeyPair(ikm), draft-ietf-hpke-pq
  static KemKeyPair fromPrivate(ByteView sk); // DeserializePrivateKey (32-byte seed)
  KemKeyPair(KemKeyPair&&) noexcept;
  KemKeyPair& operator=(KemKeyPair&&) noexcept;
  KemKeyPair(const KemKeyPair&) = delete;
  KemKeyPair& operator=(const KemKeyPair&) = delete;
  ~KemKeyPair();

  Bytes publicKey() const;          // SerializePublicKey, Npk bytes
  SecretBytes privateKey() const;   // SerializePrivateKey, 32 bytes
  const evp_hpke_key_st* get() const { return key_; }

 private:
  KemKeyPair();
  evp_hpke_key_st* key_ = nullptr;
};

// "prekey_pk is a valid public key for the KEM": the length is Npk and the
// ML-KEM-768 encapsulation key passes the FIPS 203 modulus check (the X25519
// part is any 32-byte string). See README for why this is stricter than the
// identity DeserializePublicKey of draft-ietf-hpke-pq.
bool validKemPublicKey(ByteView pk);

// HPKE base-mode sender context; Seal may be called exactly once.
class HpkeSender {
 public:
  // SetupBaseS(pkR, info). `test_seed` (64 bytes: ML-KEM m || X25519 ephemeral
  // secret) makes the encapsulation deterministic; vectors only.
  static std::optional<HpkeSender> setup(ByteView pkR, ByteView info,
                                         std::optional<ByteView> test_seed = std::nullopt);
  HpkeSender(HpkeSender&&) noexcept;
  HpkeSender& operator=(HpkeSender&&) noexcept;
  HpkeSender(const HpkeSender&) = delete;
  HpkeSender& operator=(const HpkeSender&) = delete;
  ~HpkeSender();

  const Bytes& enc() const { return enc_; }
  // The context's Seal; throws std::logic_error on a second call.
  Bytes seal(ByteView aad, ByteView pt);

 private:
  HpkeSender();
  evp_hpke_ctx_st* ctx_ = nullptr;
  Bytes enc_;
  bool used_ = false;
};

// OpenBase(enc, skR, info, aad, ct); nullopt on any failure.
std::optional<SecretBytes> openBase(const KemKeyPair& skR, ByteView enc, ByteView info, ByteView aad,
                                    ByteView ct);

// ------------------------------------------------------------------------
// Primitives used to store state at rest (not part of the protocol). All of
// them are BoringSSL's.

// scrypt (RFC 7914) with cost N = 2^log2_n, r and p: EVP_PBE_scrypt.
SecretBytes scrypt(ByteView password, ByteView salt, unsigned log2_n, std::uint32_t r, std::uint32_t p,
                   std::size_t out_len);
// HKDF-SHA256 (RFC 5869): HKDF().
SecretBytes hkdfSha256(ByteView ikm, ByteView salt, ByteView info, std::size_t out_len);
// XChaCha20-Poly1305 (EVP_aead_xchacha20_poly1305): 32-byte key, 24-byte
// nonce, 16-byte tag appended to the ciphertext.
inline constexpr std::size_t kAeadKeyLen = 32, kAeadNonceLen = 24, kAeadTagLen = 16;
Bytes aeadSeal(ByteView key, ByteView nonce, ByteView aad, ByteView plaintext);
std::optional<SecretBytes> aeadOpen(ByteView key, ByteView nonce, ByteView aad, ByteView ciphertext);
// Constant-time comparison (CRYPTO_memcmp); false if the lengths differ.
bool constantTimeEqual(ByteView a, ByteView b);

}  // namespace pqsm
