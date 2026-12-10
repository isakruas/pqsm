// ECDP cipher suites ("Cipher Suites" section of the specification).
#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>

namespace ecdp {

enum class Suite : std::uint8_t {
  kEd25519_XWing = 0x01,       // Ed25519, MLKEM768-X25519, HKDF-SHA256, ChaCha20Poly1305
  kMlDsa65Ed25519_XWing = 0x02, // ML-DSA-65 + Ed25519, same HPKE suite
  // 0x03 (MLKEM768-P256) and 0x04 (MLKEM1024-P384) are defined by the
  // specification but NOT implemented: BoringSSL has no HPKE KEM for them.
};

struct SuiteParams {
  Suite suite;
  std::size_t Nik, Nsig, Npk, Nenc, Nt;
  bool hybrid_signature;  // ML-DSA-65 + Ed25519
};

// Size table of the specification, implemented suites only.
inline constexpr SuiteParams kSuite01{Suite::kEd25519_XWing, 32, 64, 1216, 1120, 16, false};
inline constexpr SuiteParams kSuite02{Suite::kMlDsa65Ed25519_XWing, 1984, 3373, 1216, 1120, 16, true};

// Returns the parameters of an implemented suite, or nullopt (0x03, 0x04 and
// every unassigned value are "not supported").
inline std::optional<SuiteParams> suiteParams(std::uint8_t v) {
  switch (v) {
    case 0x01: return kSuite01;
    case 0x02: return kSuite02;
    default: return std::nullopt;
  }
}
inline const SuiteParams& params(Suite s) {
  return s == Suite::kEd25519_XWing ? kSuite01 : kSuite02;
}
inline std::uint8_t u8(Suite s) { return static_cast<std::uint8_t>(s); }

// HPKE algorithm identifiers shared by suites 0x01 and 0x02.
inline constexpr std::uint16_t kKemXWing = 0x647A;
inline constexpr std::uint16_t kKdfHkdfSha256 = 0x0001;
inline constexpr std::uint16_t kAeadChaCha20Poly1305 = 0x0003;

// Fixed part of an Inner Message: content_type(1) + sender(32) + sequence(8)
// + content_length(4) = 45 bytes ("Inner Message": 45 + Nik + content_length + Nsig).
inline constexpr std::size_t kInnerFixed = 45;
// Outer Header (8) + receiver (32) + prekey_kind (1) + prekey_id (4).
inline constexpr std::size_t kEnvelopeHeaderLen = 45;
inline constexpr std::size_t kPrekeyRecordFixed = 13;
// Largest body_length every implementation must accept ("Transport").
inline constexpr std::size_t kMaxPublishBody = 65535;

inline std::size_t prekeyRecordSize(const SuiteParams& p) { return kPrekeyRecordFixed + p.Npk + p.Nsig; }
inline std::size_t minSealedBody(const SuiteParams& p) {
  return 37 + p.Nenc + p.Nt + kInnerFixed + p.Nik + p.Nsig;
}

}  // namespace ecdp
