// PQSM message structures and their encodings ("Message Format", "Prekeys").
// Every decoder enforces every length rule of the specification and throws
// DecodeError on violation; decoders never accept trailing bytes.
#pragma once

#include <optional>
#include <vector>

#include "pqsm/bytes.hpp"
#include "pqsm/suite.hpp"

namespace pqsm {

enum class MsgType : std::uint8_t { kSealed = 0x01, kPublish = 0x02, kFetch = 0x03, kBundle = 0x04 };
enum class ContentType : std::uint8_t { kData = 0x01, kAck = 0x02, kRequest = 0x03 };
enum class PrekeyKind : std::uint8_t { kSigned = 0x01, kOneTime = 0x02 };
enum class AckStatus : std::uint8_t { kSuccess = 0x00, kProcessingError = 0x01, kNotFound = 0x02 };

inline constexpr std::uint8_t kVersion = 0x01;
inline constexpr std::uint64_t kMaxSignedPrekeyLifetime = 2592000;  // 30 days

// A set of suites a receiver supports (bit i = suite value i).
struct SuiteSet {
  std::uint32_t bits = 0;
  static SuiteSet all() { return SuiteSet{(1u << 1) | (1u << 2)}; }  // implemented suites
  static SuiteSet of(Suite s) { return SuiteSet{1u << u8(s)}; }
  bool contains(std::uint8_t v) const { return v < 32 && (bits >> v & 1u) && suiteParams(v).has_value(); }
};

struct OuterHeader {
  std::uint8_t version = kVersion;
  MsgType type{};
  Suite suite{};
  std::uint8_t flags = 0;
  std::uint32_t body_length = 0;
};

// Validates the Outer Header of a complete message (step 1 / "Outer Header"):
// at least 8 bytes, version 0x01, known type, supported suite, flags 0x00 and
// total length exactly 8 + body_length.
OuterHeader decodeHeader(ByteView msg, SuiteSet supported);
Bytes encodeHeader(MsgType t, Suite s, std::uint32_t body_length);

struct PrekeyRecord {
  std::uint8_t kind = 0;  // raw value; validity checks the kind
  std::uint32_t prekey_id = 0;
  std::uint64_t not_after = 0;
  Bytes prekey_pk;   // Npk
  Bytes signature;   // Nsig
  bool operator==(const PrekeyRecord&) const = default;
};
void encodePrekeyRecord(Writer& w, const SuiteParams& p, const PrekeyRecord& r);
PrekeyRecord decodePrekeyRecord(Reader& r, const SuiteParams& p);

// prekey_signed_data = "PQSM-v1-prekey" || 0x00 || uint8(Suite) || NodeID
//   || uint8(kind) || uint32(prekey_id) || uint64(not_after) || prekey_pk
Bytes prekeySignedData(Suite s, const NodeId& owner, std::uint8_t kind, std::uint32_t prekey_id,
                       std::uint64_t not_after, ByteView prekey_pk);

// Returns nullopt if the record is valid for (IK, NodeID) at time `now`,
// otherwise the reason. Validity: kind 0x01/0x02, not_after > now,
// not_after <= now + 2592000 for kind 0x01, the KEM public key is valid
// (FIPS 203 Section 7.2 check; any X25519 string), signature verifies.
std::optional<std::string> prekeyRecordError(Suite s, ByteView ik, const NodeId& owner,
                                             const PrekeyRecord& r, std::uint64_t now);

struct PublishBody {
  Bytes ik;
  PrekeyRecord signed_prekey;
  std::vector<PrekeyRecord> one_time_prekeys;
};
Bytes encodePublish(Suite s, const PublishBody& b);
PublishBody decodePublishBody(const SuiteParams& p, ByteView body);

struct FetchBody {
  NodeId node_id{};
};
Bytes encodeFetch(Suite s, const NodeId& id);
FetchBody decodeFetchBody(ByteView body);

struct BundleBody {
  Bytes ik;
  PrekeyRecord signed_prekey;
  std::optional<PrekeyRecord> one_time_prekey;
};
Bytes encodeBundle(Suite s, const BundleBody& b);
BundleBody decodeBundleBody(const SuiteParams& p, ByteView body);

struct SealedBody {
  NodeId receiver{};
  std::uint8_t prekey_kind = 0;
  std::uint32_t prekey_id = 0;
  Bytes enc;         // Nenc
  Bytes ciphertext;  // body_length - 37 - Nenc
};
// Requires body_length >= 37 + Nenc + Nt + 45 + Nik + Nsig.
SealedBody decodeSealedBody(const SuiteParams& p, ByteView body);
Bytes encodeSealed(Suite s, const SealedBody& b);
// Outer Header || receiver || prekey_kind || prekey_id, for a body length.
Bytes envelopeHeader(Suite s, std::uint32_t body_length, const NodeId& receiver, std::uint8_t kind,
                     std::uint32_t prekey_id);

// info = "PQSM-v1-sealed" || 0x00 || uint8(Suite) || receiver
//        || uint8(prekey_kind) || uint32(prekey_id)
Bytes sealedInfo(Suite s, const NodeId& receiver, std::uint8_t kind, std::uint32_t prekey_id);

struct InnerMessage {
  std::uint8_t content_type = 0;
  NodeId sender{};
  Bytes sender_ik;  // Nik
  std::uint64_t sequence = 0;
  Bytes content;
  Bytes signature;  // Nsig
};
Bytes encodeInner(const SuiteParams& p, const InnerMessage& m);
// Parses an Inner Message and applies the rules of receive step 7.
InnerMessage decodeInner(const SuiteParams& p, ByteView pt);
std::size_t innerSize(const SuiteParams& p, std::size_t content_length);

// message_signed_data = "PQSM-v1-message" || 0x00 || EnvelopeHeader || enc
//   || uint8(content_type) || sender || sender_ik || uint64(sequence)
//   || uint32(content_length) || content
Bytes messageSignedData(ByteView envelope_header, ByteView enc, std::uint8_t content_type,
                        const NodeId& sender, ByteView sender_ik, std::uint64_t sequence, ByteView content);

// Content structures.
struct DataContent {
  NodeId data_id{};
  Bytes payload;
};
struct AckContent {
  std::uint64_t acked_sequence = 0;
  NodeId message_hash{};
  std::uint8_t status = 0;
};
struct RequestContent {
  NodeId data_id{};
};
Bytes encodeData(const DataContent& c);
Bytes encodeAck(const AckContent& c);
Bytes encodeRequest(const RequestContent& c);
DataContent decodeData(ByteView c);
AckContent decodeAck(ByteView c);       // length only; status checked at step 11
RequestContent decodeRequest(ByteView c);
// content_length constraint of a content type (step 7); false for unknown types.
bool contentLengthOk(std::uint8_t content_type, std::size_t len);

}  // namespace pqsm
