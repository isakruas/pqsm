// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// PQSM message structures and their encodings ("Message Format", "Prekeys").
// Every decoder enforces every length rule of the specification and throws
// DecodeError on violation; decoders never accept trailing bytes.
#pragma once

#include <array>
#include <optional>
#include <string_view>
#include <string>
#include <variant>
#include <vector>

#include "pqsm/bytes.hpp"
#include "pqsm/suite.hpp"

namespace pqsm {

enum class MsgType : std::uint8_t {
  kSealed = 0x01,
  kPublish = 0x02,
  kFetch = 0x03,
  kBundle = 0x04,
  kRevocation = 0x05,
  kRotation = 0x06,
  kRetrieveRequest = 0x07,
  kChallenge = 0x08,
  kRetrieve = 0x09,
  kRetrievalEnd = 0x0A,
  kRetrievalAck = 0x0B,
};
enum class ContentType : std::uint8_t {
  kData = 0x01,
  kAck = 0x02,
  kRequest = 0x03,
  kRetirementNotice = 0x04,
  kRelayList = 0x05,
};
enum class PrekeyKind : std::uint8_t { kSigned = 0x01, kOneTime = 0x02 };
enum class AckStatus : std::uint8_t { kSuccess = 0x00, kProcessingError = 0x01, kNotFound = 0x02 };

inline constexpr std::uint8_t kVersion = 0x01;
// Validity of a Prekey Record of either kind: not_after <= now + 2592000 (30 days).
inline constexpr std::uint64_t kMaxPrekeyLifetime = 2592000;
// A node gives a prekey of either kind a not_after at most 29 days ahead.
inline constexpr std::uint64_t kMaxOwnPrekeyLifetime = 29ull * 86400;

// A set of suites a receiver supports (bit i = suite value i).
struct SuiteSet {
  std::uint32_t bits = 0;
  static SuiteSet all() { return SuiteSet{(1u << 1) | (1u << 2)}; }  // implemented suites
  static SuiteSet of(Suite s) { return SuiteSet{1u << u8(s)}; }
  bool contains(std::uint8_t v) const { return v < 32 && (bits >> v & 1u) && suiteParams(v).has_value(); }
  void add(Suite s) { bits |= 1u << u8(s); }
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
// not_after <= now + 2592000 (both kinds), the KEM public key is valid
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
// content_length constraint of a content type (step 7) that depends on the
// length only; false for unknown types. For Relay List (0x05) it checks the
// smallest possible size only: use contentOk.
bool contentLengthOk(std::uint8_t content_type, std::size_t len);
// The complete constraint of step 7: contentLengthOk and, for Relay List,
// that the content is a valid RelayList.
bool contentOk(std::uint8_t content_type, ByteView content);

// ---- Relay addresses, relay lists and Contacts ("Relay Addresses and Contacts")

inline constexpr std::uint8_t kRelayTransportTcp = 0x01;
inline constexpr std::uint8_t kRelayTransportUdp = 0x02;
inline constexpr std::size_t kMaxRelays = 16;
inline constexpr std::size_t kMaxRelayListSize = 4145;  // 1 + 16 * (4 + 255)

struct RelayAddress {
  std::uint8_t transport = kRelayTransportTcp;
  std::uint16_t port = 0;
  std::string host;  // host_length bytes, ASCII
  auto operator<=>(const RelayAddress&) const = default;
  bool operator==(const RelayAddress&) const = default;
};
using RelayList = std::vector<RelayAddress>;

// Encodes the structure; throws std::invalid_argument if host is longer
// than 255 bytes (host_length is a uint8).
void encodeRelayAddress(Writer& w, const RelayAddress& a);
Bytes encodeRelayAddress(const RelayAddress& a);
// Parses the structure only (any transport, port and host_length).
RelayAddress decodeRelayAddress(Reader& r);
// nullopt if `a` meets the rules for an element of a valid RelayList:
// transport 0x01 or 0x02, port not 0, host_length at least 1.
std::optional<std::string> relayAddressError(const RelayAddress& a);
// nullopt if the RelayList is valid: count 1..16, every address valid, no
// two equal.
std::optional<std::string> relayListError(const RelayList& l);
std::size_t relayListSize(const RelayList& l);  // 1 + sum(4 + host_length)
// Requires a valid list (std::invalid_argument otherwise).
Bytes encodeRelayList(const RelayList& l);
void encodeRelayList(Writer& w, const RelayList& l);
// Parses a RelayList that is exactly `in` and valid; DecodeError otherwise.
RelayList decodeRelayList(ByteView in);
RelayList decodeRelayList(Reader& r);  // valid; the reader may continue

// Text of an address for configuration and logs: "tcp:HOST:PORT" or
// "udp:HOST:PORT", an IPv6 host in brackets ("tcp:[::1]:7000").
std::string relayAddressText(const RelayAddress& a);
// Parses that text; std::invalid_argument on error. The host must be a DNS
// name, a dotted-decimal IPv4 address or an IPv6 address in its RFC 5952
// form (hostSyntaxError).
RelayAddress parseRelayAddressText(std::string_view text);
// nullopt if `host` is a DNS name (letters, digits, '-', '.', labels of 1 to
// 63 bytes), an IPv4 address in dotted-decimal form, or an IPv6 address in
// the text form of RFC 5952.
std::optional<std::string> hostSyntaxError(std::string_view host);

struct Contact {
  Suite suite{};
  NodeId node_id{};
  RelayList relays;
  bool operator==(const Contact&) const = default;
};
Bytes encodeContact(const Contact& c);
// Strict: an implemented suite, a valid RelayList, no trailing bytes.
Contact decodeContact(ByteView in);
// "pqsm1:" || base64url without padding (RFC 4648, Section 5).
std::string contactText(const Contact& c);
// Strict parser of the text form (canonical base64url, no padding, no
// whitespace); DecodeError on error.
Contact parseContactText(std::string_view text);
std::string base64UrlEncode(ByteView in);
// Canonical base64url without padding; DecodeError otherwise.
Bytes base64UrlDecode(std::string_view in);

// ---- Retrieval messages ("Retrieval Messages (0x07 to 0x0B)")

inline constexpr std::size_t kChallengeLen = 32;
using ChallengeValue = std::array<std::uint8_t, kChallengeLen>;

Bytes encodeRetrieveRequest(Suite s, const NodeId& node_id);
NodeId decodeRetrieveRequestBody(ByteView body);  // body_length 32
Bytes encodeChallenge(Suite s, const ChallengeValue& c);
ChallengeValue decodeChallengeBody(ByteView body);  // body_length 32

struct RetrieveBody {
  Bytes ik;            // Nik
  RelayAddress relay;  // the address at which the node reached the relay
  Bytes signature;     // Nsig
};
Bytes encodeRetrieve(Suite s, const RetrieveBody& b);
// body_length = Nik + 4 + host_length + Nsig.
RetrieveBody decodeRetrieveBody(const SuiteParams& p, ByteView body);
// retrieve_signed_data = "PQSM-v1-retrieve" || 0x00 || uint8(Suite)
//   || NodeID || challenge || relay
Bytes retrieveSignedData(Suite s, const NodeId& node_id, ByteView challenge, const RelayAddress& relay);

struct RetrievalEndBody {
  std::uint32_t batch = 0;
  std::uint32_t count = 0;
};
Bytes encodeRetrievalEnd(Suite s, const RetrievalEndBody& b);
RetrievalEndBody decodeRetrievalEndBody(ByteView body);  // body_length 8
Bytes encodeRetrievalAck(Suite s, std::uint32_t batch);
std::uint32_t decodeRetrievalAckBody(ByteView body);  // body_length 4

// Retirement messages ("Revocation (0x05)", "Rotation (0x06)").

struct RevocationBody {
  Bytes ik;         // Nik: the identity public key that is revoked
  Bytes signature;  // Nsig: Sign(IK_sk, revocation_signed_data)
  bool operator==(const RevocationBody&) const = default;
};
Bytes encodeRevocation(Suite s, const RevocationBody& b);
// Requires body_length == Nik + Nsig.
RevocationBody decodeRevocationBody(const SuiteParams& p, ByteView body);

// revocation_signed_data = "PQSM-v1-revocation" || 0x00 || uint8(Suite) || NodeID
Bytes revocationSignedData(Suite s, const NodeId& node_id);

// Returns nullopt if the Revocation is valid for `s`, otherwise the reason.
// Validity: Verify(ik, revocation_signed_data, signature) succeeds, where
// NodeID is the Node Identifier of ik for `s`.
std::optional<std::string> revocationError(Suite s, const RevocationBody& b);

// Largest `successor` field of a valid Rotation ("Rotation (0x06)", condition 2).
inline constexpr std::size_t kMaxSuccessorLength = 16384;

struct RotationBody {
  Bytes ik;                    // Nik: the identity public key that is retired
  std::uint8_t new_suite = 0;  // suite of the successor: any byte (validity does not depend on it)
  NodeId new_node_id{};        // Node Identifier of the successor
  Bytes signature;             // Nsig: Sign(IK_sk, rotation_signed_data)
  Bytes successor;             // the rest of the body: a Successor structure of new_suite
  bool operator==(const RotationBody&) const = default;
};
Bytes encodeRotation(Suite s, const RotationBody& b);
// Requires body_length >= Nik + 33 + Nsig; `successor` is the rest of the body.
// Does not look at new_suite.
RotationBody decodeRotationBody(const SuiteParams& p, ByteView body);

// struct { opaque new_ik[Nik']; opaque new_signature[Nsig']; } Successor;
struct SuccessorBody {
  Bytes new_ik;
  Bytes new_signature;
  bool operator==(const SuccessorBody&) const = default;
};
Bytes encodeSuccessor(const SuccessorBody& b);
// Parses `successor` as a Successor structure of `new_suite`: nullopt if
// new_suite is not an implemented suite or the length is not Nik' + Nsig'.
std::optional<SuccessorBody> decodeSuccessor(std::uint8_t new_suite, ByteView successor);

// rotation_signed_data = "PQSM-v1-rotation" || 0x00 || uint8(Suite) || NodeID
//   || uint8(new_suite) || new_node_id || SHA256(successor)
Bytes rotationSignedData(Suite s, const NodeId& node_id, std::uint8_t new_suite, const NodeId& new_node_id,
                         ByteView successor);
// successor_signed_data = "PQSM-v1-successor" || 0x00 || uint8(new_suite)
//   || new_node_id || uint8(Suite) || NodeID
Bytes successorSignedData(std::uint8_t new_suite, const NodeId& new_node_id, Suite s, const NodeId& node_id);

// Returns nullopt if the Rotation is valid for `s`, otherwise the reason.
// Validity is conditions 1-3 of "Rotation (0x06)": new_suite differs from
// suite or new_node_id differs from NodeID; successor is at most 16384 bytes;
// Verify(ik, rotation_signed_data, signature) succeeds for suite. None of them
// depends on new_suite or on the suites that the receiver supports.
std::optional<std::string> rotationError(Suite s, const RotationBody& b);

// "The successor of a valid Rotation is verified by a receiver": the receiver
// supports new_suite, successor is Nik' + Nsig' bytes, new_node_id is the
// Node Identifier of new_ik for new_suite, and Verify(new_ik,
// successor_signed_data, new_signature) succeeds for new_suite. Returns
// nullopt when verified, otherwise the reason. Does not affect validity.
std::optional<std::string> successorError(Suite s, const RotationBody& b, SuiteSet supported);
inline bool successorVerified(Suite s, const RotationBody& b, SuiteSet supported) {
  return !successorError(s, b, supported);
}

// A complete Retirement message: a Revocation or a Rotation with its suite.
struct RetirementMessage {
  Suite suite{};
  std::variant<RevocationBody, RotationBody> body;

  const RotationBody* rotation() const { return std::get_if<RotationBody>(&body); }
  const Bytes& ik() const;
  // N: the Node Identifier of ik for suite.
  NodeId nodeId() const;
};
// Parses a complete message of type 0x05 or 0x06, Outer Header included.
// `supported` applies to the suite of the Outer Header only.
RetirementMessage decodeRetirement(ByteView msg, SuiteSet supported);
Bytes encodeRetirement(const RetirementMessage& m);
// revocationError or rotationError, by type.
std::optional<std::string> retirementError(const RetirementMessage& m);

// Content of a Retirement Notice (0x04): a complete Revocation or Rotation
// message whose suite is the suite of the Sealed Message that carries it.
RetirementMessage decodeRetirementNotice(ByteView content, Suite sealed_suite, SuiteSet supported);

}  // namespace pqsm
