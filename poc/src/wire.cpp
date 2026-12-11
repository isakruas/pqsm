// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/wire.hpp"

#include <algorithm>
#include <array>
#include <cstring>
#include <optional>
#include <limits>
#include <stdexcept>

#include "pqsm/crypto.hpp"

namespace pqsm {

namespace {
void expectLen(std::uint64_t got, std::uint64_t want, const char* what) {
  if (got != want) throw DecodeError(std::string("body_length mismatch for ") + what);
}
std::uint32_t checkedU32(std::size_t n) {
  if (n > std::numeric_limits<std::uint32_t>::max()) throw std::length_error("body too large");
  return static_cast<std::uint32_t>(n);
}
}  // namespace

OuterHeader decodeHeader(ByteView msg, SuiteSet supported) {
  if (msg.size() < 8) throw DecodeError("message shorter than 8 bytes");
  Reader r(msg);
  OuterHeader h;
  h.version = r.u8("version");
  std::uint8_t type = r.u8("type");
  std::uint8_t suite = r.u8("suite");
  h.flags = r.u8("flags");
  h.body_length = r.u32("body_length");
  if (h.version != kVersion) throw DecodeError("unsupported version");
  if (type < 0x01 || type > 0x0B) throw DecodeError("unknown message type");
  if (!supported.contains(suite)) throw DecodeError("unsupported suite");
  if (h.flags != 0x00) throw DecodeError("flags not 0x00");
  if (msg.size() - 8 != h.body_length) throw DecodeError("total length != 8 + body_length");
  h.type = static_cast<MsgType>(type);
  h.suite = static_cast<Suite>(suite);
  return h;
}

Bytes encodeHeader(MsgType t, Suite s, std::uint32_t body_length) {
  Writer w;
  w.u8(kVersion).u8(static_cast<std::uint8_t>(t)).u8(u8(s)).u8(0x00).u32(body_length);
  return w.out;
}

// ----------------------------------------------------------- PrekeyRecord

void encodePrekeyRecord(Writer& w, const SuiteParams& p, const PrekeyRecord& r) {
  if (r.prekey_pk.size() != p.Npk || r.signature.size() != p.Nsig)
    throw std::invalid_argument("PrekeyRecord field size");
  w.u8(r.kind).u32(r.prekey_id).u64(r.not_after).raw(r.prekey_pk).raw(r.signature);
}

PrekeyRecord decodePrekeyRecord(Reader& r, const SuiteParams& p) {
  PrekeyRecord rec;
  rec.kind = r.u8("PrekeyRecord.kind");
  rec.prekey_id = r.u32("PrekeyRecord.prekey_id");
  rec.not_after = r.u64("PrekeyRecord.not_after");
  rec.prekey_pk = r.bytes(p.Npk, "PrekeyRecord.prekey_pk");
  rec.signature = r.bytes(p.Nsig, "PrekeyRecord.signature");
  return rec;
}

Bytes prekeySignedData(Suite s, const NodeId& owner, std::uint8_t kind, std::uint32_t prekey_id,
                       std::uint64_t not_after, ByteView prekey_pk) {
  Writer w;
  w.str("PQSM-v1-prekey").u8(0x00).u8(u8(s)).raw(view(owner)).u8(kind).u32(prekey_id).u64(not_after).raw(
      prekey_pk);
  return w.out;
}

std::optional<std::string> prekeyRecordError(Suite s, ByteView ik, const NodeId& owner,
                                             const PrekeyRecord& r, std::uint64_t now) {
  if (r.kind != 0x01 && r.kind != 0x02) return "kind is not 0x01 or 0x02";
  if (!(r.not_after > now)) return "not_after is not greater than now";
  if (r.not_after > now + kMaxPrekeyLifetime) return "not_after is more than 30 days in the future";
  if (!validKemPublicKey(r.prekey_pk)) return "prekey_pk is not a valid KEM public key";
  if (!verify(s, ik, prekeySignedData(s, owner, r.kind, r.prekey_id, r.not_after, r.prekey_pk), r.signature))
    return "prekey signature does not verify";
  return std::nullopt;
}

// ---------------------------------------------------------------- Publish

Bytes encodePublish(Suite s, const PublishBody& b) {
  const SuiteParams& p = params(s);
  if (b.ik.size() != p.Nik) throw std::invalid_argument("ik size");
  if (b.one_time_prekeys.size() > 0xFFFF) throw std::invalid_argument("too many one-time prekeys");
  Writer body;
  body.raw(b.ik);
  encodePrekeyRecord(body, p, b.signed_prekey);
  body.u16(static_cast<std::uint16_t>(b.one_time_prekeys.size()));
  for (const auto& r : b.one_time_prekeys) encodePrekeyRecord(body, p, r);
  Bytes out = encodeHeader(MsgType::kPublish, s, checkedU32(body.out.size()));
  out.insert(out.end(), body.out.begin(), body.out.end());
  return out;
}

PublishBody decodePublishBody(const SuiteParams& p, ByteView body) {
  const std::uint64_t rec = prekeyRecordSize(p);
  if (body.size() < p.Nik + rec + 2) throw DecodeError("Publish body too short");
  Reader r(body);
  PublishBody b;
  b.ik = r.bytes(p.Nik, "Publish.ik");
  b.signed_prekey = decodePrekeyRecord(r, p);
  std::uint16_t count = r.u16("Publish.count");
  // body_length MUST be Nik + 2 + (count + 1) * (13 + Npk + Nsig)
  expectLen(body.size(), p.Nik + 2 + (static_cast<std::uint64_t>(count) + 1) * rec, "Publish");
  if (b.signed_prekey.kind != 0x01) throw DecodeError("Publish.signed_prekey kind is not 0x01");
  b.one_time_prekeys.reserve(count);
  for (std::uint32_t i = 0; i < count; ++i) {
    b.one_time_prekeys.push_back(decodePrekeyRecord(r, p));
    if (b.one_time_prekeys.back().kind != 0x02) throw DecodeError("Publish one-time prekey kind is not 0x02");
  }
  r.expectEnd("Publish");
  return b;
}

// ------------------------------------------------------------------ Fetch

Bytes encodeFetch(Suite s, const NodeId& id) {
  Bytes out = encodeHeader(MsgType::kFetch, s, 32);
  out.insert(out.end(), id.begin(), id.end());
  return out;
}

FetchBody decodeFetchBody(ByteView body) {
  expectLen(body.size(), 32, "Fetch");
  Reader r(body);
  FetchBody f;
  f.node_id = r.id("Fetch.node_id");
  r.expectEnd("Fetch");
  return f;
}

// ----------------------------------------------------------------- Bundle

Bytes encodeBundle(Suite s, const BundleBody& b) {
  const SuiteParams& p = params(s);
  if (b.ik.size() != p.Nik) throw std::invalid_argument("ik size");
  Writer body;
  body.raw(b.ik);
  encodePrekeyRecord(body, p, b.signed_prekey);
  body.u8(b.one_time_prekey ? 1 : 0);
  if (b.one_time_prekey) encodePrekeyRecord(body, p, *b.one_time_prekey);
  Bytes out = encodeHeader(MsgType::kBundle, s, checkedU32(body.out.size()));
  out.insert(out.end(), body.out.begin(), body.out.end());
  return out;
}

BundleBody decodeBundleBody(const SuiteParams& p, ByteView body) {
  const std::uint64_t rec = prekeyRecordSize(p);
  if (body.size() < p.Nik + rec + 1) throw DecodeError("Bundle body too short");
  Reader r(body);
  BundleBody b;
  b.ik = r.bytes(p.Nik, "Bundle.ik");
  b.signed_prekey = decodePrekeyRecord(r, p);
  std::uint8_t has = r.u8("Bundle.has_one_time_prekey");
  if (has > 1) throw DecodeError("has_one_time_prekey is not 0 or 1");
  expectLen(body.size(), p.Nik + 1 + (1 + static_cast<std::uint64_t>(has)) * rec, "Bundle");
  if (has) b.one_time_prekey = decodePrekeyRecord(r, p);
  r.expectEnd("Bundle");
  return b;
}

// ----------------------------------------------------------------- Sealed

SealedBody decodeSealedBody(const SuiteParams& p, ByteView body) {
  if (body.size() < minSealedBody(p)) throw DecodeError("Sealed Message body_length below minimum");
  Reader r(body);
  SealedBody s;
  s.receiver = r.id("receiver");
  s.prekey_kind = r.u8("prekey_kind");
  s.prekey_id = r.u32("prekey_id");
  s.enc = r.bytes(p.Nenc, "enc");
  s.ciphertext = r.bytes(r.remaining(), "ciphertext");
  r.expectEnd("Sealed Message");
  return s;
}

Bytes envelopeHeader(Suite s, std::uint32_t body_length, const NodeId& receiver, std::uint8_t kind,
                     std::uint32_t prekey_id) {
  Writer w;
  w.raw(encodeHeader(MsgType::kSealed, s, body_length)).raw(view(receiver)).u8(kind).u32(prekey_id);
  return w.out;
}

Bytes encodeSealed(Suite s, const SealedBody& b) {
  const SuiteParams& p = params(s);
  if (b.enc.size() != p.Nenc) throw std::invalid_argument("enc size");
  std::uint32_t body_len = checkedU32(37 + b.enc.size() + b.ciphertext.size());
  Writer w;
  w.raw(envelopeHeader(s, body_len, b.receiver, b.prekey_kind, b.prekey_id)).raw(b.enc).raw(b.ciphertext);
  return w.out;
}

Bytes sealedInfo(Suite s, const NodeId& receiver, std::uint8_t kind, std::uint32_t prekey_id) {
  Writer w;
  w.str("PQSM-v1-sealed").u8(0x00).u8(u8(s)).raw(view(receiver)).u8(kind).u32(prekey_id);
  return w.out;
}

// ------------------------------------------------------------------ Inner

std::size_t innerSize(const SuiteParams& p, std::size_t content_length) {
  return kInnerFixed + p.Nik + content_length + p.Nsig;
}

Bytes encodeInner(const SuiteParams& p, const InnerMessage& m) {
  if (m.sender_ik.size() != p.Nik || m.signature.size() != p.Nsig) throw std::invalid_argument("inner sizes");
  Writer w;
  w.u8(m.content_type).raw(view(m.sender)).raw(m.sender_ik).u64(m.sequence).u32(checkedU32(m.content.size()));
  w.raw(m.content).raw(m.signature);
  return w.out;
}

bool contentLengthOk(std::uint8_t ct, std::size_t len) {
  switch (ct) {
    case 0x01: return len >= 32;
    case 0x02: return len == 41;
    case 0x03: return len == 32;
    case 0x04: return len >= 8;
    case 0x05: return len >= 1 + 4 + 1;  // the smallest valid RelayList
    default: return false;
  }
}

bool contentOk(std::uint8_t ct, ByteView content) {
  if (!contentLengthOk(ct, content.size())) return false;
  if (ct != 0x05) return true;
  try {
    (void)decodeRelayList(content);
    return true;
  } catch (const DecodeError&) {
    return false;
  }
}

InnerMessage decodeInner(const SuiteParams& p, ByteView pt) {
  if (pt.size() < innerSize(p, 0)) throw DecodeError("Inner Message too short");
  Reader r(pt);
  InnerMessage m;
  m.content_type = r.u8("content_type");
  if (m.content_type < 0x01 || m.content_type > 0x05) throw DecodeError("unknown content_type");
  m.sender = r.id("sender");
  m.sender_ik = r.bytes(p.Nik, "sender_ik");
  m.sequence = r.u64("sequence");
  std::uint32_t cl = r.u32("content_length");
  if (static_cast<std::uint64_t>(pt.size()) != static_cast<std::uint64_t>(kInnerFixed) + p.Nik + cl + p.Nsig)
    throw DecodeError("Inner Message length != 45 + Nik + content_length + Nsig");
  if (!contentLengthOk(m.content_type, cl)) throw DecodeError("content_length violates content_type constraint");
  m.content = r.bytes(cl, "content");
  if (!contentOk(m.content_type, m.content)) throw DecodeError("content is not a valid RelayList");
  m.signature = r.bytes(p.Nsig, "signature");
  r.expectEnd("Inner Message");
  return m;
}

Bytes messageSignedData(ByteView envelope_header, ByteView enc, std::uint8_t content_type,
                        const NodeId& sender, ByteView sender_ik, std::uint64_t sequence, ByteView content) {
  Writer w;
  w.str("PQSM-v1-message").u8(0x00).raw(envelope_header).raw(enc).u8(content_type).raw(view(sender));
  w.raw(sender_ik).u64(sequence).u32(checkedU32(content.size())).raw(content);
  return w.out;
}

// --------------------------------------------------------------- Contents

Bytes encodeData(const DataContent& c) {
  Writer w;
  w.raw(view(c.data_id)).raw(c.payload);
  return w.out;
}
Bytes encodeAck(const AckContent& c) {
  Writer w;
  w.u64(c.acked_sequence).raw(view(c.message_hash)).u8(c.status);
  return w.out;
}
Bytes encodeRequest(const RequestContent& c) { return Bytes(c.data_id.begin(), c.data_id.end()); }

DataContent decodeData(ByteView c) {
  if (c.size() < 32) throw DecodeError("Data content shorter than 32");
  Reader r(c);
  DataContent d;
  d.data_id = r.id("data_id");
  d.payload = r.bytes(r.remaining(), "payload");
  return d;
}
AckContent decodeAck(ByteView c) {
  if (c.size() != 41) throw DecodeError("Ack content length != 41");
  Reader r(c);
  AckContent a;
  a.acked_sequence = r.u64("acked_sequence");
  a.message_hash = r.id("message_hash");
  a.status = r.u8("status");
  r.expectEnd("Ack");
  return a;
}
RequestContent decodeRequest(ByteView c) {
  if (c.size() != 32) throw DecodeError("Request content length != 32");
  Reader r(c);
  RequestContent q;
  q.data_id = r.id("data_id");
  return q;
}

// ------------------------------------------------------------- Revocation

Bytes encodeRevocation(Suite s, const RevocationBody& b) {
  const SuiteParams& p = params(s);
  if (b.ik.size() != p.Nik || b.signature.size() != p.Nsig) throw std::invalid_argument("Revocation field size");
  Writer w;
  w.raw(encodeHeader(MsgType::kRevocation, s, checkedU32(p.Nik + p.Nsig))).raw(b.ik).raw(b.signature);
  return w.out;
}

RevocationBody decodeRevocationBody(const SuiteParams& p, ByteView body) {
  // body_length MUST be Nik + Nsig
  expectLen(body.size(), p.Nik + p.Nsig, "Revocation");
  Reader r(body);
  RevocationBody b;
  b.ik = r.bytes(p.Nik, "Revocation.ik");
  b.signature = r.bytes(p.Nsig, "Revocation.signature");
  r.expectEnd("Revocation");
  return b;
}

Bytes revocationSignedData(Suite s, const NodeId& node_id) {
  Writer w;
  w.str("PQSM-v1-revocation").u8(0x00).u8(u8(s)).raw(view(node_id));
  return w.out;
}

std::optional<std::string> revocationError(Suite s, const RevocationBody& b) {
  if (!verify(s, b.ik, revocationSignedData(s, computeNodeId(s, b.ik)), b.signature))
    return "revocation signature does not verify";
  return std::nullopt;
}

// --------------------------------------------------------------- Rotation

Bytes encodeRotation(Suite s, const RotationBody& b) {
  const SuiteParams& p = params(s);
  if (b.ik.size() != p.Nik || b.signature.size() != p.Nsig) throw std::invalid_argument("Rotation field size");
  Writer w;
  w.raw(encodeHeader(MsgType::kRotation, s, checkedU32(p.Nik + 33 + p.Nsig + b.successor.size())));
  w.raw(b.ik).u8(b.new_suite).raw(view(b.new_node_id)).raw(b.signature).raw(b.successor);
  return w.out;
}

RotationBody decodeRotationBody(const SuiteParams& p, ByteView body) {
  // body_length MUST be at least Nik + 33 + Nsig
  if (body.size() < p.Nik + 33 + p.Nsig) throw DecodeError("Rotation body_length below Nik + 33 + Nsig");
  Reader r(body);
  RotationBody b;
  b.ik = r.bytes(p.Nik, "Rotation.ik");
  b.new_suite = r.u8("Rotation.new_suite");  // any value
  b.new_node_id = r.id("Rotation.new_node_id");
  b.signature = r.bytes(p.Nsig, "Rotation.signature");
  b.successor = r.bytes(r.remaining(), "Rotation.successor");
  r.expectEnd("Rotation");
  return b;
}

Bytes encodeSuccessor(const SuccessorBody& b) {
  Writer w;
  w.raw(b.new_ik).raw(b.new_signature);
  return w.out;
}

std::optional<SuccessorBody> decodeSuccessor(std::uint8_t new_suite, ByteView successor) {
  const auto np = suiteParams(new_suite);
  if (!np || successor.size() != np->Nik + np->Nsig) return std::nullopt;
  Reader r(successor);
  SuccessorBody b;
  b.new_ik = r.bytes(np->Nik, "Successor.new_ik");
  b.new_signature = r.bytes(np->Nsig, "Successor.new_signature");
  return b;
}

Bytes rotationSignedData(Suite s, const NodeId& node_id, std::uint8_t new_suite, const NodeId& new_node_id,
                         ByteView successor) {
  Writer w;
  w.str("PQSM-v1-rotation").u8(0x00).u8(u8(s)).raw(view(node_id)).u8(new_suite).raw(view(new_node_id));
  w.raw(sha256(successor));
  return w.out;
}

Bytes successorSignedData(std::uint8_t new_suite, const NodeId& new_node_id, Suite s, const NodeId& node_id) {
  Writer w;
  w.str("PQSM-v1-successor").u8(0x00).u8(new_suite).raw(view(new_node_id)).u8(u8(s)).raw(view(node_id));
  return w.out;
}

std::optional<std::string> rotationError(Suite s, const RotationBody& b) {
  const NodeId node_id = computeNodeId(s, b.ik);
  // 1. new_suite differs from suite, or new_node_id differs from NodeID.
  if (b.new_suite == u8(s) && b.new_node_id == node_id) return "the successor is the retired identity itself";
  // 2. The length of successor is at most 16384 bytes.
  if (b.successor.size() > kMaxSuccessorLength) return "successor is longer than 16384 bytes";
  // 3. Verify(ik, rotation_signed_data, signature) succeeds for suite.
  if (!verify(s, b.ik, rotationSignedData(s, node_id, b.new_suite, b.new_node_id, b.successor), b.signature))
    return "rotation signature does not verify";
  return std::nullopt;
}

std::optional<std::string> successorError(Suite s, const RotationBody& b, SuiteSet supported) {
  if (!supported.contains(b.new_suite)) return "new_suite is not supported by the receiver";
  const auto succ = decodeSuccessor(b.new_suite, b.successor);
  if (!succ) return "successor is not Nik' + Nsig' bytes";
  const Suite ns = static_cast<Suite>(b.new_suite);
  if (computeNodeId(ns, succ->new_ik) != b.new_node_id) return "new_node_id is not the Node Identifier of new_ik";
  if (!verify(ns, succ->new_ik, successorSignedData(b.new_suite, b.new_node_id, s, computeNodeId(s, b.ik)),
              succ->new_signature))
    return "successor signature does not verify";
  return std::nullopt;
}

// ----------------------------------------------------- Retirement message

const Bytes& RetirementMessage::ik() const {
  if (const RotationBody* r = rotation()) return r->ik;
  return std::get<RevocationBody>(body).ik;
}

NodeId RetirementMessage::nodeId() const { return computeNodeId(suite, ik()); }

RetirementMessage decodeRetirement(ByteView msg, SuiteSet supported) {
  OuterHeader h = decodeHeader(msg, supported);
  RetirementMessage m;
  m.suite = h.suite;
  if (h.type == MsgType::kRevocation)
    m.body = decodeRevocationBody(params(h.suite), msg.subspan(8));
  else if (h.type == MsgType::kRotation)
    m.body = decodeRotationBody(params(h.suite), msg.subspan(8));
  else
    throw DecodeError("not a Revocation or Rotation message");
  return m;
}

Bytes encodeRetirement(const RetirementMessage& m) {
  if (const RotationBody* r = m.rotation()) return encodeRotation(m.suite, *r);
  return encodeRevocation(m.suite, std::get<RevocationBody>(m.body));
}

std::optional<std::string> retirementError(const RetirementMessage& m) {
  if (const RotationBody* r = m.rotation()) return rotationError(m.suite, *r);
  return revocationError(m.suite, std::get<RevocationBody>(m.body));
}

RetirementMessage decodeRetirementNotice(ByteView content, Suite sealed_suite, SuiteSet supported) {
  if (content.size() < 8) throw DecodeError("Retirement Notice content shorter than 8");
  RetirementMessage m = decodeRetirement(content, supported);
  if (m.suite != sealed_suite) throw DecodeError("Retirement Notice suite differs from the Sealed Message");
  return m;
}

// ----------------------------------------------- relay addresses, Contacts

void encodeRelayAddress(Writer& w, const RelayAddress& a) {
  if (a.host.size() > 255) throw std::invalid_argument("host longer than 255 bytes");
  w.u8(a.transport).u16(a.port).u8(static_cast<std::uint8_t>(a.host.size())).str(a.host);
}
Bytes encodeRelayAddress(const RelayAddress& a) {
  Writer w;
  encodeRelayAddress(w, a);
  return w.out;
}

RelayAddress decodeRelayAddress(Reader& r) {
  RelayAddress a;
  a.transport = r.u8("RelayAddress.transport");
  a.port = r.u16("RelayAddress.port");
  const std::uint8_t n = r.u8("RelayAddress.host_length");
  ByteView h = r.take(n, "RelayAddress.host");
  a.host.assign(h.begin(), h.end());
  return a;
}

std::optional<std::string> relayAddressError(const RelayAddress& a) {
  if (a.transport != kRelayTransportTcp && a.transport != kRelayTransportUdp) return "transport is not 0x01 or 0x02";
  if (a.port == 0) return "port is 0";
  if (a.host.empty()) return "host_length is 0";
  if (a.host.size() > 255) return "host longer than 255 bytes";
  return std::nullopt;
}

std::optional<std::string> relayListError(const RelayList& l) {
  if (l.empty() || l.size() > kMaxRelays) return "count is not between 1 and 16";
  for (std::size_t i = 0; i < l.size(); ++i) {
    if (auto e = relayAddressError(l[i])) return "relay " + std::to_string(i + 1) + ": " + *e;
    for (std::size_t j = 0; j < i; ++j)
      if (l[j] == l[i]) return "two relay addresses are equal";
  }
  return std::nullopt;
}

std::size_t relayListSize(const RelayList& l) {
  std::size_t n = 1;
  for (const RelayAddress& a : l) n += 4 + a.host.size();
  return n;
}

void encodeRelayList(Writer& w, const RelayList& l) {
  if (auto e = relayListError(l)) throw std::invalid_argument("invalid RelayList: " + *e);
  w.u8(static_cast<std::uint8_t>(l.size()));
  for (const RelayAddress& a : l) encodeRelayAddress(w, a);
}
Bytes encodeRelayList(const RelayList& l) {
  Writer w;
  encodeRelayList(w, l);
  return w.out;
}

RelayList decodeRelayList(Reader& r) {
  const std::uint8_t count = r.u8("RelayList.count");
  RelayList l;
  for (std::uint8_t i = 0; i < count; ++i) l.push_back(decodeRelayAddress(r));
  if (auto e = relayListError(l)) throw DecodeError("invalid RelayList: " + *e);
  return l;
}
RelayList decodeRelayList(ByteView in) {
  Reader r(in);
  RelayList l = decodeRelayList(r);
  r.expectEnd("RelayList");
  return l;
}

namespace {
bool isDigit(char c) { return c >= '0' && c <= '9'; }
bool isAlnum(char c) { return isDigit(c) || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }
bool ipv4Text(std::string_view h) {
  int parts = 0;
  std::size_t i = 0;
  while (true) {
    std::size_t start = i;
    while (i < h.size() && isDigit(h[i])) ++i;
    const std::size_t len = i - start;
    if (len == 0 || len > 3 || (len > 1 && h[start] == '0')) return false;
    if (std::stoi(std::string(h.substr(start, len))) > 255) return false;
    ++parts;
    if (i == h.size()) break;
    if (h[i] != '.' || parts == 4) return false;
    ++i;
  }
  return parts == 4;
}

// The eight 16-bit words of an IPv6 address in any text form of RFC 4291
// section 2.2 (hexadecimal groups, at most one "::", an IPv4 dotted quad
// in the last 32 bits); nullopt if it is not one.
std::optional<std::array<std::uint16_t, 8>> parseIpv6(std::string_view h) {
  std::array<std::uint16_t, 8> w{};
  std::size_t n = 0;             // words parsed
  std::optional<std::size_t> gap;  // position of "::"
  std::size_t i = 0;
  if (h.substr(0, 2) == "::") {
    gap = 0;
    i = 2;
    if (i == h.size()) return w;
  } else if (!h.empty() && h[0] == ':') {
    return std::nullopt;
  }
  for (;;) {
    // An IPv4 dotted quad ends the address.
    const std::size_t next_colon = h.find(':', i);
    const std::string_view part = h.substr(i, next_colon == std::string_view::npos ? std::string_view::npos : next_colon - i);
    if (next_colon == std::string_view::npos && part.find('.') != std::string_view::npos) {
      if (n > 6 || !ipv4Text(part)) return std::nullopt;
      std::uint32_t v = 0;
      std::size_t j = 0;
      for (int k = 0; k < 4; ++k) {
        std::uint32_t b = 0;
        while (j < part.size() && part[j] != '.') b = b * 10 + static_cast<std::uint32_t>(part[j++] - '0');
        ++j;
        v = (v << 8) | b;
      }
      w[n++] = static_cast<std::uint16_t>(v >> 16);
      w[n++] = static_cast<std::uint16_t>(v & 0xFFFF);
      break;
    }
    if (part.empty() || part.size() > 4 || n == 8) return std::nullopt;
    std::uint16_t v = 0;
    for (char c : part) {
      int d;
      if (c >= '0' && c <= '9') d = c - '0';
      else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
      else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
      else return std::nullopt;
      v = static_cast<std::uint16_t>((v << 4) | d);
    }
    w[n++] = v;
    if (next_colon == std::string_view::npos) break;
    i = next_colon + 1;
    if (i < h.size() && h[i] == ':') {
      if (gap) return std::nullopt;
      gap = n;
      ++i;
      if (i == h.size()) break;
    } else if (i == h.size()) {
      return std::nullopt;  // a trailing single ':'
    }
  }
  if (gap) {
    if (n >= 8) return std::nullopt;  // "::" stands for at least one word
    std::array<std::uint16_t, 8> out{};
    for (std::size_t k = 0; k < *gap; ++k) out[k] = w[k];
    for (std::size_t k = *gap; k < n; ++k) out[8 - (n - k)] = w[k];
    return out;
  }
  if (n != 8) return std::nullopt;
  return w;
}

// RFC 5952: lowercase hexadecimal without leading zeros, the longest run
// of two or more zero words (the first one on a tie) as "::", and the
// dotted quad for IPv4-mapped (::ffff:a.b.c.d) and IPv4-compatible
// (::a.b.c.d) addresses, as the C library of Linux writes them.
std::string formatIpv6(const std::array<std::uint16_t, 8>& w) {
  std::size_t best = 8, best_len = 0;
  for (std::size_t i = 0; i < 8;) {
    if (w[i] != 0) {
      ++i;
      continue;
    }
    std::size_t j = i;
    while (j < 8 && w[j] == 0) ++j;
    if (j - i > best_len) {
      best = i;
      best_len = j - i;
    }
    i = j;
  }
  if (best_len < 2) best = 8;
  static const char* hexd = "0123456789abcdef";
  std::string out;
  for (std::size_t i = 0; i < 8; ++i) {
    if (i == best) {
      out += "::";
      i += best_len - 1;
      continue;
    }
    if (i == 6 && best == 0 && (best_len == 6 || (best_len == 5 && w[5] == 0xFFFF))) {
      if (out.back() != ':') out += ':';
      out += std::to_string(w[6] >> 8) + "." + std::to_string(w[6] & 0xFF) + "." + std::to_string(w[7] >> 8) + "." +
             std::to_string(w[7] & 0xFF);
      break;
    }
    if (!out.empty() && out.back() != ':') out += ':';
    bool started = false;
    for (int s = 12; s >= 0; s -= 4) {
      const unsigned d = (w[i] >> s) & 0xF;
      if (d || started || s == 0) {
        out += hexd[d];
        started = true;
      }
    }
  }
  return out;
}
}  // namespace

std::optional<std::string> hostSyntaxError(std::string_view h) {
  if (h.empty() || h.size() > 255) return "host must be 1 to 255 bytes";
  if (h.find(':') != std::string_view::npos) {
    const auto words = parseIpv6(h);
    if (!words) return "not an IPv6 address";
    const std::string canonical = formatIpv6(*words);
    if (h != canonical) return "IPv6 address not in the text form of RFC 5952 (expected " + canonical + ")";
    return std::nullopt;
  }
  // A name whose last label is numeric must be an IPv4 address.
  const std::size_t last_dot = h.rfind('.');
  const std::string_view last = last_dot == std::string_view::npos ? h : h.substr(last_dot + 1);
  if (!last.empty() && std::all_of(last.begin(), last.end(), isDigit)) {
    if (!ipv4Text(h)) return "not a dotted-decimal IPv4 address";
    return std::nullopt;
  }
  if (h.size() > 253) return "DNS name longer than 253 bytes";
  std::size_t start = 0;
  while (start <= h.size()) {
    std::size_t end = h.find('.', start);
    if (end == std::string_view::npos) end = h.size();
    const std::string_view label = h.substr(start, end - start);
    if (label.empty() || label.size() > 63) return "DNS label of 0 or more than 63 bytes";
    if (label.front() == '-' || label.back() == '-') return "DNS label starts or ends with '-'";
    for (char c : label)
      if (!isAlnum(c) && c != '-') return "DNS name with a character other than letters, digits, '-' and '.'";
    start = end + 1;
    if (end == h.size()) break;
  }
  return std::nullopt;
}

std::string relayAddressText(const RelayAddress& a) {
  std::string host;
  for (char c : a.host) host += (c >= 0x21 && c <= 0x7E) ? c : '?';  // logs show no control bytes
  if (host.find(':') != std::string::npos) host = "[" + host + "]";
  const char* t = a.transport == kRelayTransportTcp ? "tcp" : a.transport == kRelayTransportUdp ? "udp" : "transport?";
  return std::string(t) + ":" + host + ":" + std::to_string(a.port);
}

RelayAddress parseRelayAddressText(std::string_view text) {
  RelayAddress a;
  if (text.rfind("tcp:", 0) == 0) a.transport = kRelayTransportTcp;
  else if (text.rfind("udp:", 0) == 0) a.transport = kRelayTransportUdp;
  else throw std::invalid_argument("a relay address starts with tcp: or udp:");
  std::string_view rest = text.substr(4);
  std::string_view host, port;
  if (!rest.empty() && rest.front() == '[') {
    const std::size_t close = rest.find(']');
    if (close == std::string_view::npos || close + 1 >= rest.size() || rest[close + 1] != ':')
      throw std::invalid_argument("expected [IPv6]:PORT");
    host = rest.substr(1, close - 1);
    port = rest.substr(close + 2);
    if (host.find(':') == std::string_view::npos) throw std::invalid_argument("brackets only around an IPv6 address");
  } else {
    const std::size_t colon = rest.rfind(':');
    if (colon == std::string_view::npos) throw std::invalid_argument("expected HOST:PORT");
    host = rest.substr(0, colon);
    port = rest.substr(colon + 1);
    if (host.find(':') != std::string_view::npos) throw std::invalid_argument("an IPv6 address goes in brackets");
  }
  if (auto e = hostSyntaxError(host)) throw std::invalid_argument("host '" + std::string(host) + "': " + *e);
  if (port.empty() || port.size() > 5 || !std::all_of(port.begin(), port.end(), isDigit))
    throw std::invalid_argument("port must be a number");
  const unsigned long pv = std::stoul(std::string(port));
  if (pv == 0 || pv > 65535 || (port.size() > 1 && port[0] == '0')) throw std::invalid_argument("port must be 1..65535");
  a.port = static_cast<std::uint16_t>(pv);
  a.host = std::string(host);
  return a;
}

namespace {
constexpr char kB64Url[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
int b64Value(char c) {
  if (c >= 'A' && c <= 'Z') return c - 'A';
  if (c >= 'a' && c <= 'z') return c - 'a' + 26;
  if (c >= '0' && c <= '9') return c - '0' + 52;
  if (c == '-') return 62;
  if (c == '_') return 63;
  return -1;
}
}  // namespace

std::string base64UrlEncode(ByteView in) {
  std::string out;
  out.reserve((in.size() * 4 + 2) / 3);
  std::size_t i = 0;
  for (; i + 3 <= in.size(); i += 3) {
    const std::uint32_t v = (std::uint32_t(in[i]) << 16) | (std::uint32_t(in[i + 1]) << 8) | in[i + 2];
    for (int k = 18; k >= 0; k -= 6) out += kB64Url[(v >> k) & 63];
  }
  const std::size_t rest = in.size() - i;
  if (rest == 1) {
    const std::uint32_t v = std::uint32_t(in[i]) << 16;
    out += kB64Url[(v >> 18) & 63];
    out += kB64Url[(v >> 12) & 63];
  } else if (rest == 2) {
    const std::uint32_t v = (std::uint32_t(in[i]) << 16) | (std::uint32_t(in[i + 1]) << 8);
    out += kB64Url[(v >> 18) & 63];
    out += kB64Url[(v >> 12) & 63];
    out += kB64Url[(v >> 6) & 63];
  }
  return out;
}

Bytes base64UrlDecode(std::string_view in) {
  if (in.size() % 4 == 1) throw DecodeError("base64url length is not valid");
  Bytes out;
  out.reserve(in.size() * 3 / 4);
  std::uint32_t acc = 0;
  int bits = 0;
  for (char c : in) {
    const int v = b64Value(c);
    if (v < 0) throw DecodeError("character outside the base64url alphabet (padding is not used)");
    acc = (acc << 6) | static_cast<std::uint32_t>(v);
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      out.push_back(static_cast<std::uint8_t>(acc >> bits));
      acc &= (1u << bits) - 1;
    }
  }
  if (acc != 0) throw DecodeError("base64url with non-zero trailing bits (not canonical)");
  return out;
}

Bytes encodeContact(const Contact& c) {
  Writer w;
  w.u8(u8(c.suite)).raw(view(c.node_id));
  encodeRelayList(w, c.relays);
  return w.out;
}

Contact decodeContact(ByteView in) {
  Reader r(in);
  Contact c;
  const std::uint8_t s = r.u8("Contact.suite");
  if (!suiteParams(s)) throw DecodeError("Contact of an unknown suite");
  c.suite = static_cast<Suite>(s);
  c.node_id = r.id("Contact.node_id");
  if (c.node_id == kZeroId) throw DecodeError("Contact with ZERO_ID");
  c.relays = decodeRelayList(r);
  r.expectEnd("Contact");
  return c;
}

std::string contactText(const Contact& c) { return "pqsm1:" + base64UrlEncode(encodeContact(c)); }

Contact parseContactText(std::string_view text) {
  if (text.rfind("pqsm1:", 0) != 0) throw DecodeError("a Contact starts with pqsm1:");
  return decodeContact(base64UrlDecode(text.substr(6)));
}

// ------------------------------------------------------ retrieval messages

Bytes encodeRetrieveRequest(Suite s, const NodeId& node_id) {
  Bytes out = encodeHeader(MsgType::kRetrieveRequest, s, 32);
  out.insert(out.end(), node_id.begin(), node_id.end());
  return out;
}
NodeId decodeRetrieveRequestBody(ByteView body) {
  expectLen(body.size(), 32, "Retrieve Request");
  Reader r(body);
  return r.id("node_id");
}
Bytes encodeChallenge(Suite s, const ChallengeValue& c) {
  Bytes out = encodeHeader(MsgType::kChallenge, s, kChallengeLen);
  out.insert(out.end(), c.begin(), c.end());
  return out;
}
ChallengeValue decodeChallengeBody(ByteView body) {
  expectLen(body.size(), kChallengeLen, "Challenge");
  ChallengeValue c{};
  std::copy(body.begin(), body.end(), c.begin());
  return c;
}

Bytes encodeRetrieve(Suite s, const RetrieveBody& b) {
  const SuiteParams& p = params(s);
  if (b.ik.size() != p.Nik || b.signature.size() != p.Nsig) throw std::invalid_argument("Retrieve field size");
  Writer body;
  body.raw(b.ik);
  encodeRelayAddress(body, b.relay);
  body.raw(b.signature);
  Bytes out = encodeHeader(MsgType::kRetrieve, s, checkedU32(body.out.size()));
  out.insert(out.end(), body.out.begin(), body.out.end());
  return out;
}

RetrieveBody decodeRetrieveBody(const SuiteParams& p, ByteView body) {
  Reader r(body);
  RetrieveBody b;
  b.ik = r.bytes(p.Nik, "Retrieve.ik");
  b.relay = decodeRelayAddress(r);
  expectLen(body.size(), static_cast<std::uint64_t>(p.Nik) + 4 + b.relay.host.size() + p.Nsig, "Retrieve");
  b.signature = r.bytes(p.Nsig, "Retrieve.signature");
  r.expectEnd("Retrieve");
  return b;
}

Bytes retrieveSignedData(Suite s, const NodeId& node_id, ByteView challenge, const RelayAddress& relay) {
  Writer w;
  w.str("PQSM-v1-retrieve").u8(0x00).u8(u8(s)).raw(view(node_id)).raw(challenge);
  encodeRelayAddress(w, relay);
  return w.out;
}

Bytes encodeRetrievalEnd(Suite s, const RetrievalEndBody& b) {
  Bytes out = encodeHeader(MsgType::kRetrievalEnd, s, 8);
  Writer w;
  w.u32(b.batch).u32(b.count);
  out.insert(out.end(), w.out.begin(), w.out.end());
  return out;
}
RetrievalEndBody decodeRetrievalEndBody(ByteView body) {
  expectLen(body.size(), 8, "Retrieval End");
  Reader r(body);
  RetrievalEndBody b;
  b.batch = r.u32("batch");
  b.count = r.u32("count");
  return b;
}
Bytes encodeRetrievalAck(Suite s, std::uint32_t batch) {
  Bytes out = encodeHeader(MsgType::kRetrievalAck, s, 4);
  Writer w;
  w.u32(batch);
  out.insert(out.end(), w.out.begin(), w.out.end());
  return out;
}
std::uint32_t decodeRetrievalAckBody(ByteView body) {
  expectLen(body.size(), 4, "Retrieval Ack");
  Reader r(body);
  return r.u32("batch");
}

}  // namespace pqsm
