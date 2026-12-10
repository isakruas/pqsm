#include "pqsm/wire.hpp"

#include <limits>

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
  if (type < 0x01 || type > 0x04) throw DecodeError("unknown message type");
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
  if (r.kind == 0x01 && r.not_after > now + kMaxSignedPrekeyLifetime)
    return "signed prekey not_after is more than 30 days in the future";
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
    default: return false;
  }
}

InnerMessage decodeInner(const SuiteParams& p, ByteView pt) {
  if (pt.size() < innerSize(p, 0)) throw DecodeError("Inner Message too short");
  Reader r(pt);
  InnerMessage m;
  m.content_type = r.u8("content_type");
  if (m.content_type < 0x01 || m.content_type > 0x03) throw DecodeError("unknown content_type");
  m.sender = r.id("sender");
  m.sender_ik = r.bytes(p.Nik, "sender_ik");
  m.sequence = r.u64("sequence");
  std::uint32_t cl = r.u32("content_length");
  if (static_cast<std::uint64_t>(pt.size()) != static_cast<std::uint64_t>(kInnerFixed) + p.Nik + cl + p.Nsig)
    throw DecodeError("Inner Message length != 45 + Nik + content_length + Nsig");
  if (!contentLengthOk(m.content_type, cl)) throw DecodeError("content_length violates content_type constraint");
  m.content = r.bytes(cl, "content");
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

}  // namespace pqsm
