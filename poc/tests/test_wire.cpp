// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Round-trip and length-check tests for every structure and suite.
#include "pqsm/node.hpp"
#include "harness.hpp"
#include "vectors.hpp"

using namespace pqsm;

namespace {
const std::vector<Suite> kSuites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};

Bytes withBodyLength(Bytes msg, std::uint32_t bl) {
  msg[4] = bl >> 24;
  msg[5] = bl >> 16;
  msg[6] = bl >> 8;
  msg[7] = bl & 0xff;
  return msg;
}
// Appends a byte to the body and fixes body_length: trailing data.
Bytes trailing(Bytes msg) {
  msg.push_back(0);
  return withBodyLength(msg, static_cast<std::uint32_t>(msg.size() - 8));
}
// Drops the last byte and fixes body_length: truncated body.
Bytes truncated(Bytes msg) {
  msg.pop_back();
  return withBodyLength(msg, static_cast<std::uint32_t>(msg.size() - 8));
}
}  // namespace

TEST("suite table: sizes of suites 0x01 and 0x02; an unassigned suite value is unsupported") {
  CHECK(kSuite01.Nik == 32 && kSuite01.Nsig == 64 && kSuite01.Npk == 1216 && kSuite01.Nenc == 1120 && kSuite01.Nt == 16);
  CHECK(kSuite02.Nik == 1984 && kSuite02.Nsig == 3373 && kSuite02.Npk == 1216 && kSuite02.Nenc == 1120 && kSuite02.Nt == 16);
  for (int v : {0x00, 0x03, 0x04, 0x05, 0xff}) CHECK(!suiteParams(static_cast<std::uint8_t>(v)));
  CHECK(prekeyRecordSize(kSuite01) == 13 + 1216 + 64);
}

TEST("big-endian codecs") {
  Writer w;
  w.u8(0x01).u16(0x0203).u32(0x04050607).u64(0x08090a0b0c0d0e0full);
  CHECK(toHex(w.out) == "0102030405060708090a0b0c0d0e0f");
  Reader r(w.out);
  CHECK(r.u8("") == 1 && r.u16("") == 0x0203 && r.u32("") == 0x04050607 && r.u64("") == 0x08090a0b0c0d0e0full);
  CHECK_THROWS(r.u8("x"));
}

TEST("Outer Header: every validity rule") {
  Bytes ok = encodeFetch(Suite::kEd25519_XWing, NodeId{});
  CHECK(decodeHeader(ok, SuiteSet::all()).type == MsgType::kFetch);
  CHECK_THROWS(decodeHeader(ByteView(ok).first(7), SuiteSet::all()));
  for (int i = 0; i < 4; ++i) {
    Bytes b = ok;
    if (i == 0) b[0] = 0x02;              // version
    if (i == 1) b[1] = 0x00;              // type
    if (i == 2) b[1] = 0x0C;              // type (0x01 to 0x0B are assigned)
    if (i == 3) b[3] = 0x01;              // flags
    CHECK_THROWS(decodeHeader(b, SuiteSet::all()));
  }
  for (int s : {0x00, 0x03, 0x04, 0x05}) {
    Bytes b = ok;
    b[2] = static_cast<std::uint8_t>(s);
    CHECK_THROWS(decodeHeader(b, SuiteSet{0xffffffffu}));  // an unassigned suite value is never supported
  }
  Bytes b = ok;
  b.push_back(0);
  CHECK_THROWS(decodeHeader(b, SuiteSet::all()));  // longer than 8 + body_length
  CHECK_THROWS(decodeHeader(ByteView(ok).first(ok.size() - 1), SuiteSet::all()));
  CHECK_THROWS(decodeHeader(ok, SuiteSet::of(Suite::kMlDsa65Ed25519_XWing)));  // suite not supported by receiver
}

TEST("PrekeyRecord / Publish / Fetch / Bundle round trip and length checks, all suites") {
  for (Suite s : kSuites) {
    const SuiteParams& p = params(s);
    auto bob = vectors::vectorBob({s});
    Bytes pub = bob->makePublish(s).front();
    CHECK(pub.size() == 8 + p.Nik + 2 + 3 * prekeyRecordSize(p));
    PublishBody pb = decodePublishBody(p, ByteView(pub).subspan(8));
    CHECK(encodePublish(s, pb) == pub);
    CHECK(pb.one_time_prekeys.size() == 2);
    for (const auto& r : pb.one_time_prekeys) {
      Writer w;
      encodePrekeyRecord(w, p, r);
      CHECK(w.out.size() == 13 + p.Npk + p.Nsig);
      Reader rd(w.out);
      CHECK(decodePrekeyRecord(rd, p) == r);
      CHECK(!prekeyRecordError(s, pb.ik, bob->nodeId(s), r, vectors::kNow));
    }
    // Publish violations.
    CHECK_THROWS(decodePublishBody(p, ByteView(trailing(pub)).subspan(8)));
    CHECK_THROWS(decodePublishBody(p, ByteView(truncated(pub)).subspan(8)));
    Bytes bad = pub;
    bad[8 + p.Nik + prekeyRecordSize(p) + 1] = 3;  // count 3 but 2 records
    CHECK_THROWS(decodePublishBody(p, ByteView(bad).subspan(8)));
    bad = pub;
    bad[8 + p.Nik] = 0x02;  // signed_prekey kind != 0x01
    CHECK_THROWS(decodePublishBody(p, ByteView(bad).subspan(8)));
    bad = pub;
    bad[8 + p.Nik + prekeyRecordSize(p) + 2] = 0x01;  // one-time prekey kind != 0x02
    CHECK_THROWS(decodePublishBody(p, ByteView(bad).subspan(8)));

    // Fetch.
    Bytes f = encodeFetch(s, bob->nodeId(s));
    CHECK(f.size() == 40);
    CHECK(decodeFetchBody(ByteView(f).subspan(8)).node_id == bob->nodeId(s));
    CHECK_THROWS(decodeFetchBody(ByteView(trailing(f)).subspan(8)));
    CHECK_THROWS(decodeFetchBody(ByteView(truncated(f)).subspan(8)));

    // Bundle, with and without one-time prekey.
    for (bool with : {true, false}) {
      BundleBody bb{pb.ik, pb.signed_prekey, with ? std::optional(pb.one_time_prekeys[0]) : std::nullopt};
      Bytes bm = encodeBundle(s, bb);
      CHECK(bm.size() == 8 + p.Nik + 1 + (with ? 2 : 1) * prekeyRecordSize(p));
      BundleBody back = decodeBundleBody(p, ByteView(bm).subspan(8));
      CHECK(back.ik == bb.ik && back.signed_prekey == bb.signed_prekey && back.one_time_prekey == bb.one_time_prekey);
      CHECK_THROWS(decodeBundleBody(p, ByteView(trailing(bm)).subspan(8)));
      CHECK_THROWS(decodeBundleBody(p, ByteView(truncated(bm)).subspan(8)));
      Bytes b2 = bm;
      b2[8 + p.Nik + prekeyRecordSize(p)] = 2;  // has_one_time_prekey = 2
      CHECK_THROWS(decodeBundleBody(p, ByteView(b2).subspan(8)));
      b2[8 + p.Nik + prekeyRecordSize(p)] = with ? 0 : 1;  // flag disagrees with length
      CHECK_THROWS(decodeBundleBody(p, ByteView(b2).subspan(8)));
    }
  }
}

TEST("Sealed Message and Inner Message round trip and length checks, all suites") {
  std::vector<vectors::SuiteVectors> vs;
  vectors::generate(&vs);
  CHECK(vs.size() == 2);
  for (const auto& v : vs) {
    const SuiteParams& p = params(v.suite);
    for (const Bytes* m : {&v.sealed_data, &v.sealed_request, &v.sealed_ack}) {
      OuterHeader h = decodeHeader(*m, SuiteSet::all());
      SealedBody sb = decodeSealedBody(p, ByteView(*m).subspan(8));
      CHECK(sb.enc.size() == p.Nenc);
      CHECK(h.body_length == 37 + p.Nenc + sb.ciphertext.size());
      CHECK(encodeSealed(v.suite, sb) == *m);
      Bytes env = envelopeHeader(v.suite, h.body_length, sb.receiver, sb.prekey_kind, sb.prekey_id);
      CHECK(env == Bytes(m->begin(), m->begin() + 45));
    }
    // Minimum body length.
    Bytes small(8 + minSealedBody(p) - 1, 0);
    CHECK_THROWS(decodeSealedBody(p, ByteView(small).subspan(8)));
    Bytes min(minSealedBody(p), 0);
    CHECK(decodeSealedBody(p, min).ciphertext.size() == p.Nt + kInnerFixed + p.Nik + p.Nsig);

    // Inner Message.
    InnerMessage im;
    im.content_type = 0x01;
    im.sender_ik = Bytes(p.Nik, 7);
    im.sequence = 0x0102030405060708ull;
    im.content = Bytes(40, 9);
    im.signature = Bytes(p.Nsig, 5);
    Bytes enc = encodeInner(p, im);
    CHECK(enc.size() == innerSize(p, 40));
    CHECK(enc.size() == 45 + p.Nik + 40 + p.Nsig);
    InnerMessage back = decodeInner(p, enc);
    CHECK(back.content == im.content && back.sequence == im.sequence && back.signature == im.signature);
    Bytes t = enc;
    t.push_back(0);
    CHECK_THROWS(decodeInner(p, t));  // trailing byte
    CHECK_THROWS(decodeInner(p, ByteView(enc).first(enc.size() - 1)));
    for (std::uint8_t ct : {0x00, 0x05, 0xff}) {  // 0x04 is Retirement Notice
      Bytes b = enc;
      b[0] = ct;
      CHECK_THROWS(decodeInner(p, b));
    }
    // Content constraints.
    auto with = [&](std::uint8_t ct, std::size_t len) {
      InnerMessage x = im;
      x.content_type = ct;
      x.content = Bytes(len, 0);
      return encodeInner(p, x);
    };
    CHECK_THROWS(decodeInner(p, with(0x01, 31)));
    CHECK(decodeInner(p, with(0x01, 32)).content.size() == 32);
    CHECK_THROWS(decodeInner(p, with(0x02, 40)));
    CHECK_THROWS(decodeInner(p, with(0x02, 42)));
    CHECK(decodeInner(p, with(0x02, 41)).content.size() == 41);
    CHECK_THROWS(decodeInner(p, with(0x03, 31)));
    CHECK_THROWS(decodeInner(p, with(0x03, 33)));
    CHECK(decodeInner(p, with(0x03, 32)).content.size() == 32);
  }
}

TEST("content codecs") {
  DataContent d{NodeId{1, 2, 3}, Bytes{4, 5}};
  DataContent d2 = decodeData(encodeData(d));
  CHECK(d2.data_id == d.data_id && d2.payload == d.payload);
  CHECK_THROWS(decodeData(Bytes(31, 0)));
  AckContent a{77, NodeId{9}, 2};
  Bytes ab = encodeAck(a);
  CHECK(ab.size() == 41);
  AckContent a2 = decodeAck(ab);
  CHECK(a2.acked_sequence == 77 && a2.message_hash == a.message_hash && a2.status == 2);
  CHECK_THROWS(decodeAck(Bytes(40, 0)));
  RequestContent q{NodeId{8}};
  CHECK(decodeRequest(encodeRequest(q)).data_id == q.data_id);
  CHECK_THROWS(decodeRequest(Bytes(33, 0)));
}

TEST("NodeID and signed-data layouts") {
  Bytes ik(32, 0xab);
  Writer w;
  w.str("PQSM-v1-node-id").u8(0).u8(1).raw(ik);
  Bytes h = sha256(w.out);
  NodeId id = computeNodeId(Suite::kEd25519_XWing, ik);
  CHECK(Bytes(id.begin(), id.end()) == h);
  CHECK(computeNodeId(Suite::kMlDsa65Ed25519_XWing, ik) != id);
  Bytes info = sealedInfo(Suite::kEd25519_XWing, id, 2, 0x01020304);
  CHECK(info.size() == 14 + 1 + 1 + 32 + 1 + 4);
  CHECK(toHex(ByteView(info).last(5)) == "0201020304");
  Bytes psd = prekeySignedData(Suite::kEd25519_XWing, id, 1, 7, 9, Bytes(3, 1));
  CHECK(psd.size() == 14 + 1 + 1 + 32 + 1 + 4 + 8 + 3);
}

namespace {
Identity testIdentity(const std::string& name, Suite s) {
  return Identity::fromSeeds(s, vectors::testSeed(name, "wire/ed25519", 32), vectors::testSeed(name, "wire/mldsa65", 32));
}
Bytes withType(Bytes msg, std::uint8_t type) {
  msg[1] = type;
  return msg;
}
}  // namespace

TEST("Outer Header: types 0x05 to 0x0B are message types, 0x0C is not") {
  Bytes ok = encodeFetch(Suite::kEd25519_XWing, NodeId{});
  CHECK(decodeHeader(withType(ok, 0x05), SuiteSet::all()).type == MsgType::kRevocation);
  CHECK(decodeHeader(withType(ok, 0x06), SuiteSet::all()).type == MsgType::kRotation);
  CHECK(decodeHeader(withType(ok, 0x07), SuiteSet::all()).type == MsgType::kRetrieveRequest);
  CHECK(decodeHeader(withType(ok, 0x0B), SuiteSet::all()).type == MsgType::kRetrievalAck);
  CHECK_THROWS(decodeHeader(withType(ok, 0x0C), SuiteSet::all()));
  CHECK_THROWS(decodeHeader(withType(ok, 0xFF), SuiteSet::all()));
}

TEST("Revocation: round trip, body_length == Nik + Nsig, signed data, validity (both suites)") {
  for (Suite s : kSuites) {
    const SuiteParams& p = params(s);
    Identity id = testIdentity("revoked", s);
    const NodeId nid = computeNodeId(s, id.publicKey());
    // revocation_signed_data = "PQSM-v1-revocation" || 0x00 || uint8(Suite) || NodeID
    Bytes sd = revocationSignedData(s, nid);
    Writer w;
    w.str("PQSM-v1-revocation").u8(0).u8(u8(s)).raw(view(nid));
    CHECK(sd == w.out && sd.size() == 18 + 1 + 1 + 32);

    RevocationBody b{id.publicKey(), id.sign(sd)};
    Bytes msg = encodeRevocation(s, b);
    CHECK(msg.size() == 8 + p.Nik + p.Nsig);
    OuterHeader h = decodeHeader(msg, SuiteSet::all());
    CHECK(h.type == MsgType::kRevocation && h.suite == s && h.body_length == p.Nik + p.Nsig);
    RevocationBody back = decodeRevocationBody(p, ByteView(msg).subspan(8));
    CHECK(back == b);
    CHECK(encodeRevocation(s, back) == msg);
    CHECK(!revocationError(s, back));
    // Length rule: one byte more, one byte less, empty.
    CHECK_THROWS(decodeRevocationBody(p, ByteView(trailing(msg)).subspan(8)));
    CHECK_THROWS(decodeRevocationBody(p, ByteView(truncated(msg)).subspan(8)));
    CHECK_THROWS(decodeRevocationBody(p, ByteView{}));
    // The body of the other suite has another length.
    const SuiteParams& q = s == Suite::kEd25519_XWing ? kSuite02 : kSuite01;
    CHECK_THROWS(decodeRevocationBody(q, ByteView(msg).subspan(8)));
    // Encoder refuses wrong field sizes.
    RevocationBody wrong = b;
    wrong.signature.pop_back();
    CHECK_THROWS(encodeRevocation(s, wrong));
    wrong = b;
    wrong.ik.push_back(0);
    CHECK_THROWS(encodeRevocation(s, wrong));

    // Complete message.
    RetirementMessage m = decodeRetirement(msg, SuiteSet::all());
    CHECK(m.suite == s && !m.rotation() && m.ik() == id.publicKey() && m.nodeId() == nid);
    CHECK(!retirementError(m));
    CHECK(encodeRetirement(m) == msg);
    CHECK_THROWS(decodeRetirement(trailing(msg), SuiteSet::all()));
    CHECK_THROWS(decodeRetirement(truncated(msg), SuiteSet::all()));
    Bytes longer = msg;
    longer.push_back(0);  // total length != 8 + body_length
    CHECK_THROWS(decodeRetirement(longer, SuiteSet::all()));
    CHECK_THROWS(decodeRetirement(withType(msg, 0x04), SuiteSet::all()));  // not a Retirement message
    CHECK_THROWS(decodeRetirement(withType(msg, 0x06), SuiteSet::all()));  // a Rotation has another length
    CHECK_THROWS(decodeRetirement(msg, SuiteSet::of(q.suite)));           // suite not supported by the receiver

    // Validity: the reason is returned.
    RevocationBody bad = b;
    bad.signature.back() ^= 1;
    CHECK(revocationError(s, bad) == std::optional<std::string>("revocation signature does not verify"));
    bad = b;
    bad.ik.back() ^= 1;  // another key, hence another NodeID
    CHECK(revocationError(s, bad).has_value());
    // A signature over the signed data of another NodeID or of the other suite.
    bad = b;
    bad.signature = id.sign(revocationSignedData(s, NodeId{1}));
    CHECK(revocationError(s, bad).has_value());
    bad.signature = id.sign(revocationSignedData(q.suite, nid));
    CHECK(revocationError(s, bad).has_value());
  }
}

namespace {
// An honest Rotation from `old` (suite s) to `succ` (suite ns).
RotationBody honestRotation(const Identity& old, Suite s, const Identity& succ, Suite ns) {
  const NodeId nid = computeNodeId(s, old.publicKey()), new_nid = computeNodeId(ns, succ.publicKey());
  RotationBody b;
  b.ik = old.publicKey();
  b.new_suite = u8(ns);
  b.new_node_id = new_nid;
  b.successor = encodeSuccessor({succ.publicKey(), succ.sign(successorSignedData(u8(ns), new_nid, s, nid))});
  b.signature = old.sign(rotationSignedData(s, nid, u8(ns), new_nid, b.successor));
  return b;
}
}  // namespace

TEST("Rotation: round trip, body_length == Nik + 33 + Nsig + len(successor), signed data (all suite pairs)") {
  for (Suite s : kSuites) {
    for (Suite ns : kSuites) {
      const SuiteParams &p = params(s), &np = params(ns);
      Identity old = testIdentity("old", s), succ = testIdentity("successor", ns);
      const NodeId nid = computeNodeId(s, old.publicKey()), new_nid = computeNodeId(ns, succ.publicKey());
      // successor_signed_data = "PQSM-v1-successor" || 0x00 || uint8(new_suite) || new_node_id || uint8(suite) || NodeID
      Bytes ssd = successorSignedData(u8(ns), new_nid, s, nid);
      Writer w2;
      w2.str("PQSM-v1-successor").u8(0).u8(u8(ns)).raw(view(new_nid)).u8(u8(s)).raw(view(nid));
      CHECK(ssd == w2.out && ssd.size() == 17 + 1 + 1 + 32 + 1 + 32);
      RotationBody b = honestRotation(old, s, succ, ns);
      CHECK(b.successor.size() == np.Nik + np.Nsig);
      // rotation_signed_data = "PQSM-v1-rotation" || 0x00 || uint8(suite) || NodeID || uint8(new_suite)
      //                        || new_node_id || SHA256(successor)
      Bytes rsd = rotationSignedData(s, nid, u8(ns), new_nid, b.successor);
      Writer w;
      w.str("PQSM-v1-rotation").u8(0).u8(u8(s)).raw(view(nid)).u8(u8(ns)).raw(view(new_nid)).raw(sha256(b.successor));
      CHECK(rsd == w.out && rsd.size() == 16 + 1 + 1 + 32 + 1 + 32 + 32);

      Bytes msg = encodeRotation(s, b);
      CHECK(msg.size() == 8 + p.Nik + 33 + p.Nsig + np.Nik + np.Nsig);
      OuterHeader h = decodeHeader(msg, SuiteSet::all());
      CHECK(h.type == MsgType::kRotation && h.suite == s);
      // Layout: ik || new_suite || new_node_id || signature || successor.
      CHECK(msg[8 + p.Nik] == u8(ns));
      CHECK(Bytes(msg.begin() + 8 + p.Nik + 1, msg.begin() + 8 + p.Nik + 33) == Bytes(new_nid.begin(), new_nid.end()));
      CHECK(Bytes(msg.end() - b.successor.size(), msg.end()) == b.successor);
      RotationBody back = decodeRotationBody(p, ByteView(msg).subspan(8));
      CHECK(back == b);
      CHECK(encodeRotation(s, back) == msg);
      CHECK(!rotationError(s, back));
      CHECK(successorVerified(s, back, SuiteSet::all()));
      auto sb = decodeSuccessor(u8(ns), back.successor);
      CHECK(sb && sb->new_ik == succ.publicKey());

      // Length rule: at least Nik + 33 + Nsig; the rest is the successor.
      CHECK_THROWS(decodeRotationBody(p, ByteView{}));
      CHECK_THROWS(decodeRotationBody(p, ByteView(msg).subspan(8, p.Nik + 33 + p.Nsig - 1)));
      CHECK(decodeRotationBody(p, ByteView(msg).subspan(8, p.Nik + 33 + p.Nsig)).successor.empty());
      CHECK(decodeRotationBody(p, ByteView(trailing(msg)).subspan(8)).successor.size() == b.successor.size() + 1);
      // Any new_suite parses, also one that the receiver does not support.
      for (int v : {0x00, 0x03, 0xff}) {
        Bytes u = msg;
        u[8 + p.Nik] = static_cast<std::uint8_t>(v);
        CHECK(decodeRotationBody(p, ByteView(u).subspan(8)).new_suite == v);
        CHECK(decodeRetirement(u, SuiteSet::of(s)).rotation()->new_suite == v);
      }
      // Only the suite of the message must be supported.
      CHECK(decodeRetirement(msg, SuiteSet::of(s)).rotation() != nullptr);
      if (ns != s) CHECK_THROWS(decodeRetirement(msg, SuiteSet::of(ns)));
      // Encoder refuses wrong field sizes.
      RotationBody wrong = b;
      wrong.ik.push_back(0);
      CHECK_THROWS(encodeRotation(s, wrong));
      wrong = b;
      wrong.signature.pop_back();
      CHECK_THROWS(encodeRotation(s, wrong));

      // Complete message.
      RetirementMessage m = decodeRetirement(msg, SuiteSet::all());
      CHECK(m.suite == s && m.rotation() && *m.rotation() == b);
      CHECK(m.ik() == old.publicKey() && m.nodeId() == nid);
      CHECK(!retirementError(m));
      CHECK(encodeRetirement(m) == msg);
      Bytes cut(msg.begin(), msg.begin() + 8 + p.Nik + 33 + p.Nsig - 1);
      CHECK_THROWS(decodeRetirement(withBodyLength(cut, static_cast<std::uint32_t>(cut.size() - 8)), SuiteSet::all()));
      CHECK_THROWS(decodeRetirement(withBodyLength(msg, static_cast<std::uint32_t>(msg.size() - 7)), SuiteSet::all()));
      CHECK_THROWS(decodeRetirement(withType(msg, 0x05), SuiteSet::all()));  // a Revocation has another length
    }
  }
}

TEST("Rotation validity: conditions 1-3, with the reason; new_suite and the successor's contents do not matter") {
  for (Suite s : kSuites) {
    const Suite o = s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
    Identity old = testIdentity("old", s), succ = testIdentity("successor", s);
    const NodeId nid = computeNodeId(s, old.publicKey());
    auto signedBody = [&](std::uint8_t ns, NodeId nn, Bytes succ_field) {
      RotationBody b{old.publicKey(), ns, nn, {}, std::move(succ_field)};
      b.signature = old.sign(rotationSignedData(s, nid, ns, nn, b.successor));
      return b;
    };
    // Condition 1: new_suite == suite and new_node_id == NodeID.
    CHECK(rotationError(s, signedBody(u8(s), nid, {})) ==
          std::optional<std::string>("the successor is the retired identity itself"));
    CHECK(!rotationError(s, signedBody(u8(o), nid, {})));        // same identifier, other suite
    CHECK(!rotationError(s, signedBody(u8(s), NodeId{1}, {})));  // same suite, other identifier
    // Condition 2: successor at most 16384 bytes.
    CHECK(!rotationError(s, signedBody(0x07, NodeId{1}, Bytes(kMaxSuccessorLength, 0))));
    CHECK(rotationError(s, signedBody(0x07, NodeId{1}, Bytes(kMaxSuccessorLength + 1, 0))) ==
          std::optional<std::string>("successor is longer than 16384 bytes"));
    // Condition 3: the signature, over SHA256(successor) too.
    RotationBody b = honestRotation(old, s, succ, s);
    RotationBody bad = b;
    bad.signature.back() ^= 1;
    CHECK(rotationError(s, bad) == std::optional<std::string>("rotation signature does not verify"));
    for (int i = 0; i < 3; ++i) {
      bad = b;
      if (i == 0) bad.new_suite = u8(o);
      if (i == 1) bad.new_node_id[0] ^= 1;
      if (i == 2) bad.successor.back() ^= 1;
      CHECK(rotationError(s, bad).has_value());
    }
    // A bad successor signature does not make the Rotation invalid: it is not verified.
    bad = b;
    bad.successor.back() ^= 1;
    bad.signature = old.sign(rotationSignedData(s, nid, bad.new_suite, bad.new_node_id, bad.successor));
    CHECK(!rotationError(s, bad));
    CHECK(successorError(s, bad, SuiteSet::all()) == std::optional<std::string>("successor signature does not verify"));
  }
}

TEST("Rotation successor check: each condition, with the reason") {
  for (Suite s : kSuites) {
    for (Suite ns : kSuites) {
      Identity old = testIdentity("old", s), succ = testIdentity("successor", ns);
      const NodeId nid = computeNodeId(s, old.publicKey()), new_nid = computeNodeId(ns, succ.publicKey());
      RotationBody b = honestRotation(old, s, succ, ns);
      CHECK(!successorError(s, b, SuiteSet::all()));
      // The receiver does not support new_suite.
      CHECK(successorError(s, b, SuiteSet::of(s == ns ? (s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing
                                                                                     : Suite::kEd25519_XWing)
                                                     : s)) ==
            std::optional<std::string>("new_suite is not supported by the receiver"));
      RotationBody bad = b;
      bad.new_suite = 0x03;
      CHECK(successorError(s, bad, SuiteSet::all()).has_value());
      // Wrong length.
      bad = b;
      bad.successor.push_back(0);
      CHECK(successorError(s, bad, SuiteSet::all()) == std::optional<std::string>("successor is not Nik' + Nsig' bytes"));
      CHECK(!decodeSuccessor(u8(ns), bad.successor));
      // new_node_id is not NodeID(new_ik).
      bad = b;
      bad.new_node_id[0] ^= 1;
      CHECK(successorError(s, bad, SuiteSet::all()) ==
            std::optional<std::string>("new_node_id is not the Node Identifier of new_ik"));
      // Successor signature over the signed data of another predecessor, or by another key.
      bad = b;
      bad.successor = encodeSuccessor({succ.publicKey(), succ.sign(successorSignedData(u8(ns), new_nid, s, NodeId{1}))});
      CHECK(successorError(s, bad, SuiteSet::all()) == std::optional<std::string>("successor signature does not verify"));
      bad.successor = encodeSuccessor({succ.publicKey(), old.sign(successorSignedData(u8(ns), new_nid, s, nid))});
      if (ns == s) CHECK(successorError(s, bad, SuiteSet::all()).has_value());
    }
  }
}

TEST("Retirement Notice: content_length at least 8, a complete Retirement message of the same suite") {
  CHECK(!contentLengthOk(0x04, 0) && !contentLengthOk(0x04, 7));
  CHECK(contentLengthOk(0x04, 8) && contentLengthOk(0x04, 20000));
  CHECK(!contentLengthOk(0x06, 8));  // content types 0x01 to 0x05
  for (Suite s : kSuites) {
    const SuiteParams& p = params(s);
    const Suite o = s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
    Identity id = testIdentity("notice", s), succ = testIdentity("notice-successor", o);
    const NodeId nid = computeNodeId(s, id.publicKey()), new_nid = computeNodeId(o, succ.publicKey());
    Bytes rev = encodeRevocation(s, {id.publicKey(), id.sign(revocationSignedData(s, nid))});
    (void)new_nid;
    Bytes rot = encodeRotation(s, honestRotation(id, s, succ, o));
    // Inner Message, step 7: the constraint is only the length.
    InnerMessage im;
    im.content_type = 0x04;
    im.sender_ik = Bytes(p.Nik, 7);
    im.signature = Bytes(p.Nsig, 5);
    im.content = Bytes(7, 0);
    CHECK_THROWS(decodeInner(p, encodeInner(p, im)));
    im.content = Bytes(8, 0);
    CHECK(decodeInner(p, encodeInner(p, im)).content.size() == 8);
    im.content = rot;
    CHECK(decodeInner(p, encodeInner(p, im)).content == rot);

    // The content itself.
    CHECK(!decodeRetirementNotice(rev, s, SuiteSet::all()).rotation());
    CHECK(decodeRetirementNotice(rot, s, SuiteSet::all()).rotation() != nullptr);
    CHECK_THROWS(decodeRetirementNotice(ByteView(rev).first(7), s, SuiteSet::all()));
    CHECK_THROWS(decodeRetirementNotice(ByteView(rev).first(8), s, SuiteSet::all()));  // header only
    CHECK_THROWS(decodeRetirementNotice(ByteView(rev).subspan(8), s, SuiteSet::all()));  // without Outer Header
    Bytes more = rev;
    more.push_back(0);
    CHECK_THROWS(decodeRetirementNotice(more, s, SuiteSet::all()));
    CHECK_THROWS(decodeRetirementNotice(trailing(rev), s, SuiteSet::all()));
    CHECK_THROWS(decodeRetirementNotice(encodeFetch(s, nid), s, SuiteSet::all()));  // another message type
    // The suite of the carried message must be the suite of the Sealed Message.
    CHECK_THROWS(decodeRetirementNotice(rev, o, SuiteSet::all()));
    CHECK_THROWS(decodeRetirementNotice(rot, o, SuiteSet::all()));
    // A Rotation whose new_suite the receiver does not support still decodes.
    CHECK(decodeRetirementNotice(rot, s, SuiteSet::of(s)).rotation() != nullptr);
    CHECK_THROWS(decodeRetirementNotice(rot, s, SuiteSet::of(o)));  // its own suite is required
  }
}

TEST_MAIN()
