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

TEST("suite table: implemented suites 0x01/0x02 sizes; 0x03/0x04 unsupported") {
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
    if (i == 2) b[1] = 0x05;              // type
    if (i == 3) b[3] = 0x01;              // flags
    CHECK_THROWS(decodeHeader(b, SuiteSet::all()));
  }
  for (int s : {0x00, 0x03, 0x04, 0x05}) {
    Bytes b = ok;
    b[2] = static_cast<std::uint8_t>(s);
    CHECK_THROWS(decodeHeader(b, SuiteSet{0xffffffffu}));  // 0x03/0x04 are never supported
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
    for (std::uint8_t ct : {0x00, 0x04, 0xff}) {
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

TEST_MAIN()
