// Security properties: replay, single use of one-time prekeys (also with a
// malicious relay), forged messages do not consume prekeys, envelope
// swapping, exhaustive single-byte corruption, cross-suite signature stripping.
#include <map>

#include "fixture.hpp"

using namespace pqsm;
using namespace fx;

TEST("replayed Sealed Message is rejected (both prekey kinds)") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    w.publish(*bob, s);
    ValidBundle b = w.bundle(*alice, s, *bob);
    Bytes m1 = alice->send(ContentType::kData, dataContent("1"), b);  // one-time prekey
    Bytes m2 = alice->send(ContentType::kData, dataContent("2"), b);  // signed prekey (one-time already used)
    CHECK(m1[40] == 2 && m2[40] == 1);
    CHECK(accepted(bob->receive(m1)));
    CHECK(stepOf(bob->receive(m1)) == 5);  // one-time prekey deleted: cannot even be decrypted again
    CHECK(accepted(bob->receive(m2)));
    CHECK(stepOf(bob->receive(m2)) == 10);
  }
}

TEST("one-time prekey cannot be used twice, also when a malicious relay hands it out twice") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), carol = w.node("carol"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    w.publish(*bob, s);
    Bytes bundle = w.fetch(s, bob->nodeId(s));
    // The malicious relay serves the very same Bundle (same one-time prekey) to two senders.
    alice->makeFetch(s, bob->nodeId(s));
    carol->makeFetch(s, bob->nodeId(s));
    auto vb_a = std::get<ValidBundle>(alice->processBundle(bundle));
    auto vb_c = std::get<ValidBundle>(carol->processBundle(bundle));
    Bytes ma = alice->send(ContentType::kData, dataContent("from alice"), vb_a);
    Bytes mc = carol->send(ContentType::kData, dataContent("from carol"), vb_c);
    CHECK(ma[40] == 2 && mc[40] == 2);
    CHECK(accepted(bob->receive(ma)));
    auto r = bob->receive(mc);
    CHECK(stepOf(r) == 5);  // second message to the same one-time prekey rejected
    // The same sender never encrypts twice to one one-time prekey: it falls back.
    Bytes again = alice->send(ContentType::kData, dataContent("again"), vb_a);
    CHECK(again[40] == 1);
    CHECK(accepted(bob->receive(again)));
  }
}

TEST("forged message (bad signature) does not delete the one-time prekey") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    const PrekeyRecord otpk = bob->prekeyRecord(s, PrekeyKind::kOneTime, 2);
    Identity mallory = Identity::generate(s);
    // Signature by mallory but claiming alice's identity key -> step 9.
    std::string pre = "suite-0" + std::to_string(u8(s)) + "/";
    Identity aliceId = Identity::fromSeeds(s, vectors::testSeed("alice", pre + "identity/ed25519", 32),
                                           vectors::testSeed("alice", pre + "identity/mldsa65", 32));
    Bytes forged = craft(s, bob->nodeId(s), otpk, innerSize(params(s), 32), [&](const Bytes& h, const Bytes& e) {
      InnerMessage m;
      m.content_type = 1;
      m.sender = alice->nodeId(s);
      m.sender_ik = aliceId.publicKey();
      m.sequence = 1;
      m.content = Bytes(32, 1);
      m.signature = mallory.sign(messageSignedData(h, e, 1, m.sender, m.sender_ik, 1, m.content));
      return encodeInner(params(s), m);
    });
    CHECK(stepOf(bob->receive(forged)) == 9);
    CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, 2));
    CHECK(!bob->lastSequence(s, alice->nodeId(s)));
    // The genuine sender can still use it.
    w.publish(*bob, s);
    ValidBundle vb = w.bundle(*alice, s, *bob);
    CHECK(vb.one_time_prekey && vb.one_time_prekey->prekey_id == 2);
    CHECK(accepted(bob->receive(alice->send(ContentType::kData, dataContent("ok"), vb))));
    CHECK(!bob->holdsPrekey(s, PrekeyKind::kOneTime, 2));
  }
}

TEST("valid Inner Message swapped into another envelope is rejected") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob"), carol = w.node("carol");
    w.publish(*bob, s);
    w.publish(*carol, s);
    // Alice -> Carol; Carol (malicious) re-encrypts the decrypted, signed Inner
    // Message to Bob's prekey in a new envelope (new enc).
    ValidBundle vc = w.bundle(*alice, s, *carol);
    Bytes toCarol = alice->send(ContentType::kData, dataContent("for carol only"), vc);
    const SuiteParams& p = params(s);
    KemKeyPair carolKey = KemKeyPair::fromPrivate(
        carol->prekeyPrivate(s, PrekeyKind::kSigned, carol->currentSignedPrekeyId(s)).view());
    ByteView v(toCarol);
    auto inner = openBase(carolKey, v.subspan(45, p.Nenc),
                          sealedInfo(s, carol->nodeId(s), 1, carol->currentSignedPrekeyId(s)), v.first(45),
                          v.subspan(45 + p.Nenc));
    CHECK(inner.has_value());
    Bytes in(inner->data(), inner->data() + inner->size());
    const PrekeyRecord bspk = bob->prekeyRecord(s, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s));
    Bytes swapped = craft(s, bob->nodeId(s), bspk, in.size(), [&](const Bytes&, const Bytes&) { return in; });
    CHECK(stepOf(bob->receive(swapped)) == 9);
    // Same envelope bytes but different enc/ciphertext from another message to Bob.
    ValidBundle vb = w.bundle(*alice, s, *bob);
    Bytes m1 = alice->send(ContentType::kData, dataContent("aaaa"), vb);
    Bytes m2 = alice->send(ContentType::kData, dataContent("bbbb"), vb);
    Bytes mix(m1.begin(), m1.begin() + 45 + p.Nenc);
    mix.insert(mix.end(), m2.begin() + 45 + p.Nenc, m2.end());
    CHECK(stepOf(bob->receive(mix)) == 6);
    CHECK(accepted(bob->receive(m1)));
  }
}

TEST("flipping any single byte of a valid Sealed Message never yields acceptance (suite 0x01, exhaustive)") {
  Suite s = Suite::kEd25519_XWing;
  World w;
  auto alice = w.node("alice", {s}), bob = w.node("bob", {s});
  bob->addOneTimePrekeys(s, 1);
  w.publish(*bob, s);
  ValidBundle vb = w.bundle(*alice, s, *bob);
  Bytes m = alice->send(ContentType::kData, dataContent("flip me"), vb);
  std::size_t accepted_count = 0;
  std::map<int, std::size_t> steps;
  for (std::size_t i = 0; i < m.size(); ++i) {
    for (std::uint8_t mask : {0x01, 0x80, 0xff}) {
      Bytes b = m;
      b[i] ^= mask;
      auto r = bob->receive(b);
      if (accepted(r)) ++accepted_count;
      else steps[rejected(r)->step]++;
    }
  }
  std::printf("    %zu bytes x 3 masks; rejections by step:", m.size());
  for (auto [k, v] : steps) std::printf(" %d:%zu", k, v);
  std::printf("\n");
  CHECK(accepted_count == 0);
  CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, vb.one_time_prekey->prekey_id));  // state unchanged
  CHECK(accepted(bob->receive(m)));  // the original is still accepted
}

TEST("cross-suite signature stripping (0x02 -> 0x01) is rejected") {
  World w;
  auto alice = w.node("alice"), bob = w.node("bob");
  const Suite s2 = Suite::kMlDsa65Ed25519_XWing, s1 = Suite::kEd25519_XWing;
  w.publish(*bob, s2);
  w.publish(*bob, s1);
  // 1) Message-level: take alice's suite-0x02 message to bob, strip the ML-DSA
  //    parts and re-wrap as suite 0x01 using alice's Ed25519 key and signature.
  ValidBundle b2 = w.bundle(*alice, s2, *bob);
  Bytes m2 = alice->send(ContentType::kData, dataContent("pq-authenticated"), b2);
  const SuiteParams &p2 = kSuite02, &p1 = kSuite01;
  KemKeyPair bk2 = KemKeyPair::fromPrivate(bob->prekeyPrivate(s2, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s2)).view());
  ByteView v(m2);
  auto pt = openBase(bk2, v.subspan(45, p2.Nenc), sealedInfo(s2, bob->nodeId(s2), 1, bob->currentSignedPrekeyId(s2)),
                     v.first(45), v.subspan(45 + p2.Nenc));
  CHECK(pt.has_value());
  InnerMessage im = decodeInner(p2, pt->view());
  InnerMessage stripped;
  stripped.content_type = im.content_type;
  stripped.sender_ik = Bytes(im.sender_ik.end() - 32, im.sender_ik.end());  // Ed25519 part
  stripped.sender = computeNodeId(s1, stripped.sender_ik);
  stripped.sequence = im.sequence;
  stripped.content = im.content;
  stripped.signature = Bytes(im.signature.end() - 64, im.signature.end());  // Ed25519 part
  const PrekeyRecord spk1 = bob->prekeyRecord(s1, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s1));
  Bytes forged = craft(s1, bob->nodeId(s1), spk1, innerSize(p1, stripped.content.size()),
                       [&](const Bytes&, const Bytes&) { return encodeInner(p1, stripped); });
  CHECK(stepOf(bob->receive(forged)) == 9);
  // 2) Prekey-level: a suite-0x02 prekey signature stripped to Ed25519 is not
  //    a valid suite-0x01 prekey signature.
  const PrekeyRecord r2 = bob->prekeyRecord(s2, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s2));
  PrekeyRecord r1 = r2;
  r1.signature = Bytes(r2.signature.end() - 64, r2.signature.end());
  Bytes ik1(bob->identityKey(s2).end() - 32, bob->identityKey(s2).end());
  CHECK(prekeyRecordError(s1, ik1, computeNodeId(s1, ik1), r1, vectors::kNow).has_value());
  // Sanity: both identities of one node use different Ed25519 keys anyway in
  // this PoC; the check above holds even for the same key (domain separation).
  CHECK(verify(s2, bob->identityKey(s2), prekeySignedData(s2, bob->nodeId(s2), 1, r2.prekey_id, r2.not_after, r2.prekey_pk),
               r2.signature));
}

TEST("state changes only at step 12: rejected messages leave peers, prekeys and sequence untouched") {
  Suite s = Suite::kMlDsa65Ed25519_XWing;
  World w;
  auto alice = w.node("alice", {s}), bob = w.node("bob", {s});
  bob->addOneTimePrekeys(s, 1);
  w.publish(*bob, s);
  ValidBundle vb = w.bundle(*alice, s, *bob);
  Bytes m = alice->send(ContentType::kData, dataContent("x"), vb);
  for (std::size_t i : {std::size_t{2}, std::size_t{50}, m.size() - 1}) {
    Bytes b = m;
    b[i] ^= 0x20;
    CHECK(rejected(bob->receive(b)));
  }
  CHECK(!bob->lastSequence(s, alice->nodeId(s)));
  CHECK(bob->oneTimePrekeyCount(s) == 1);
  CHECK(accepted(bob->receive(m)));
  CHECK(bob->oneTimePrekeyCount(s) == 0);
}

TEST_MAIN()
