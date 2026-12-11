// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Security properties: replay, single use of one-time prekeys (also with a
// malicious relay), forged messages do not consume prekeys, envelope
// swapping, exhaustive single-byte corruption, cross-suite signature stripping.
// Retirement: forged Revocations and Rotations (each signature and each
// component of a hybrid signature), Rotation to itself, replay after retirement.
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
  // this implementation; the check above holds even for the same key (domain separation).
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

// ----------------------------------------------------------- Retirement

namespace {

// bob has a peer record for alice; the relay stores prekeys of alice.
struct Observed {
  Suite s;
  World w;
  std::unique_ptr<Node> alice, bob;
  NodeId aliceId{};
  explicit Observed(Suite suite) : s(suite) {
    alice = w.node("alice", {s});
    bob = w.node("bob", kSuites);  // supports every suite a successor can use
    w.publish(*alice, s);
    w.publish(*bob, s);
    w.introduce(*alice, s, *bob);
    aliceId = alice->nodeId(s);
  }
  // Neither bob nor the relay accepts `msg`, and nothing changes.
  void rejectedEverywhere(const Bytes& msg, const std::string& what) {
    CHECK_MSG(std::holds_alternative<RetirementRejected>(bob->processRetirement(msg)), what);
    CHECK_MSG(stepOf(bob->receive(msg)) == 1 || stepOf(bob->receive(msg)) == 2, what);
    auto r = w.relay.handle(msg);
    CHECK_MSG(r.rejected && !r.retired, what);
    CHECK_MSG(!bob->retirementStatus(s, aliceId).retired() && bob->retirementCount(s) == 0, what);
    CHECK_MSG(!w.relay.retirementStatus(s, aliceId).retired() && w.relay.storedPrekeyRecords(s, aliceId) == 1, what);
  }
  // Rejected because a signature does not verify: rule 1 at the node.
  void invalid(const Bytes& msg, const std::string& what) {
    CHECK_MSG(ruleOf(bob->processRetirement(msg)) == 1, what);
    rejectedEverywhere(msg, what);
  }
};

// Offsets inside a signature of suite `s` at which a byte is damaged: one
// per component. A hybrid signature is ML-DSA || Ed25519, and each part
// must verify on its own.
std::vector<std::pair<std::size_t, std::string>> signatureParts(Suite s) {
  const SuiteParams& p = params(s);
  if (!p.hybrid_signature) return {{0, "Ed25519 R"}, {p.Nsig - 1, "Ed25519 S"}};
  return {{0, "ML-DSA first byte"},
          {(p.Nsig - 64) / 2, "ML-DSA middle"},
          {p.Nsig - 65, "ML-DSA last byte"},
          {p.Nsig - 64, "Ed25519 R"},
          {p.Nsig - 1, "Ed25519 S"}};
}

}  // namespace

TEST("Revocation: a signature that does not verify is rejected by node and relay; hybrid components separately") {
  for (Suite s : kSuites) {
    const SuiteParams& p = params(s);
    Observed o(s);
    Identity aliceKey = identityFor("alice", s), mallory = Identity::generate(s);
    const RevocationBody good = revocationBody(aliceKey, s);
    CHECK(!revocationError(s, good));
    for (const auto& [off, name] : signatureParts(s)) {
      RevocationBody b = good;
      b.signature[off] ^= 0x01;
      CHECK_MSG(revocationError(s, b).has_value(), name);
      o.invalid(encodeRevocation(s, b), name);
    }
    // Signed by another key in alice's name.
    RevocationBody forged = good;
    forged.signature = mallory.sign(revocationSignedData(s, o.aliceId));
    o.invalid(encodeRevocation(s, forged), "signed by another key");
    // A signature of alice over other signed data of this specification.
    for (const Bytes& other :
         {rotationSignedData(s, o.aliceId, u8(s), o.bob->nodeId(s), Bytes{}), successorSignedData(u8(s), o.aliceId, s, o.bob->nodeId(s)),
          revocationSignedData(otherSuite(s), o.aliceId), revocationSignedData(s, o.bob->nodeId(s))}) {
      RevocationBody b = good;
      b.signature = aliceKey.sign(other);
      o.invalid(encodeRevocation(s, b), "signature over other signed data");
    }
    if (p.hybrid_signature) {
      // One component genuine, the other taken from a signature over other data.
      const Bytes otherSig = aliceKey.sign(revocationSignedData(s, o.bob->nodeId(s)));
      RevocationBody b = good;
      std::copy(otherSig.begin(), otherSig.end() - 64, b.signature.begin());  // foreign ML-DSA part
      o.invalid(encodeRevocation(s, b), "ML-DSA part over other data, Ed25519 part genuine");
      b = good;
      std::copy(otherSig.end() - 64, otherSig.end(), b.signature.end() - 64);  // foreign Ed25519 part
      o.invalid(encodeRevocation(s, b), "Ed25519 part over other data, ML-DSA part genuine");
    }
    // Control: the genuine Revocation is accepted by both.
    CHECK(retirementAccepted(o.bob->receive(encodeRevocation(s, good))));
    CHECK(o.w.relay.handle(encodeRevocation(s, good)).retired.has_value());
  }
}

TEST("Rotation: the signature must verify, hybrid components separately; a bad successor only fails the successor check") {
  for (Suite s : kSuites) {
    for (Suite ns : kSuites) {
      Observed o(s);
      Identity aliceKey = identityFor("alice", s), successor = Identity::generate(ns), mallory = Identity::generate(s);
      Identity malloryNew = Identity::generate(ns);
      const NodeId newId = computeNodeId(ns, successor.publicKey());
      const RotationBody good = rotationBody(aliceKey, s, successor, ns);
      CHECK(!rotationError(s, good) && successorVerified(s, good, SuiteSet::all()));
      const std::string pair = " (suite " + std::to_string(u8(s)) + " to " + std::to_string(u8(ns)) + ")";
      auto resign = [&](RotationBody b) {
        b.signature = aliceKey.sign(rotationSignedData(s, o.aliceId, b.new_suite, b.new_node_id, b.successor));
        return b;
      };
      // signature, by the retired key, with the algorithm of suite.
      for (const auto& [off, name] : signatureParts(s)) {
        RotationBody b = good;
        b.signature[off] ^= 0x01;
        CHECK_MSG(rotationError(s, b) == std::optional<std::string>("rotation signature does not verify"), name + pair);
        o.invalid(encodeRotation(s, b), "signature: " + name + pair);
      }
      // Without the retired key.
      RotationBody b = good;
      b.signature = mallory.sign(rotationSignedData(s, o.aliceId, u8(ns), newId, b.successor));
      o.invalid(encodeRotation(s, b), "signature by another key" + pair);
      // The signature covers new_suite, new_node_id and SHA256(successor).
      b = good;
      b.new_node_id = computeNodeId(ns, malloryNew.publicKey());
      o.invalid(encodeRotation(s, b), "another new_node_id under the same signature" + pair);
      b = good;
      b.new_suite = u8(otherSuite(ns));
      o.invalid(encodeRotation(s, b), "another new_suite under the same signature" + pair);
      b = good;
      b.successor = encodeSuccessor({malloryNew.publicKey(), malloryNew.sign(successorSignedData(u8(ns), newId, s, o.aliceId))});
      o.invalid(encodeRotation(s, b), "another successor under the same signature" + pair);
      if (params(s).hybrid_signature) {
        const Bytes otherSig = aliceKey.sign(rotationSignedData(s, o.aliceId, u8(ns), o.bob->nodeId(ns), good.successor));
        b = good;
        std::copy(otherSig.begin(), otherSig.end() - 64, b.signature.begin());
        o.invalid(encodeRotation(s, b), "signature: foreign ML-DSA part" + pair);
        b = good;
        std::copy(otherSig.end() - 64, otherSig.end(), b.signature.end() - 64);
        o.invalid(encodeRotation(s, b), "signature: foreign Ed25519 part" + pair);
      }
      // new_signature, by the successor key, with the algorithm of new_suite:
      // signed by alice, the Rotation is valid but its successor is not verified.
      auto unverified = [&](const RotationBody& rb, const std::string& what) {
        CHECK_MSG(!rotationError(s, rb), what + pair);
        CHECK_MSG(!successorVerified(s, rb, SuiteSet::all()), what + pair);
        Observed fresh(s);
        auto r = fresh.bob->processRetirement(encodeRotation(s, rb));
        auto* a = std::get_if<RetirementAccepted>(&r);
        CHECK_MSG(a && !a->successor_verified && a->status == rotatedStatus(rb), what + pair);
      };
      const std::size_t nik = params(ns).Nik;
      for (const auto& [off, name] : signatureParts(ns)) {
        RotationBody c = good;
        c.successor[nik + off] ^= 0x01;
        unverified(resign(c), "new_signature: " + name);
      }
      RotationBody c = good;
      c.successor = encodeSuccessor({successor.publicKey(), malloryNew.sign(successorSignedData(u8(ns), newId, s, o.aliceId))});
      unverified(resign(c), "new_signature by another key");
      c.successor = encodeSuccessor({successor.publicKey(), successor.sign(successorSignedData(u8(ns), newId, s, o.bob->nodeId(s)))});
      unverified(resign(c), "consent for another retired identity");
      c.successor = encodeSuccessor({successor.publicKey(),
                                     successor.sign(rotationSignedData(ns, newId, u8(s), o.aliceId, Bytes{}))});
      unverified(resign(c), "successor signed rotation_signed_data");
      if (params(ns).hybrid_signature) {
        const Bytes otherSig = successor.sign(successorSignedData(u8(ns), newId, s, o.bob->nodeId(s)));
        c = good;
        std::copy(otherSig.begin(), otherSig.end() - 64, c.successor.begin() + nik);
        unverified(resign(c), "new_signature: foreign ML-DSA part");
        c = good;
        std::copy(otherSig.end() - 64, otherSig.end(), c.successor.end() - 64);
        unverified(resign(c), "new_signature: foreign Ed25519 part");
      }
      // Control.
      auto r = o.bob->receive(encodeRotation(s, good));
      CHECK_MSG(retirementAccepted(r) && retirementAccepted(r)->status == rotatedStatus(good) &&
                    retirementAccepted(r)->successor_verified,
                pair);
      CHECK_MSG(o.w.relay.handle(encodeRotation(s, good)).retired.has_value(), pair);
    }
  }
}

TEST("Rotation naming itself is rejected, also when both signatures verify") {
  for (Suite s : kSuites) {
    Observed o(s);
    Identity aliceKey = identityFor("alice", s);
    // The node does not sign its own consent, and does not sign such a Rotation.
    CHECK_THROWS(o.alice->signSuccessorConsent(o.aliceId, s, o.aliceId));
    const Bytes selfConsent = aliceKey.sign(successorSignedData(u8(s), o.aliceId, s, o.aliceId));
    CHECK_THROWS(o.alice->makeRotation(o.aliceId, s, o.alice->identityKey(s), selfConsent));
    // Built by hand, with two signatures that verify.
    const RotationBody self = rotationBody(aliceKey, s, aliceKey, s);
    CHECK(verify(s, self.ik, rotationSignedData(s, o.aliceId, u8(s), o.aliceId, self.successor), self.signature));
    CHECK(rotationError(s, self) == std::optional<std::string>("the successor is the retired identity itself"));
    o.invalid(encodeRotation(s, self), "Rotation to itself");
    CHECK_THROWS(o.alice->retire(encodeRotation(s, self)));
    CHECK(!o.alice->isRetiredKey(o.aliceId));
    // In a Retirement Notice: step 11.
    const PrekeyRecord spk = o.bob->prekeyRecord(s, PrekeyKind::kSigned, o.bob->currentSignedPrekeyId(s));
    CHECK(stepOf(o.bob->receive(noticeFrom(aliceKey, s, o.bob->nodeId(s), spk, encodeRotation(s, self), 50))) == 11);
    CHECK(!o.bob->retirementStatus(s, o.aliceId).retired());
  }
}

TEST("cross-suite stripping of a Retirement message (0x02 -> 0x01) is rejected") {
  const Suite s1 = Suite::kEd25519_XWing, s2 = Suite::kMlDsa65Ed25519_XWing;
  Identity pq = Identity::generate(s2), succ = Identity::generate(s1);
  // The Ed25519 parts of a suite 0x02 key and signature, presented as suite 0x01.
  const RevocationBody r2 = revocationBody(pq, s2);
  RevocationBody r1{Bytes(r2.ik.end() - 32, r2.ik.end()), Bytes(r2.signature.end() - 64, r2.signature.end())};
  CHECK(!revocationError(s2, r2));
  CHECK(revocationError(s1, r1).has_value());
  const RotationBody t2 = rotationBody(pq, s2, succ, s1);
  CHECK(!rotationError(s2, t2));
  RotationBody t1 = t2;
  t1.ik.assign(t2.ik.end() - 32, t2.ik.end());
  t1.signature.assign(t2.signature.end() - 64, t2.signature.end());
  CHECK(rotationError(s1, t1) == std::optional<std::string>("rotation signature does not verify"));
  // The successor side: consent of a suite 0x02 successor stripped to suite 0x01.
  Identity old = Identity::generate(s1);
  const NodeId oldId = computeNodeId(s1, old.publicKey());
  const RotationBody u2 = rotationBody(old, s1, pq, s2);
  CHECK(!rotationError(s1, u2) && successorVerified(s1, u2, SuiteSet::all()));
  auto full = decodeSuccessor(u8(s2), u2.successor);
  CHECK(full.has_value());
  RotationBody u1 = u2;
  u1.new_suite = u8(s1);
  const Bytes stripped_ik(full->new_ik.end() - 32, full->new_ik.end());
  u1.new_node_id = computeNodeId(s1, stripped_ik);
  u1.successor = encodeSuccessor({stripped_ik, Bytes(full->new_signature.end() - 64, full->new_signature.end())});
  u1.signature = old.sign(rotationSignedData(s1, oldId, u1.new_suite, u1.new_node_id, u1.successor));
  CHECK(!rotationError(s1, u1));                        // signed by the old key: valid
  CHECK(!successorVerified(s1, u1, SuiteSet::all()));  // but the stripped consent does not verify
}

TEST("flipping any single byte of a Revocation or Rotation never yields acceptance") {
  for (Suite s : kSuites) {
    Observed o(s);
    Identity aliceKey = identityFor("alice", s), successor = Identity::generate(s);
    for (const Bytes& m : {revocationOf(aliceKey, s), rotationOf(aliceKey, s, successor, s)}) {
      // Exhaustive for the short messages of an Ed25519 suite, sampled for the hybrid ones.
      const std::size_t stride = m.size() < 1000 ? 1 : 31;
      std::size_t accepted_count = 0, tried = 0;
      for (std::size_t i = 0; i < m.size(); i += stride) {
        for (std::uint8_t mask : {0x01, 0x80, 0xff}) {
          Bytes b = m;
          b[i] ^= mask;
          ++tried;
          if (!rejected(o.bob->receive(b))) ++accepted_count;
          if (!o.w.relay.handle(b).rejected) ++accepted_count;
        }
      }
      CHECK(tried >= 300);
      CHECK(accepted_count == 0);
      CHECK(!o.bob->retirementStatus(s, o.aliceId).retired() && o.bob->retirementCount(s) == 0);
      CHECK(!o.w.relay.retirementStatus(s, o.aliceId).retired());
    }
    CHECK(o.w.relay.storedPrekeyRecords(s, o.aliceId) == 1);
    CHECK(retirementAccepted(o.bob->receive(revocationOf(aliceKey, s))));  // the original is accepted
  }
}

TEST("a retired identity cannot be made active again by replaying a Bundle, a Publish or a Retirement message") {
  for (Suite s : kSuites) {
    Observed o(s);
    Identity aliceKey = identityFor("alice", s), x = Identity::generate(s), y = Identity::generate(s);
    const std::vector<Bytes> oldPublish = o.alice->makePublish(s);
    const Bytes oldBundle = o.w.fetch(s, o.aliceId);
    const Bytes rot = rotationOf(aliceKey, s, x, s), rev = revocationOf(aliceKey, s);
    ValidBundle toBob = o.w.bundle(*o.alice, s, *o.bob);
    for (const Bytes& m : {rot, rev}) {
      CHECK(retirementAccepted(o.bob->receive(m)));
      CHECK(o.w.relay.handle(m).retired.has_value());
    }
    // Whoever holds the exposed key replays or signs anything it likes.
    for (const Bytes& m : {rot, rev, rotationOf(aliceKey, s, y, s), revocationOf(aliceKey, s)}) {
      CHECK(stepOf(o.bob->receive(m)) == 2);
      CHECK(o.w.relay.handle(m).rejected);
    }
    for (const Bytes& m : oldPublish) CHECK(o.w.relay.handle(m).rejected);
    CHECK_THROWS(o.bob->makeFetch(s, o.aliceId));  // no Fetch for a revoked Node Identifier
    CHECK(stepOf(o.bob->receive(oldBundle)) == 2);
    CHECK(std::holds_alternative<BundleRejected>(o.bob->processBundle(oldBundle)));
    CHECK(stepOf(o.bob->receive(o.alice->send(ContentType::kData, dataContent("signed with the exposed key"), toBob))) == 10);
    CHECK(o.bob->retirementStatus(s, o.aliceId) == revokedStatus());
    CHECK(o.w.relay.retirementStatus(s, o.aliceId) == revokedStatus());
    auto f = o.w.relay.handle(encodeFetch(s, o.aliceId));
    CHECK(!f.reply && f.retirement == std::vector<Bytes>{rev});
  }
}

TEST_MAIN()
