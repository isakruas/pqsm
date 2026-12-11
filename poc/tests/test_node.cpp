// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Node behaviour: happy paths and one negative test per receive step 1-11
// and per bundle-validation rule, for every implemented suite; prekeys,
// Bundles, sending, several identity keys per suite, Message Exchanges and
// message sizes. The retirement of identity keys is in test_retirement.cpp.
#include <limits>

#include "fixture.hpp"

using namespace pqsm;
using namespace fx;

namespace {

Identity identityOf(const std::string& name, Suite s) {
  std::string pre = "suite-0" + std::to_string(u8(s)) + "/";
  return Identity::fromSeeds(s, vectors::testSeed(name, pre + "identity/ed25519", 32),
                             vectors::testSeed(name, pre + "identity/mldsa65", 32));
}

}  // namespace

TEST("happy path: all content types, both prekey kinds, content delivered equals content sent") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    w.publish(*alice, s);
    w.publish(*bob, s);

    ValidBundle b1 = w.bundle(*alice, s, *bob);
    CHECK(b1.one_time_prekey.has_value());
    Bytes data = dataContent("payload for bob");
    Bytes m1 = alice->send(ContentType::kData, data, b1);
    CHECK(m1[40] == 0x02);  // one-time prekey
    CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, b1.one_time_prekey->prekey_id));
    auto r1 = bob->receive(m1);
    CHECK(accepted(r1));
    if (auto* a = accepted(r1)) {
      CHECK(a->sender == alice->nodeId(s));
      CHECK(a->content_type == ContentType::kData);
      CHECK(a->content == data);
    }
    CHECK(!bob->holdsPrekey(s, PrekeyKind::kOneTime, b1.one_time_prekey->prekey_id));  // deleted at step 12
    CHECK(bob->lastSequence(s, alice->nodeId(s)) == 1u);

    ValidBundle b2 = w.bundle(*alice, s, *bob);
    CHECK(!b2.one_time_prekey.has_value());  // relay ran out
    Bytes req = encodeRequest(RequestContent{NodeId{0xDA}});
    Bytes m2 = alice->send(ContentType::kRequest, req, b2);
    CHECK(m2[40] == 0x01);  // signed prekey
    auto r2 = bob->receive(m2);
    CHECK(accepted(r2) && accepted(r2)->content == req && accepted(r2)->content_type == ContentType::kRequest);

    ValidBundle ba = w.bundle(*bob, s, *alice);
    AckContent ack{1, {}, 0x02};
    Bytes h = sha256(m1);
    std::copy(h.begin(), h.end(), ack.message_hash.begin());
    Bytes m3 = bob->send(ContentType::kAck, encodeAck(ack), ba);
    auto r3 = alice->receive(m3);
    CHECK(accepted(r3) && accepted(r3)->content == encodeAck(ack) && accepted(r3)->content_type == ContentType::kAck);
    // Large Data content (body_length > 65535).
    Bytes big = dataContent(std::string(70000, 'x'));
    auto r4 = bob->receive(alice->send(ContentType::kData, big, b2));
    CHECK(accepted(r4) && accepted(r4)->content == big);
  }
}

TEST("sender rejects invalid content") {
  World w;
  auto alice = w.node("alice"), bob = w.node("bob");
  Suite s = Suite::kEd25519_XWing;
  w.publish(*bob, s);
  ValidBundle b = w.bundle(*alice, s, *bob);
  CHECK_THROWS(alice->send(ContentType::kData, Bytes(31, 0), b));
  CHECK_THROWS(alice->send(ContentType::kRequest, Bytes(33, 0), b));
  Bytes ack(41, 0);
  ack[40] = 3;
  CHECK_THROWS(alice->send(ContentType::kAck, ack, b));
  CHECK(alice->sequence(s) == 0);
}

TEST("receive steps 1-11: one negative test each (both suites)") {
  for (Suite s : kSuites) {
    const SuiteParams& p = params(s);
    World w;
    auto alice = w.node("alice"), bob = w.node("bob"), carol = w.node("carol");
    bob->addOneTimePrekeys(s, 4);
    w.publish(*alice, s);
    w.publish(*bob, s);
    w.publish(*carol, s);
    Identity aliceId = identityOf("alice", s);
    const NodeId bobId = bob->nodeId(s);
    const PrekeyRecord spk = bob->prekeyRecord(s, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s));
    Bytes content = dataContent("x");
    ValidBundle bs = w.bundle(*alice, s, *bob);
    bs.one_time_prekey.reset();  // use the signed prekey for these tests
    Bytes good = alice->send(ContentType::kData, content, bs);

    // Step 1.
    CHECK(stepOf(bob->receive(ByteView(good).first(7))) == 1);
    for (int i = 0; i < 5; ++i) {
      Bytes b = good;
      if (i == 0) b[0] = 2;      // version
      if (i == 1) b[1] = 0x0C;   // type (0x01 to 0x0B are assigned)
      if (i == 2) b[2] = 0x03;   // unassigned suite value
      if (i == 3) b[3] = 0x80;   // flags
      if (i == 4) b.push_back(0);  // length != 8 + body_length
      CHECK_MSG(stepOf(bob->receive(b)) == 1, "step 1 variant " + std::to_string(i));
    }
    {
      auto only1 = w.node("bob", {Suite::kEd25519_XWing});
      if (s == Suite::kMlDsa65Ed25519_XWing) CHECK(stepOf(only1->receive(good)) == 1);  // suite not supported by node
    }
    // Step 2.
    CHECK(stepOf(bob->receive(alice->makePublish(s).front())) == 2);
    CHECK(stepOf(bob->receive(encodeFetch(s, bobId))) == 2);
    CHECK(stepOf(bob->receive(w.fetch(s, alice->nodeId(s)))) == 2);
    // Step 3: body shorter than the minimum, consistent body_length.
    {
      Bytes b(good.begin(), good.begin() + 8 + minSealedBody(p) - 1);
      std::uint32_t bl = static_cast<std::uint32_t>(b.size() - 8);
      b[4] = bl >> 24, b[5] = bl >> 16, b[6] = bl >> 8, b[7] = bl;
      CHECK(stepOf(bob->receive(b)) == 3);
    }
    // Step 4: addressed to carol.
    {
      ValidBundle bc = w.bundle(*alice, s, *carol);
      CHECK(stepOf(bob->receive(alice->send(ContentType::kData, content, bc))) == 4);
      Bytes b = good;
      b[8] ^= 1;
      CHECK(stepOf(bob->receive(b)) == 4);
    }
    // Step 5: unknown prekey id, unknown kind.
    {
      Bytes b = good;
      b[44] ^= 0x55;
      CHECK(stepOf(bob->receive(b)) == 5);
      b = good;
      b[40] = 0x03;
      CHECK(stepOf(bob->receive(b)) == 5);
      b = good;
      b[40] = 0x02;  // signed prekey id 1 is not a one-time prekey id
      CHECK(stepOf(bob->receive(b)) == 5);
    }
    // Step 6: corrupted ciphertext; enc; prekey_id switched to another held prekey.
    {
      Bytes b = good;
      b.back() ^= 1;
      CHECK(stepOf(bob->receive(b)) == 6);
      b = good;
      b[45 + 5] ^= 1;
      CHECK(stepOf(bob->receive(b)) == 6);
      // Re-address the (signed prekey) message to held one-time prekey id 2.
      b = good;
      b[40] = 0x02;
      b[44] = static_cast<std::uint8_t>(bob->oneTimePrekeyCount(s) ? 2 : 0);
      CHECK(stepOf(bob->receive(b)) == 6);
      CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, 2));
    }
    // Step 7: malformed Inner Messages (valid encryption).
    {
      auto bad7 = [&](std::uint8_t ct, std::size_t cl, long len_delta) {
        std::size_t inner_len = innerSize(p, cl) + static_cast<std::size_t>(len_delta);
        return craft(s, bobId, spk, inner_len, [&](const Bytes& hdr, const Bytes& enc) {
          Bytes in = signedInner(aliceId, s, hdr, enc, ct, Bytes(cl, 0), 100);
          in.resize(inner_len, 0);
          return in;
        });
      };
      CHECK(stepOf(bob->receive(bad7(0x00, 32, 0))) == 7);  // content_type 0
      CHECK(stepOf(bob->receive(bad7(0x05, 32, 0))) == 7);  // content_type 5
      CHECK(stepOf(bob->receive(bad7(0x04, 7, 0))) == 7);   // Retirement Notice < 8
      CHECK(stepOf(bob->receive(bad7(0x01, 31, 0))) == 7);  // Data < 32
      CHECK(stepOf(bob->receive(bad7(0x02, 40, 0))) == 7);  // Ack != 41
      CHECK(stepOf(bob->receive(bad7(0x03, 33, 0))) == 7);  // Request != 32
      CHECK(stepOf(bob->receive(bad7(0x01, 32, 1))) == 7);  // trailing byte
      CHECK(stepOf(bob->receive(bad7(0x01, 32, -1))) == 7);  // truncated
    }
    // Step 8: sender not the hash of sender_ik; sender is the receiver itself.
    {
      Bytes m = craft(s, bobId, spk, innerSize(p, 32), [&](const Bytes& hdr, const Bytes& enc) {
        Bytes in = signedInner(aliceId, s, hdr, enc, 0x01, Bytes(32, 0), 100);
        in[1] ^= 1;  // sender
        return in;
      });
      CHECK(stepOf(bob->receive(m)) == 8);
      Identity bobIdK = identityOf("bob", s);
      Bytes self = craft(s, bobId, spk, innerSize(p, 32), [&](const Bytes& hdr, const Bytes& enc) {
        return signedInner(bobIdK, s, hdr, enc, 0x01, Bytes(32, 0), 100);
      });
      CHECK(stepOf(bob->receive(self)) == 8);
    }
    // Step 9: signatures that do not verify.
    {
      Bytes m = craft(s, bobId, spk, innerSize(p, 32), [&](const Bytes& hdr, const Bytes& enc) {
        Bytes in = signedInner(aliceId, s, hdr, enc, 0x01, Bytes(32, 0), 100);
        in.back() ^= 1;  // corrupt signature (Ed25519 part)
        return in;
      });
      CHECK(stepOf(bob->receive(m)) == 9);
      Bytes m2 = craft(s, bobId, spk, innerSize(p, 32), [&](const Bytes& hdr, const Bytes& enc) {
        Bytes e2 = enc;
        e2[0] ^= 1;  // signature over a different enc
        return signedInner(aliceId, s, hdr, e2, 0x01, Bytes(32, 0), 100);
      });
      CHECK(stepOf(bob->receive(m2)) == 9);
    }
    // Step 10: sequence not greater than last_sequence.
    {
      CHECK(accepted(bob->receive(good)));
      CHECK(stepOf(bob->receive(good)) == 10);  // replay
      std::uint64_t last = *bob->lastSequence(s, alice->nodeId(s));
      alice->setSequence(s, last - 1);  // next send reuses `last`
      CHECK(stepOf(bob->receive(alice->send(ContentType::kData, content, bs))) == 10);
      alice->setSequence(s, last + 5);
      CHECK(accepted(bob->receive(alice->send(ContentType::kData, content, bs))));
    }
    // Step 11: Acknowledgment with an invalid status.
    {
      Bytes ack(41, 0);
      ack[40] = 0x03;
      Bytes m = craft(s, bobId, spk, innerSize(p, 41), [&](const Bytes& hdr, const Bytes& enc) {
        return signedInner(aliceId, s, hdr, enc, 0x02, ack, 1000);
      });
      CHECK(stepOf(bob->receive(m)) == 11);
      ack[40] = 0x02;
      Bytes ok = craft(s, bobId, spk, innerSize(p, 41), [&](const Bytes& hdr, const Bytes& enc) {
        return signedInner(aliceId, s, hdr, enc, 0x02, ack, 1001);
      });
      CHECK(accepted(bob->receive(ok)));
    }
  }
}

namespace {
// Builds a Bundle from explicit components, signing records with `id`.
struct BundleSpec {
  std::uint8_t spk_kind = 1, otpk_kind = 2;
  std::uint64_t spk_not_after, otpk_not_after;
  bool with_otpk = true, spk_bad_pk = false, otpk_bad_pk = false, spk_bad_sig = false, otpk_bad_sig = false;
};
PrekeyRecord record(const Identity& id, Suite s, std::uint8_t kind, std::uint32_t pid, std::uint64_t na, bool bad_pk,
                    bool bad_sig) {
  PrekeyRecord r;
  r.kind = kind;
  r.prekey_id = pid;
  r.not_after = na;
  r.prekey_pk = KemKeyPair::generate().publicKey();
  if (bad_pk) r.prekey_pk[0] = 0xff, r.prekey_pk[1] |= 0x0f;
  NodeId nid = computeNodeId(s, id.publicKey());
  r.signature = id.sign(prekeySignedData(s, nid, kind, pid, na, r.prekey_pk));
  if (bad_sig) r.signature[0] ^= 1;
  return r;
}
Bytes makeBundle(const Identity& id, Suite s, const BundleSpec& b) {
  BundleBody bb;
  bb.ik = id.publicKey();
  bb.signed_prekey = record(id, s, b.spk_kind, 1, b.spk_not_after, b.spk_bad_pk, b.spk_bad_sig);
  if (b.with_otpk) bb.one_time_prekey = record(id, s, b.otpk_kind, 2, b.otpk_not_after, b.otpk_bad_pk, b.otpk_bad_sig);
  return encodeBundle(s, bb);
}
}  // namespace

TEST("bundle validation: one negative test per rule (both suites)") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice");
    Identity dave = Identity::generate(s);
    NodeId daveId = computeNodeId(s, dave.publicKey());
    const std::uint64_t now = *w.now;
    BundleSpec ok{1, 2, now + 100, now + 100};
    auto isValid = [&](const Bytes& b, const NodeId& id, Suite x) {
      return std::holds_alternative<ValidBundle>(alice->validateBundle(b, id, x));
    };
    Bytes good = makeBundle(dave, s, ok);
    CHECK(isValid(good, daveId, s));
    BundleSpec no = ok;
    no.with_otpk = false;
    CHECK(isValid(makeBundle(dave, s, no), daveId, s));

    // Outer Header invalid / wrong type.
    Bytes b = good;
    b[3] = 1;
    CHECK(!isValid(b, daveId, s));
    CHECK(!isValid(encodeFetch(s, daveId), daveId, s));
    // Suite differs from the Fetch.
    Suite other = s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
    CHECK(!isValid(good, daveId, other));
    // Body length rules.
    b = good;
    b.push_back(0);
    b[7]++;
    CHECK(!isValid(b, daveId, s));
    // NodeID of ik differs from the requested NodeID.
    CHECK(!isValid(good, alice->nodeId(s), s));
    // Signed prekey: kind, expiry, KEM key, signature.
    BundleSpec t = ok;
    t.spk_kind = 2;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    t = ok;
    t.spk_not_after = now;  // not greater than now
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    t = ok;
    t.spk_bad_pk = true;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    t = ok;
    t.spk_bad_sig = true;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    // One-time prekey: kind, expiry, KEM key, signature.
    t = ok;
    t.otpk_kind = 1;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    t = ok;
    t.otpk_not_after = now - 1;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    t = ok;
    t.otpk_bad_pk = true;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    t = ok;
    t.otpk_bad_sig = true;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
    // Record signed by a different identity.
    Identity eve = Identity::generate(s);
    BundleBody bb = decodeBundleBody(params(s), ByteView(good).subspan(8));
    bb.one_time_prekey = record(eve, s, 2, 2, now + 100, false, false);
    CHECK(!isValid(encodeBundle(s, bb), daveId, s));
    // kind values outside {1,2} in a record.
    t = ok;
    t.otpk_kind = 7;
    CHECK(!isValid(makeBundle(dave, s, t), daveId, s));
  }
}

TEST("relay: Publish validation, Fetch removes one-time prekeys, never twice, stores for offline nodes") {
  Suite s = Suite::kEd25519_XWing;
  World w;
  auto bob = w.node("bob");
  bob->addOneTimePrekeys(s, 2);
  Bytes pub = bob->makePublish(s).front();
  w.publish(*bob, s);
  CHECK(w.relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 2);
  w.publish(*bob, s);  // same ids again: not stored twice
  CHECK(w.relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 2);
  Bytes b1 = w.fetch(s, bob->nodeId(s)), b2 = w.fetch(s, bob->nodeId(s)), b3 = w.fetch(s, bob->nodeId(s));
  auto o1 = decodeBundleBody(kSuite01, ByteView(b1).subspan(8)).one_time_prekey;
  auto o2 = decodeBundleBody(kSuite01, ByteView(b2).subspan(8)).one_time_prekey;
  CHECK(o1 && o2 && o1->prekey_id != o2->prekey_id);
  CHECK(!decodeBundleBody(kSuite01, ByteView(b3).subspan(8)).one_time_prekey);
  w.relay.handle(pub);  // republishing already-handed-out one-time prekeys
  CHECK(w.relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 0);
  // Unknown node: no answer.
  CHECK(!w.relay.handle(encodeFetch(s, NodeId{1})).reply);
  // Invalid records are discarded individually.
  Bytes bad = bob->makePublish(s).front();
  bad[8 + 32 + 13] ^= 1;  // corrupt signed prekey pk -> signature invalid
  auto r = w.relay.handle(bad);
  CHECK(!r.rejected);
  // Structural violations reject the Publish.
  Bytes t = pub;
  t.push_back(0);
  CHECK(w.relay.handle(t).rejected);
  // Sealed Messages: stored until retrieved, unmodified, in order.
  auto alice = w.node("alice");
  ValidBundle vb = w.bundle(*alice, s, *bob);
  Bytes m = alice->send(ContentType::kData, dataContent("hi"), vb);
  auto fr = w.relay.handle(m);
  CHECK(fr.stored_for == bob->nodeId(s) && w.relay.storedMessages(bob->nodeId(s)) == 1);
  Bytes m2 = alice->send(ContentType::kData, dataContent("again"), vb);
  CHECK(w.relay.handle(m2).stored_for == bob->nodeId(s));
  CHECK(w.relay.storedMessageList(bob->nodeId(s)) == (std::vector<Bytes>{m, m2}));
  CHECK(w.relay.handle(ByteView(m).first(20)).rejected);
  // Relays do not accept an unassigned suite value.
  Bytes s3 = m;
  s3[2] = 0x03;
  CHECK(w.relay.handle(s3).rejected);
}

TEST("prekey lifecycle: expiry of one-time prekeys, signed prekey kept 30 days after replacement") {
  Suite s = Suite::kEd25519_XWing;
  World w;
  auto bob = w.node("bob", {s}, false);
  auto ids = bob->addOneTimePrekeys(s, 1);
  std::uint32_t old_spk = bob->currentSignedPrekeyId(s);
  bob->rotateSignedPrekey(s);
  CHECK(bob->holdsPrekey(s, PrekeyKind::kSigned, old_spk));
  *w.now += 29 * 86400;
  bob->expirePrekeys();
  CHECK(bob->holdsPrekey(s, PrekeyKind::kSigned, old_spk));
  // A one-time prekey: not_after = now + 29 days when generated; no longer
  // used after it, deleted no later than two days after it.
  CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[0]));
  CHECK(bob->unexpiredOneTimePrekeyIds(bob->nodeId(s)).empty());
  *w.now += 2 * 86400;
  bob->expirePrekeys();
  CHECK(!bob->holdsPrekey(s, PrekeyKind::kSigned, old_spk));
  CHECK(bob->holdsPrekey(s, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s)));
  // A node refuses a signed or one-time prekey lifetime above 29 days.
  for (std::uint64_t lt : {29ull * 86400 + 1, 30ull * 86400, 31ull * 86400}) {
    Node::Options o;
    o.suites = {s};
    o.signed_prekey_lifetime = lt;
    CHECK_THROWS(Node(std::move(o)));
    Node::Options o2;
    o2.suites = {s};
    o2.one_time_prekey_lifetime = lt;
    CHECK_THROWS(Node(std::move(o2)));
  }
}

TEST("signed prekey lifetime: node limit 29 days, validity 30 days (one day of clock skew)") {
  for (Suite s : kSuites) {
    World w;
    Node::Options o;
    o.suites = {s};
    o.clock = [n = w.now] { return *n; };
    o.signed_prekey_lifetime = 29 * 86400;  // the maximum a node may use
    Node bob(std::move(o));
    const PrekeyRecord& r = bob.prekeyRecord(s, PrekeyKind::kSigned, bob.currentSignedPrekeyId(s));
    CHECK(r.not_after == *w.now + 29 * 86400);
    // Valid for a validator at the same time, and for one whose clock is a full day behind.
    CHECK(!prekeyRecordError(s, bob.identityKey(s), bob.nodeId(s), r, *w.now));
    CHECK(!prekeyRecordError(s, bob.identityKey(s), bob.nodeId(s), r, *w.now - 86400));
    // More than a day behind: beyond the 30-day validity bound.
    CHECK(prekeyRecordError(s, bob.identityKey(s), bob.nodeId(s), r, *w.now - 86400 - 1).has_value());
    // A relay whose clock is a day behind still stores and serves it.
    auto lagging = std::make_shared<std::uint64_t>(*w.now - 86400);
    Relay relay([lagging] { return *lagging; });
    for (const Bytes& m : bob.makePublish(s)) CHECK(!relay.handle(m).rejected);
    CHECK(relay.handle(encodeFetch(s, bob.nodeId(s))).reply.has_value());
  }
}

TEST("revised spec: duplicate prekey_id inside one Publish is stored once") {
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob");
    bob->addOneTimePrekeys(s, 2);
    PublishBody pb = decodePublishBody(params(s), ByteView(bob->makePublish(s).front()).subspan(8));
    PrekeyRecord first = pb.one_time_prekeys[0];
    // [invalid copy of id X, valid id X, valid id X again, other valid id]
    PrekeyRecord broken = first;
    broken.signature[0] ^= 1;
    PublishBody dup = pb;
    dup.one_time_prekeys = {broken, first, first, pb.one_time_prekeys[1]};
    auto r = w.relay.handle(encodePublish(s, dup));
    CHECK(!r.rejected);
    CHECK(w.relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 2);
    Bytes b1 = w.fetch(s, bob->nodeId(s)), b2 = w.fetch(s, bob->nodeId(s)), b3 = w.fetch(s, bob->nodeId(s));
    auto o1 = decodeBundleBody(params(s), ByteView(b1).subspan(8)).one_time_prekey;
    auto o2 = decodeBundleBody(params(s), ByteView(b2).subspan(8)).one_time_prekey;
    auto o3 = decodeBundleBody(params(s), ByteView(b3).subspan(8)).one_time_prekey;
    CHECK(o1 && o2 && !o3);
    CHECK(o1 && *o1 == first);  // the valid record, not the broken one
    CHECK(o1 && o2 && o1->prekey_id != o2->prekey_id);
  }
}

TEST("revised spec: kind mismatch in Publish rejects the whole Publish") {
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    PublishBody pb = decodePublishBody(params(s), ByteView(bob->makePublish(s).front()).subspan(8));
    // A one-time prekey record listed with kind 0x01 (correctly signed as such).
    PublishBody bad1 = pb;
    bad1.one_time_prekeys.push_back(pb.signed_prekey);
    CHECK(w.relay.handle(encodePublish(s, bad1)).rejected);
    // signed_prekey with kind 0x02.
    PublishBody bad2 = pb;
    bad2.signed_prekey = pb.one_time_prekeys[0];
    bad2.one_time_prekeys.clear();
    CHECK(w.relay.handle(encodePublish(s, bad2)).rejected);
    // Nothing was stored: no answer, no one-time prekeys.
    CHECK(!w.relay.handle(encodeFetch(s, bob->nodeId(s))).reply);
    CHECK(w.relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 0);
  }
}

TEST("revised spec: expired records are never put in a Bundle") {
  for (Suite s : kSuites) {
    World w;
    Node::Options o;
    o.suites = {s};
    o.clock = [n = w.now] { return *n; };
    o.signed_prekey_lifetime = 7 * 86400;
    o.one_time_prekey_lifetime = 86400;
    Node bob(std::move(o));
    bob.addOneTimePrekeys(s, 1);
    w.publish(bob, s);
    *w.now += 86400;  // one-time prekey: not_after == now -> expired
    Bytes b = w.fetch(s, bob.nodeId(s));
    CHECK(!decodeBundleBody(params(s), ByteView(b).subspan(8)).one_time_prekey);
    CHECK(w.relay.storedOneTimePrekeys(s, bob.nodeId(s)) == 0);
    *w.now += 6 * 86400;  // signed prekey: not_after == now -> expired, no answer
    CHECK(!w.relay.handle(encodeFetch(s, bob.nodeId(s))).reply);
    // A new signed prekey makes the relay answer again.
    bob.rotateSignedPrekey(s);
    w.publish(bob, s);
    CHECK(w.relay.handle(encodeFetch(s, bob.nodeId(s))).reply.has_value());
  }
}

TEST("revised spec: unsolicited or already answered Bundle is rejected") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob"), carol = w.node("carol");
    w.publish(*bob, s);
    w.publish(*carol, s);
    Bytes bundle = w.fetch(s, bob->nodeId(s));  // fetched by someone else
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(bundle)));
    CHECK(stepOf(alice->receive(bundle)) == 2);
    // A Fetch for carol is not answered by bob's Bundle.
    alice->makeFetch(s, carol->nodeId(s));
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(bundle)));
    CHECK(alice->fetchOutstanding(s, carol->nodeId(s)));
    // Solicited: accepted once (also through receive(), step 2), then answered.
    alice->makeFetch(s, bob->nodeId(s));
    auto r = alice->receive(bundle);
    CHECK(std::holds_alternative<ValidBundle>(r));
    CHECK(!alice->fetchOutstanding(s, bob->nodeId(s)));
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(bundle)));
    // A Fetch for suite X is not answered by a Bundle of the other suite.
    Suite other = s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
    w.publish(*bob, other);
    alice->makeFetch(s, bob->nodeId(s));
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(w.fetch(other, bob->nodeId(other)))));
  }
}

TEST("revised spec: a rejected Bundle does not clear the Fetch; a later valid Bundle is accepted") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    w.publish(*bob, s);
    Bytes good = w.relay.handle(alice->makeFetch(s, bob->nodeId(s))).reply.value();
    // Invalid answer for the same Fetch: same ik, corrupted one-time prekey signature.
    Bytes bad = good;
    bad.back() ^= 1;
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(bad)));
    CHECK(alice->fetchOutstanding(s, bob->nodeId(s)));
    CHECK(stepOf(alice->receive(bad)) == 2);
    CHECK(alice->fetchOutstanding(s, bob->nodeId(s)));
    auto r = alice->processBundle(good);
    CHECK(std::holds_alternative<ValidBundle>(r));
    CHECK(!alice->fetchOutstanding(s, bob->nodeId(s)));
    if (auto* vb = std::get_if<ValidBundle>(&r)) CHECK(accepted(bob->receive(alice->send(ContentType::kData, dataContent("ok"), *vb))));
  }
}

TEST("revised spec: plaintext shorter than 45 + Nik + Nsig is rejected") {
  for (Suite s : kSuites) {
    const SuiteParams& p = params(s);
    Bytes shortPt(kInnerFixed + p.Nik + p.Nsig - 1, 0x01);
    CHECK_THROWS(decodeInner(p, shortPt));
    // Through receive(): with a fixed-length tag the step-3 minimum already
    // implies plaintext >= 45 + Nik + Nsig, so such a message stops at step 3.
    World w;
    auto bob = w.node("bob");
    const PrekeyRecord spk = bob->prekeyRecord(s, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s));
    Bytes m = craft(s, bob->nodeId(s), spk, shortPt.size(), [&](const Bytes&, const Bytes&) { return shortPt; });
    CHECK(stepOf(bob->receive(m)) == 3);
  }
}

TEST("revised spec: sequence never exceeds 2^64 - 1; last_sequence never decreases") {
  Suite s = Suite::kEd25519_XWing;
  World w;
  auto alice = w.node("alice"), bob = w.node("bob");
  w.publish(*bob, s);
  ValidBundle b = w.bundle(*alice, s, *bob);
  CHECK(accepted(bob->receive(alice->send(ContentType::kData, dataContent("a"), b))));
  alice->setSequence(s, std::numeric_limits<std::uint64_t>::max() - 1);
  auto r = bob->receive(alice->send(ContentType::kData, dataContent("max"), b));
  CHECK(accepted(r) && accepted(r)->sequence == std::numeric_limits<std::uint64_t>::max());
  CHECK_THROWS(alice->send(ContentType::kData, dataContent("over"), b));
  CHECK(bob->lastSequence(s, alice->nodeId(s)) == std::numeric_limits<std::uint64_t>::max());
  alice->setSequence(s, 5);
  CHECK(stepOf(bob->receive(alice->send(ContentType::kData, dataContent("low"), b))) == 10);
  CHECK(bob->lastSequence(s, alice->nodeId(s)) == std::numeric_limits<std::uint64_t>::max());
}

TEST("applied issues: signed prekey with far-future not_after is rejected by relay and node") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice");
    const std::uint64_t now = *w.now;
    Identity dave = Identity::generate(s);
    NodeId daveId = computeNodeId(s, dave.publicKey());
    auto bundleWith = [&](std::uint64_t na) {
      BundleBody bb{dave.publicKey(), record(dave, s, 1, 1, na, false, false), std::nullopt};
      return encodeBundle(s, bb);
    };
    CHECK(std::holds_alternative<ValidBundle>(alice->validateBundle(bundleWith(now + 2592000), daveId, s)));
    CHECK(std::holds_alternative<BundleRejected>(alice->validateBundle(bundleWith(now + 2592001), daveId, s)));
    CHECK(std::holds_alternative<BundleRejected>(alice->validateBundle(bundleWith(now + 10 * 2592000), daveId, s)));
    // The bound applies to both kinds.
    PrekeyRecord far = record(dave, s, 2, 2, now + 2592001, false, false);
    CHECK(prekeyRecordError(s, dave.publicKey(), daveId, far, now).has_value());
    PrekeyRecord otpk = record(dave, s, 2, 2, now + 2592000, false, false);
    CHECK(!prekeyRecordError(s, dave.publicKey(), daveId, otpk, now));
    {
      BundleBody bb{dave.publicKey(), record(dave, s, 1, 1, now + 86400, false, false), far};
      CHECK(std::holds_alternative<BundleRejected>(alice->validateBundle(encodeBundle(s, bb), daveId, s)));
      bb.one_time_prekey = otpk;
      CHECK(std::holds_alternative<ValidBundle>(alice->validateBundle(encodeBundle(s, bb), daveId, s)));
    }
    // Relay: the far-future signed prekey is discarded, so it never answers.
    PublishBody pb{dave.publicKey(), record(dave, s, 1, 1, now + 2592001, false, false), {otpk, far}};
    auto r = w.relay.handle(encodePublish(s, pb));
    CHECK(!r.rejected);
    CHECK(!w.relay.handle(encodeFetch(s, daveId)).reply);
    // Pinning attempt: a valid signed prekey is then accepted and served.
    pb.signed_prekey = record(dave, s, 1, 3, now + 86400, false, false);
    pb.one_time_prekeys.clear();
    w.relay.handle(encodePublish(s, pb));
    auto f = w.relay.handle(encodeFetch(s, daveId));
    CHECK(f.reply && decodeBundleBody(params(s), ByteView(*f.reply).subspan(8)).signed_prekey.prekey_id == 3);
  }
}

TEST("applied issues: makePublish splits so that each body_length <= 65535") {
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob", {s}, false);
    const std::size_t n = s == Suite::kEd25519_XWing ? 120 : 30;
    bob->addOneTimePrekeys(s, n);
    auto pubs = bob->makePublish(s);
    const std::size_t per = s == Suite::kEd25519_XWing ? 49 : 12;
    CHECK(pubs.size() == (n + per - 1) / per);
    std::size_t total = 0;
    for (const Bytes& m : pubs) {
      OuterHeader h = decodeHeader(m, SuiteSet::all());
      CHECK(h.body_length <= 65535);
      total += decodePublishBody(params(s), ByteView(m).subspan(8)).one_time_prekeys.size();
      CHECK(!w.relay.handle(m).rejected);
    }
    CHECK(total == n);
    CHECK(w.relay.storedOneTimePrekeys(s, bob->nodeId(s)) == n);
    // One more prekey per message would exceed 65535.
    CHECK(params(s).Nik + 2 + (per + 2) * prekeyRecordSize(params(s)) > 65535);
    CHECK(bob->makePublish(s).size() >= 1);
    Node::Options o;
    o.suites = {s};
    Node empty(std::move(o));
    CHECK(empty.makePublish(s).size() == 1);
  }
}

TEST("applied issues: relay rejects a Sealed Message shorter than the minimum") {
  for (Suite s : kSuites) {
    World w;
    const SuiteParams& p = params(s);
    Bytes m(8 + minSealedBody(p) - 1, 0x00);
    Bytes h = encodeHeader(MsgType::kSealed, s, static_cast<std::uint32_t>(m.size() - 8));
    std::copy(h.begin(), h.end(), m.begin());
    auto r = w.relay.handle(m);
    CHECK(r.rejected && !r.stored_for);
    CHECK(w.relay.storedMessages(NodeId{}) == 0);
    Bytes ok(8 + minSealedBody(p), 0x00);
    h = encodeHeader(MsgType::kSealed, s, static_cast<std::uint32_t>(ok.size() - 8));
    std::copy(h.begin(), h.end(), ok.begin());
    // Long enough; refused only because nobody published for its receiver.
    const auto r2 = w.relay.handle(ok);
    CHECK(r2.rejected && r2.reason.find("no Publish") != std::string::npos);
  }
}

TEST("step 11: rate limit on new peer records") {
  for (Suite s : kSuites) {
    World w;
    Node::Options o;
    o.suites = {s};
    o.clock = [n = w.now] { return *n; };
    o.max_new_peers = 2;
    o.new_peer_window = 3600;
    Node bob(std::move(o));
    bob.addOneTimePrekeys(s, 1);
    w.publish(bob, s);
    auto a = w.node("alice"), c = w.node("carol"), d = w.node("dave");
    auto send = [&](Node& from, const std::string& t) {
      return from.send(ContentType::kData, dataContent(t), w.bundle(from, s, bob));
    };
    CHECK(accepted(bob.receive(send(*a, "a1"))));  // uses the one-time prekey
    CHECK(accepted(bob.receive(send(*c, "c1"))));
    // Third new peer within the window: rejected at step 11, no state change.
    CHECK(stepOf(bob.receive(send(*d, "d1"))) == 11);
    CHECK(bob.peerCount(s) == 2 && !bob.lastSequence(s, d->nodeId(s)));
    // Existing peers are not limited.
    CHECK(accepted(bob.receive(send(*a, "a2"))));
    // After the window, a new peer is accepted again.
    *w.now += 3600;
    CHECK(accepted(bob.receive(send(*d, "d2"))));
    CHECK(bob.peerCount(s) == 3);
  }
  // Default: no limit.
  World w;
  auto bob = w.node("bob");
  w.publish(*bob, Suite::kEd25519_XWing);
  for (int i = 0; i < 5; ++i) {
    auto x = w.node("peer" + std::to_string(i));
    CHECK(accepted(bob->receive(x->send(ContentType::kData, dataContent("x"), w.bundle(*x, Suite::kEd25519_XWing, *bob)))));
  }
}

TEST("sender forgets used one-time prekeys after their not_after") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice");
    Node::Options o;
    o.suites = {s};
    o.clock = [n = w.now] { return *n; };
    o.one_time_prekey_lifetime = 86400;
    Node bob(std::move(o));
    bob.addOneTimePrekeys(s, 1);
    w.publish(bob, s);
    ValidBundle b = w.bundle(*alice, s, bob);
    CHECK(alice->send(ContentType::kData, dataContent("1"), b)[40] == 2);
    CHECK(alice->usedRemoteOneTimePrekeyCount(s) == 1);
    CHECK(alice->send(ContentType::kData, dataContent("2"), b)[40] == 1);  // not reused
    CHECK(alice->usedRemoteOneTimePrekeyCount(s) == 1);
    *w.now += 86400;  // one-time prekey not_after reached
    alice->expirePrekeys();
    CHECK(alice->usedRemoteOneTimePrekeyCount(s) == 0);
    // An expired one-time prekey is still never selected (sender checks not_after).
    CHECK(alice->send(ContentType::kData, dataContent("3"), b)[40] == 1);
  }
}

// ------------------------------------------------- Prekeys (lifetimes)

TEST("prekeys: one-time not_after = now + 29 days when generated; deleted on acceptance and two days after not_after") {
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob", {s}), alice = w.node("alice", {s});
    auto ids = bob->addOneTimePrekeys(s, 3);
    CHECK(bob->prekeyRecord(s, PrekeyKind::kOneTime, ids[0]).not_after == *w.now + 29 * 86400);
    w.publish(*bob, s);
    // Deleted when a message encrypted to it is accepted.
    ValidBundle b = w.bundle(*alice, s, *bob);
    CHECK(b.one_time_prekey && b.one_time_prekey->prekey_id == ids[0]);
    CHECK(accepted(bob->receive(alice->send(ContentType::kData, dataContent("x"), b))));
    CHECK(!bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[0]));
    // Negative: a rejected message does not delete it.
    ValidBundle b2 = w.bundle(*alice, s, *bob);
    Bytes m = alice->send(ContentType::kData, dataContent("y"), b2);
    ValidBundle b3 = w.bundle(*alice, s, *bob);
    CHECK(b3.one_time_prekey && b3.one_time_prekey->prekey_id == ids[2]);
    const Bytes late = alice->send(ContentType::kData, dataContent("z"), b3);
    m.back() ^= 1;
    CHECK(stepOf(bob->receive(m)) == 6);
    CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[1]));
    // A message sent just before not_after and retrieved after it is still
    // decrypted: the private key is kept for two days after not_after.
    *w.now += 29 * 86400 + 86400;
    CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[1]));
    CHECK(bob->unexpiredOneTimePrekeyIds(bob->nodeId(s)).empty());  // not published again
    m.back() ^= 1;
    CHECK(accepted(bob->receive(m)));
    CHECK(!bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[1]));
    // Two days after not_after: deleted, by any operation (here receive()).
    *w.now += 86400 - 1;
    CHECK(stepOf(bob->receive(ByteView(m).first(3))) == 1);
    CHECK(bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[2]));
    *w.now += 1;
    CHECK(stepOf(bob->receive(late)) == 5);
    CHECK(!bob->holdsPrekey(s, PrekeyKind::kOneTime, ids[2]));
  }
}

TEST("prekeys: a signed prekey private key is deleted 30 days after replacement or after not_after, whichever first") {
  const Suite s = Suite::kEd25519_XWing;
  // Never replaced: 30 days after its not_after (7 days): day 37.
  {
    World w;
    auto bob = w.node("bob", {s}, false);
    const std::uint32_t id = bob->currentSignedPrekeyId(s);
    *w.now += 37 * 86400 - 1;
    bob->expirePrekeys();
    CHECK(bob->holdsPrekey(s, PrekeyKind::kSigned, id));
    *w.now += 1;
    bob->expirePrekeys();
    CHECK(!bob->holdsPrekey(s, PrekeyKind::kSigned, id));
    // A node with no unexpired signed prekey refuses to publish until it rotates.
    CHECK_THROWS(bob->makePublish(s));
    bob->rotateSignedPrekey(s);
    CHECK(bob->makePublish(s).size() == 1);
  }
  // Replaced on day 1 with a 29-day lifetime: day 31 (30 days after
  // replacement) comes before day 59 (30 days after not_after).
  {
    World w;
    Node::Options o;
    o.suites = {s};
    o.clock = [n = w.now] { return *n; };
    o.signed_prekey_lifetime = 29 * 86400;
    Node bob(std::move(o));
    const std::uint32_t id = bob.currentSignedPrekeyId(s);
    *w.now += 86400;
    bob.rotateSignedPrekey(s);
    *w.now += 30 * 86400 - 1;
    bob.expirePrekeys();
    CHECK(bob.holdsPrekey(s, PrekeyKind::kSigned, id));
    *w.now += 1;
    bob.expirePrekeys();
    CHECK(!bob.holdsPrekey(s, PrekeyKind::kSigned, id));
  }
}

// ------------------------------------------------------- Fetch / Bundles

TEST("Fetch: several outstanding for one N; each accepted Bundle ends exactly one; at most one Bundle per Fetch") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 3);
    w.publish(*bob, s);
    const NodeId b = bob->nodeId(s);
    Bytes f1 = alice->makeFetch(s, b), f2 = alice->makeFetch(s, b);
    CHECK(f1.size() == 40 && alice->outstandingFetches(s, b) == 2);
    Bytes r1 = *w.relay.handle(f1).reply, r2 = *w.relay.handle(f2).reply, r3 = w.fetch(s, b);
    CHECK(std::holds_alternative<ValidBundle>(alice->processBundle(r1)));
    CHECK(alice->outstandingFetches(s, b) == 1);
    CHECK(std::holds_alternative<ValidBundle>(alice->processBundle(r2)));
    CHECK(alice->outstandingFetches(s, b) == 0);
    // Two Fetches, two Bundles: a third Bundle (and a replay) is rejected.
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(r3)));
    CHECK(std::holds_alternative<BundleRejected>(alice->processBundle(r1)));
    CHECK(alice->heldBundles(s, b) == 2);
  }
}

TEST("Fetch: the local timeout ends a Fetch; a Bundle after it is rejected") {
  const Suite s = Suite::kEd25519_XWing;
  World w;
  Node::Options o;
  o.suites = {s};
  o.clock = [n = w.now] { return *n; };
  o.fetch_timeout = 60;
  Node alice(std::move(o));
  auto bob = w.node("bob", {s});
  w.publish(*bob, s);
  Bytes reply = *w.relay.handle(alice.makeFetch(s, bob->nodeId(s))).reply;
  *w.now += 59;
  alice.expirePrekeys();
  CHECK(alice.fetchOutstanding(s, bob->nodeId(s)));
  *w.now += 1;
  CHECK(std::holds_alternative<BundleRejected>(alice.processBundle(reply)));
  CHECK(!alice.fetchOutstanding(s, bob->nodeId(s)));
  // dropFetch is the same, by hand.
  alice.makeFetch(s, bob->nodeId(s));
  alice.dropFetch(s, bob->nodeId(s));
  CHECK(std::holds_alternative<BundleRejected>(alice.processBundle(reply)));
}

TEST("sending: only from a Bundle that the node accepted and holds, with an unexpired signed prekey") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    bob->addOneTimePrekeys(s, 1);
    w.publish(*bob, s);
    // A Bundle that alice never accepted (validated only): refused.
    Bytes raw = w.fetch(s, bob->nodeId(s));
    auto v = alice->validateBundle(raw, bob->nodeId(s), s);
    CHECK(std::holds_alternative<ValidBundle>(v));
    CHECK_THROWS(alice->send(ContentType::kData, dataContent("x"), std::get<ValidBundle>(v)));
    CHECK(alice->sequence(s) == 0);
    // Accepted: sendable; the caller may leave out the one-time prekey.
    ValidBundle b = w.bundle(*alice, s, *bob);
    ValidBundle signed_only = b;
    signed_only.one_time_prekey.reset();
    CHECK(alice->send(ContentType::kData, dataContent("x"), signed_only)[40] == 0x01);
    // A modified Bundle (another signed prekey) is not one that was accepted.
    ValidBundle forged = b;
    forged.signed_prekey.not_after += 1;
    CHECK_THROWS(alice->send(ContentType::kData, dataContent("x"), forged));
    // Once the signed prekey expired, the held Bundle is discarded: refused.
    *w.now = b.signed_prekey.not_after;
    CHECK_THROWS(alice->send(ContentType::kData, dataContent("x"), b));
    CHECK(alice->heldBundles(s, bob->nodeId(s)) == 0);
  }
}

TEST("sending: the one-time prekey only if unexpired and not used; else the signed prekey") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice");
    Node::Options o;
    o.suites = {s};
    o.clock = [n = w.now] { return *n; };
    o.one_time_prekey_lifetime = 3600;
    Node bob(std::move(o));
    bob.addOneTimePrekeys(s, 2);
    w.publish(bob, s);
    ValidBundle b1 = w.bundle(*alice, s, bob), b2 = w.bundle(*alice, s, bob);
    CHECK(alice->send(ContentType::kData, dataContent("1"), b1)[40] == 0x02);
    CHECK(alice->send(ContentType::kData, dataContent("2"), b1)[40] == 0x01);  // used
    *w.now += 3600;  // b2's one-time prekey expired
    CHECK(alice->send(ContentType::kData, dataContent("3"), b2)[40] == 0x01);
  }
}

// ------------------------------------------- several identity keys per suite

TEST("several identity keys of one suite: step 4 selects the key; peer tables and counters are per key") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    const NodeId b1 = bob->nodeId(s), b2 = bob->addIdentityKey(s);
    CHECK(b1 != b2 && bob->ownNodeIds(s) == std::vector<NodeId>({b1, b2}));
    CHECK(bob->identityKey(b1) != bob->identityKey(b2) && bob->suiteOf(b2) == s);
    w.publish(*bob, b1);
    w.publish(*bob, b2);
    auto r1 = bob->receive(alice->send(ContentType::kData, dataContent("to 1"), w.bundleOf(*alice, s, b1)));
    auto r2 = bob->receive(alice->send(ContentType::kData, dataContent("to 2"), w.bundleOf(*alice, s, b2)));
    CHECK(accepted(r1) && accepted(r1)->receiver == b1);
    CHECK(accepted(r2) && accepted(r2)->receiver == b2);
    CHECK(bob->lastSequence(b1, alice->nodeId(s)) == 1u && bob->lastSequence(b2, alice->nodeId(s)) == 2u);
    CHECK(bob->peerCount(b1) == 1 && bob->peerCount(b2) == 1);
    // Each key has its own sequence counter.
    w.publish(*alice, s);
    ValidBundle ba = w.bundle(*bob, s, *alice);
    CHECK(accepted(alice->receive(bob->send(b1, ContentType::kData, dataContent("a"), ba))));
    CHECK(accepted(alice->receive(bob->send(b2, ContentType::kData, dataContent("b"), ba))));
    CHECK(bob->sequence(b1) == 1 && bob->sequence(b2) == 1);
    // Replay of a message accepted by one key is rejected by the other key (step 4/6).
    Bytes m = alice->send(ContentType::kData, dataContent("c"), w.bundleOf(*alice, s, b1));
    CHECK(accepted(bob->receive(m)));
    Bytes redirected = m;
    CHECK(redirected.size() > 8 + b2.size());
    if (redirected.size() > 8 + b2.size()) std::copy(b2.begin(), b2.end(), redirected.begin() + 8);
    CHECK(rejected(bob->receive(redirected)));
    CHECK(bob->lastSequence(b2, alice->nodeId(s)) == 2u);
  }
}

TEST("step 8: a message from another own key of the suite is accepted; sender == receiver is rejected") {
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob");
    const NodeId b1 = bob->nodeId(s), b2 = bob->addIdentityKey(s);
    w.publish(*bob, b2);
    auto r = bob->receive(bob->send(b1, ContentType::kData, dataContent("self"), w.bundleOf(*bob, s, b2)));
    CHECK(accepted(r) && accepted(r)->sender == b1 && accepted(r)->receiver == b2);
    // A key does not send to itself (the receiver would reject it at step 8).
    w.publish(*bob, b1);
    CHECK_THROWS(bob->send(b1, ContentType::kData, dataContent("self"), w.bundleOf(*bob, s, b1)));
    const PrekeyRecord spk = bob->prekeyRecord(b1, PrekeyKind::kSigned, bob->currentSignedPrekeyId(b1));
    Identity k1 = identityFor("bob", s);
    Bytes self = craft(s, b1, spk, innerSize(params(s), 32), [&](const Bytes& hdr, const Bytes& enc) {
      return signedInner(k1, s, hdr, enc, 0x01, Bytes(32, 0), 9);
    });
    CHECK(stepOf(bob->receive(self)) == 8);
  }
}

TEST("two identity keys of a suite never encrypt to the same one-time prekey") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    const NodeId a1 = alice->nodeId(s), a2 = alice->addIdentityKey(s);
    bob->addOneTimePrekeys(s, 1);
    w.publish(*bob, s);
    ValidBundle b = w.bundle(*alice, s, *bob);
    Bytes m1 = alice->send(a1, ContentType::kData, dataContent("1"), b);
    Bytes m2 = alice->send(a2, ContentType::kData, dataContent("2"), b);
    CHECK(m1[40] == 0x02 && m2[40] == 0x01);
    CHECK(alice->usedRemoteOneTimePrekeyCount(s) == 1);
    CHECK(accepted(bob->receive(m1)) && accepted(bob->receive(m2)));
    // In another suite, the used one-time prekeys are recorded separately.
    const Suite o = otherSuite(s);
    CHECK(alice->usedRemoteOneTimePrekeyCount(o) == 0);
  }
}

TEST("a supported suite without identity key: Bundles and Fetches yes, Sealed Messages no; unsupported suite rejected") {
  const Suite s1 = Suite::kEd25519_XWing, s2 = Suite::kMlDsa65Ed25519_XWing;
  World w;
  auto kim = w.node("kim", kSuites, true, std::vector<Suite>{s1});
  auto bob = w.node("bob");
  CHECK(kim->supports(s2) && !kim->hasIdentityKey(s2) && kim->ownNodeIds(s2).empty());
  CHECK_THROWS(kim->nodeId(s2));
  CHECK_THROWS(kim->addOneTimePrekeys(s2, 1));
  w.publish(*bob, s2);
  ValidBundle b = w.bundle(*kim, s2, *bob);  // Fetch and Bundle in suite 0x02
  CHECK(b.suite == s2);
  CHECK_THROWS(kim->send(ContentType::kData, dataContent("x"), b));  // no key of suite 0x02
  // A Sealed Message of suite 0x02: no identity key to address (step 4).
  auto alice = w.node("alice");
  w.publish(*alice, s2);
  ValidBundle ba = w.bundle(*bob, s2, *alice);
  Bytes m = bob->send(ContentType::kData, dataContent("x"), ba);
  std::copy(kim->nodeId(s1).begin(), kim->nodeId(s1).end(), m.begin() + 8);
  CHECK(stepOf(kim->receive(m)) == 4);
  // Adding a key later turns it into an ordinary suite.
  const NodeId k2 = kim->addIdentityKey(s2);
  w.publish(*kim, k2);
  CHECK(accepted(kim->receive(bob->send(ContentType::kData, dataContent("x"), w.bundleOf(*bob, s2, k2)))));
  // A node that does not support a suite rejects its messages at step 1.
  auto only1 = w.node("only1", {s1});
  CHECK(stepOf(only1->receive(m)) == 1);
  CHECK(stepOf(only1->receive(w.fetch(s2, bob->nodeId(s2)))) == 1);
  CHECK_THROWS(only1->makeFetch(s2, bob->nodeId(s2)));
}

// ---------------------------------------------------- Message Exchanges

TEST("Message Exchanges: the accepting key answers; Acknowledgments and Retirement Notices are never answered") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    const NodeId b2 = bob->addIdentityKey(s);
    w.publish(*bob, b2);
    w.publish(*alice, s);
    auto r = bob->receive(alice->send(ContentType::kData, dataContent("x"), w.bundleOf(*alice, s, b2)));
    const Accepted* a = accepted(r);
    CHECK(a && a->receiver == b2);
    if (!a) continue;
    ValidBundle ba = w.bundle(*bob, s, *alice);
    Bytes ack = bob->answer(*a, ContentType::kAck, encodeAck(AckContent{a->sequence, {}, 0}), ba);
    auto ra = alice->receive(ack);
    CHECK(accepted(ra) && accepted(ra)->sender == b2);  // the key that accepted it, not the primary one
    CHECK(bob->sequence(b2) == 1 && bob->sequence(s) == 0);
    // Negative: an Acknowledgment is not answered; a Data message is answered only with an Acknowledgment
    // of its sequence; the answer goes to the sender.
    CHECK_THROWS(alice->answer(*accepted(ra), ContentType::kAck, encodeAck(AckContent{1, {}, 0}), w.bundleOf(*alice, s, b2)));
    CHECK_THROWS(bob->answer(*a, ContentType::kData, dataContent("x"), ba));
    CHECK_THROWS(bob->answer(*a, ContentType::kAck, encodeAck(AckContent{a->sequence + 1, {}, 0}), ba));
    w.publish(*bob, s);
    CHECK_THROWS(alice->answer(*a, ContentType::kAck, encodeAck(AckContent{a->sequence, {}, 0}), w.bundle(*alice, s, *bob)));
    // A Data Request: answered with Data of the requested data_id, or Not Found.
    RequestContent q{NodeId{0x42}};
    auto rq = bob->receive(alice->send(ContentType::kRequest, encodeRequest(q), w.bundleOf(*alice, s, b2)));
    const Accepted* aq = accepted(rq);
    CHECK(aq != nullptr);
    if (!aq) continue;
    DataContent wrong{NodeId{0x43}, {}};
    CHECK_THROWS(bob->answer(*aq, ContentType::kData, encodeData(wrong), ba));
    CHECK_THROWS(bob->answer(*aq, ContentType::kAck, encodeAck(AckContent{aq->sequence, {}, 0}), ba));
    CHECK(accepted(alice->receive(bob->answer(*aq, ContentType::kAck, encodeAck(AckContent{aq->sequence, {}, 2}), ba))));
    CHECK(accepted(alice->receive(bob->answer(*aq, ContentType::kData, encodeData(DataContent{q.data_id, {1}}), ba))));
  }
}

TEST_MAIN()
