// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Retirement of identity keys: the status table, "Processing a Retirement
// Message" (rules 1-3 with the three cases of rule 2), receive steps 10-12
// for Retirement Notices, the successor check, the relay, and "Retiring
// One's Own Identity Key" (owner rules, exposure). Several tests mirror
// properties proved in the Lean model (formal/README.md), named in the test.
#include <algorithm>

#include "fixture.hpp"

using namespace pqsm;
using namespace fx;

namespace {

// alice is the identity that is retired; bob has a peer record for her;
// carol and dave can be successors. All use suite `s` only.
struct Scene {
  Suite s;
  World w;
  std::unique_ptr<Node> alice, bob, carol, dave;
  NodeId aliceId{};

  explicit Scene(Suite suite) : s(suite) {
    alice = w.node("alice", {s});
    bob = w.node("bob", {s});
    carol = w.node("carol", {s});
    dave = w.node("dave", {s});
    for (Node* n : {alice.get(), bob.get(), carol.get(), dave.get()}) w.publish(*n, s);
    w.introduce(*alice, s, *bob);
    aliceId = alice->nodeId(s);
  }
  Identity aliceKey() const { return identityFor("alice", s); }
  Bytes revocation() const { return alice->signRevocation(s); }
  // Signed by alice's Node (so alice may send it).
  Bytes rotationTo(const Node& successor) {
    Bytes consent = successor.signSuccessorConsent(successor.nodeId(s), s, aliceId);
    return alice->makeRotation(aliceId, s, successor.identityKey(s), consent);
  }
  // Signed with a copy of alice's key by someone else.
  Bytes foreignRotationTo(const std::string& name) const {
    return rotationOf(aliceKey(), s, identityFor(name, s), s);
  }
  RetirementStatus atBob() const { return bob->retirementStatus(s, aliceId); }
  RetirementStatus atRelay() const { return w.relay.retirementStatus(s, aliceId); }
  // Accepted by bob (as a message of type 0x05/0x06) and by the relay; both record `want`.
  void accept(const Bytes& msg, const RetirementStatus& want) {
    auto r = bob->receive(msg);
    auto* a = retirementAccepted(r);
    CHECK(a && a->suite == s && a->node_id == aliceId && a->status == want && !a->own_key_exposed);
    CHECK(atBob() == want);
    auto rr = w.relay.handle(msg);
    CHECK(!rr.rejected && rr.retired && rr.retired->node_id == aliceId && rr.retired->status == want);
    CHECK(atRelay() == want);
  }
  // Rejected by bob under rule 3 and by the relay; the status stays `want`.
  void noChange(const Bytes& msg, const RetirementStatus& want) {
    CHECK(ruleOf(bob->processRetirement(msg)) == 3);
    CHECK(stepOf(bob->receive(msg)) == 2);
    CHECK(atBob() == want);
    auto rr = w.relay.handle(msg);
    CHECK(rr.rejected && !rr.retired);
    CHECK(atRelay() == want);
  }
};

RetirementMessage parse(const Bytes& m) { return decodeRetirement(m, SuiteSet::all()); }

}  // namespace

// ------------------------------------------------------------- status table

TEST("status table: every row and every other case; agreement is new_suite, new_node_id and SHA256(successor)") {
  const Suite s = Suite::kEd25519_XWing;
  Identity a = identityFor("alice", s);
  const RetirementMessage rev = parse(revocationOf(a, s));
  const NodeId n1{1}, n2{2};
  const Bytes succ1(10, 1), succ2(10, 2);
  const RetirementMessage r1 = parse(rawRotation(a, s, 0x01, n1, succ1));
  const RetirementStatus active{}, revoked = revokedStatus(), rot1 = rotatedTo(rawRotation(a, s, 0x01, n1, succ1));
  // Revocation | active -> revoked; Revocation | rotated -> revoked.
  CHECK(nextRetirementStatus(active, rev) == revoked);
  CHECK(nextRetirementStatus(rot1, rev) == revoked);
  // Rotation | active -> rotated, by this Rotation (new_suite, new_node_id, SHA256(successor)).
  CHECK(nextRetirementStatus(active, r1) == rot1);
  CHECK(rot1.new_suite == 0x01 && rot1.new_node_id == n1);
  Bytes h = sha256(succ1);
  CHECK(std::equal(h.begin(), h.end(), rot1.successor_hash.begin()));
  // Rotation | rotated by one that agrees -> no change; by one that conflicts
  // (any of the three differs) -> revoked.
  CHECK(!nextRetirementStatus(rot1, r1));
  CHECK(nextRetirementStatus(rot1, parse(rawRotation(a, s, 0x02, n1, succ1))) == revoked);
  CHECK(nextRetirementStatus(rot1, parse(rawRotation(a, s, 0x01, n2, succ1))) == revoked);
  CHECK(nextRetirementStatus(rot1, parse(rawRotation(a, s, 0x01, n1, succ2))) == revoked);
  // revoked is final.
  CHECK(!nextRetirementStatus(revoked, rev));
  CHECK(!nextRetirementStatus(revoked, r1));
}

TEST("status table at a node and at a relay: every row (both suites)") {
  for (Suite s : kSuites) {
    {
      Scene sc(s);
      sc.accept(sc.revocation(), revokedStatus());  // Revocation | active
    }
    {
      Scene sc(s);
      Bytes r = sc.rotationTo(*sc.carol);
      sc.accept(r, rotatedTo(r));                   // Rotation | active
      sc.noChange(r, rotatedTo(r));                 // the same Rotation again
      sc.accept(sc.revocation(), revokedStatus());  // Revocation | rotated
      sc.noChange(sc.revocation(), revokedStatus());
      sc.noChange(r, revokedStatus());
    }
    {
      Scene sc(s);
      Bytes r1 = sc.rotationTo(*sc.carol), r2 = sc.rotationTo(*sc.dave);
      sc.accept(r1, rotatedTo(r1));
      sc.accept(r2, revokedStatus());  // Rotation | rotated by a conflicting one
      sc.noChange(sc.revocation(), revokedStatus());
    }
  }
}

// ------------------------------------------------- processing, rules 1-3

TEST("processing a Retirement message: rules 1, 2 and 3 each alone; a rejected message changes no state") {
  for (Suite s : kSuites) {
    Scene sc(s);
    Bytes rev = sc.revocation();
    // Rule 1: a signature that does not verify.
    Bytes bad = rev;
    bad.back() ^= 1;
    CHECK(ruleOf(sc.bob->processRetirement(bad)) == 1);
    // Rule 2: a valid Revocation of an identity bob never dealt with.
    Bytes other = revocationOf(identityFor("zed", s), s);
    CHECK(ruleOf(sc.bob->processRetirement(other)) == 2);
    CHECK(sc.bob->retirementCount(s) == 0);
    // Rule 3: accepted once, then no change.
    CHECK(std::holds_alternative<RetirementAccepted>(sc.bob->processRetirement(rev)));
    CHECK(ruleOf(sc.bob->processRetirement(rev)) == 3);
    // Malformed: rule 0.
    CHECK(ruleOf(sc.bob->processRetirement(ByteView(rev).first(rev.size() - 1))) == 0);
    CHECK(sc.bob->retirementCount(s) == 1);
  }
}

TEST("rule 2: each case alone makes a message concern the node") {
  for (Suite s : kSuites) {
    World w;
    const Identity z = identityFor("zed", s);
    const NodeId zid = computeNodeId(s, z.publicKey());
    const Bytes rev = revocationOf(z, s);
    auto zed = w.node("zed", {s});
    w.publish(*zed, s);
    // Nothing: rejected.
    {
      auto n = w.node("n0", {s});
      CHECK(ruleOf(n->processRetirement(rev)) == 2);
    }
    // A peer record in the table of the second identity key of the suite.
    {
      auto n = w.node("n1", {s});
      const NodeId k2 = n->addIdentityKey(s);
      w.publish(*n, k2);
      CHECK(accepted(n->receive(zed->send(ContentType::kData, dataContent("x"), w.bundleOf(*zed, s, k2)))));
      CHECK(n->peerCount(n->nodeId(s)) == 0 && n->peerCount(k2) == 1);
      CHECK(std::holds_alternative<RetirementAccepted>(n->processRetirement(rev)));
    }
    // A retirement status (rotated, then revoked).
    {
      auto n = w.node("n2", {s});
      n->makeFetch(s, zid);
      CHECK(std::holds_alternative<RetirementAccepted>(n->processRetirement(rawRotation(z, s, u8(s), NodeId{7}, {}))));
      CHECK(!n->fetchOutstanding(s, zid));
      CHECK(std::holds_alternative<RetirementAccepted>(n->processRetirement(rev)));
    }
    // An outstanding Fetch.
    {
      auto n = w.node("n3", {s});
      n->makeFetch(s, zid);
      CHECK(std::holds_alternative<RetirementAccepted>(n->processRetirement(rev)));
    }
    // A held Bundle (its Fetch ended when it was accepted).
    {
      auto n = w.node("n4", {s});
      w.bundleOf(*n, s, zid);
      CHECK(!n->fetchOutstanding(s, zid) && n->heldBundles(s, zid) == 1);
      CHECK(std::holds_alternative<RetirementAccepted>(n->processRetirement(rev)));
      CHECK(n->heldBundles(s, zid) == 0);  // discarded
    }
    // One of its own Node Identifiers: zed itself (it did not send it).
    {
      auto r = zed->processRetirement(rev);
      CHECK(std::holds_alternative<RetirementAccepted>(r) && std::get<RetirementAccepted>(r).own_key_exposed);
    }
    // The content of a Retirement Notice whose sender is N.
    {
      auto n = w.node("n5", {s});
      w.publish(*n, s);
      auto zed2 = w.node("zed", {s});  // same key as zed, fresh state
      Bytes m = zed2->send(ContentType::kRetirementNotice, rev, w.bundle(*zed2, s, *n));
      auto r = n->receive(m);
      CHECK(accepted(r) && accepted(r)->retirement && n->retirementStatus(s, zid) == revokedStatus());
      CHECK(n->lastSequence(s, zid) == 1u);  // the peer record created in the same step
      // Negative: the same message from a third party that n never dealt with is rejected (rule 2).
      auto n6 = w.node("n6", {s});
      w.publish(*n6, s);
      auto carol = w.node("carol", {s});
      CHECK(stepOf(n6->receive(carol->send(ContentType::kRetirementNotice, rev, w.bundle(*carol, s, *n6)))) == 11);
      CHECK(n6->retirementCount(s) == 0 && n6->peerCount(s) == 0);
    }
  }
}

TEST("after acceptance: every Fetch for N ends, Bundles of N are discarded and rejected, nothing is sent to N") {
  for (Suite s : kSuites) {
    Scene sc(s);
    sc.alice->addOneTimePrekeys(s, 2);
    sc.w.publish(*sc.alice, s);
    ValidBundle held = sc.w.bundle(*sc.bob, s, *sc.alice);
    Bytes later = *sc.w.relay.handle(sc.bob->makeFetch(s, sc.aliceId)).reply;
    sc.bob->makeFetch(s, sc.aliceId);
    CHECK(sc.bob->outstandingFetches(s, sc.aliceId) == 2 && sc.bob->heldBundles(s, sc.aliceId) == 1);
    Bytes r = sc.rotationTo(*sc.carol);
    CHECK(std::holds_alternative<RetirementAccepted>(sc.bob->processRetirement(r)));
    CHECK(sc.bob->outstandingFetches(s, sc.aliceId) == 0 && sc.bob->heldBundles(s, sc.aliceId) == 0);
    CHECK(std::holds_alternative<BundleRejected>(sc.bob->processBundle(later)));
    CHECK_THROWS(sc.bob->send(ContentType::kData, dataContent("x"), held));
    // A Fetch for a rotated N may be sent; its Bundle is still rejected.
    sc.bob->makeFetch(s, sc.aliceId);
    CHECK(std::get<BundleRejected>(sc.bob->processBundle(later)).reason.find("retired") != std::string::npos);
    // A Fetch for a revoked N is never sent.
    CHECK(std::holds_alternative<RetirementAccepted>(sc.bob->processRetirement(sc.revocation())));
    CHECK_THROWS(sc.bob->makeFetch(s, sc.aliceId));
  }
}

// ---------------------------------------- step 10 exception, step 11, step 12

TEST("step 10: a retired sender gets through only with a Retirement Notice for itself") {
  for (Suite s : kSuites) {
    Scene sc(s);
    Bytes r = sc.rotationTo(*sc.carol);
    CHECK(std::holds_alternative<RetirementAccepted>(sc.bob->processRetirement(r)));
    // An attacker with alice's key: Data is rejected at step 10.
    auto copy = sc.w.node("alice", {s});
    ValidBundle bb = sc.w.bundle(*copy, s, *sc.bob);
    copy->setSequence(s, 10);
    CHECK(stepOf(sc.bob->receive(copy->send(ContentType::kData, dataContent("x"), bb))) == 10);
    const PrekeyRecord spk = sc.bob->prekeyRecord(s, PrekeyKind::kSigned, sc.bob->currentSignedPrekeyId(s));
    std::uint64_t seq = 20;
    auto fromAlice = [&](const Bytes& content) { return noticeFrom(sc.aliceKey(), s, sc.bob->nodeId(s), spk, content, seq++); };
    // A notice for another node (carol's Revocation): step 10.
    CHECK(stepOf(sc.bob->receive(fromAlice(sc.carol->signRevocation(s)))) == 10);
    // A notice whose content is not a Retirement message at all: step 10.
    CHECK(stepOf(sc.bob->receive(fromAlice(dataContent("not a retirement message")))) == 10);
    // A notice for itself that does not change the status: step 11 (rule 3).
    CHECK(stepOf(sc.bob->receive(fromAlice(r))) == 11);
    // A notice for itself that changes the status: accepted, status revoked.
    auto ok = sc.bob->receive(fromAlice(sc.revocation()));
    CHECK(accepted(ok) && sc.atBob() == revokedStatus());
    // Then nothing more (revoked is final): even a notice for itself is rejected at step 11.
    CHECK(stepOf(sc.bob->receive(fromAlice(sc.revocation()))) == 11);
  }
}

TEST("Retirement Notice: accepted from N itself, from its successor key, and from a third party") {
  for (Suite s : kSuites) {
    // From alice herself, with the retired key.
    {
      Scene sc(s);
      Bytes r = sc.rotationTo(*sc.carol);
      sc.alice->retire(r);
      auto a = sc.bob->receive(sc.alice->send(ContentType::kRetirementNotice, r, sc.w.bundle(*sc.alice, s, *sc.bob)));
      CHECK(accepted(a) && accepted(a)->retirement && accepted(a)->retirement->successor_verified);
      CHECK(sc.atBob() == rotatedTo(r));
    }
    // From the successor, a second key of alice's node, which bob has never dealt with.
    {
      Scene sc(s);
      const NodeId succ = sc.alice->addIdentityKey(s);
      sc.w.publish(*sc.alice, succ);
      Bytes r = sc.alice->makeRotation(sc.aliceId, s, sc.alice->identityKey(succ),
                                       sc.alice->signSuccessorConsent(succ, s, sc.aliceId));
      sc.alice->retire(r);
      // alice's own table records her own Rotation before it is sent.
      CHECK(sc.alice->retirementStatus(s, sc.aliceId) == rotatedTo(r));
      auto a = sc.bob->receive(sc.alice->send(succ, ContentType::kRetirementNotice, r, sc.w.bundle(*sc.alice, s, *sc.bob)));
      CHECK(accepted(a) && accepted(a)->sender == succ && sc.atBob() == rotatedTo(r));
      CHECK(accepted(a)->retirement->status.new_node_id == succ && accepted(a)->retirement->successor_verified);
    }
    // From carol, forwarding alice's Revocation.
    {
      Scene sc(s);
      Bytes rev = sc.revocation();
      auto a = sc.bob->receive(sc.carol->send(ContentType::kRetirementNotice, rev, sc.w.bundle(*sc.carol, s, *sc.bob)));
      CHECK(accepted(a) && accepted(a)->sender == sc.carol->nodeId(s) && sc.atBob() == revokedStatus());
    }
  }
}

TEST("Retirement Notice rejected at step 11: other suite, not a Retirement message, not valid, unconcerned, no change") {
  for (Suite s : kSuites) {
    Scene sc(s);
    const PrekeyRecord spk = sc.bob->prekeyRecord(s, PrekeyKind::kSigned, sc.bob->currentSignedPrekeyId(s));
    Identity carolK = identityFor("carol", s);
    std::uint64_t seq = 1;
    auto notice = [&](const Bytes& content) {
      return noticeFrom(carolK, s, sc.bob->nodeId(s), spk, content, seq++);
    };
    const std::size_t peers = sc.bob->peerCount(s);
    // A Retirement message of the other suite (carried in a Sealed Message of suite s).
    CHECK(stepOf(sc.bob->receive(notice(revocationOf(identityFor("alice", otherSuite(s)), otherSuite(s))))) == 11);
    // Not a Revocation or Rotation (a Fetch, 40 bytes).
    CHECK(stepOf(sc.bob->receive(notice(encodeFetch(s, sc.aliceId)))) == 11);
    // Not valid.
    Bytes bad = sc.revocation();
    bad.back() ^= 1;
    CHECK(stepOf(sc.bob->receive(notice(bad))) == 11);
    // Does not concern bob.
    CHECK(stepOf(sc.bob->receive(notice(revocationOf(identityFor("zed", s), s)))) == 11);
    // Does not change the status.
    Bytes rev = sc.revocation();
    CHECK(accepted(sc.bob->receive(notice(rev))));
    CHECK(stepOf(sc.bob->receive(notice(rev))) == 11);
    // Every rejection left the state unchanged: one new peer record (carol), by the accepted notice.
    CHECK(sc.bob->peerCount(s) == peers + 1 && sc.bob->lastSequence(s, computeNodeId(s, carolK.publicKey())) == seq - 2);
  }
}

// ------------------------------------------------------- successor check

TEST("successor check: verified per receiver; validity and status do not depend on it") {
  const Suite s1 = Suite::kEd25519_XWing, s2 = Suite::kMlDsa65Ed25519_XWing;
  for (Suite s : kSuites) {
    const Suite o = otherSuite(s);
    Identity a = identityFor("alice", s);
    const NodeId aid = computeNodeId(s, a.publicKey());
    World w;
    auto both = w.node("both", {s1, s2}), one = w.node("one", {s});
    Relay relay_one([n = w.now] { return *n; }, SuiteSet::of(s));
    auto check = [&](const Bytes& rot, bool verified_both, bool verified_one) {
      both->makeFetch(s, aid);
      one->makeFetch(s, aid);
      auto rb = both->processRetirement(rot), ro = one->processRetirement(rot);
      auto* ab = std::get_if<RetirementAccepted>(&rb);
      auto* ao = std::get_if<RetirementAccepted>(&ro);
      CHECK(ab && ao && ab->status == ao->status && ab->status == rotatedTo(rot));
      CHECK(ab && ab->successor_verified == verified_both);
      CHECK(ao && ao->successor_verified == verified_one);
      CHECK(!relay_one.handle(rot).rejected);  // a relay does not check the successor
    };
    // Cross-suite successor: verified only where its suite is supported.
    const Bytes cross = rotationOf(a, s, identityFor("carol", o), o);
    check(cross, true, false);
    CHECK(both->verifySuccessorLater(cross) == true);
    CHECK(one->verifySuccessorLater(cross) == false);
    CHECK(!both->verifySuccessorLater(rotationOf(a, s, identityFor("dave", o), o)).has_value());  // does not agree
    // Each condition of the check, at fresh parties.
    auto fresh = [&] {
      both = w.node("both", {s1, s2});
      one = w.node("one", {s});
      relay_one = Relay([n = w.now] { return *n; }, SuiteSet::of(s));
    };
    Identity c = identityFor("carol", s);
    const NodeId cid = computeNodeId(s, c.publicKey());
    const Bytes good_succ = encodeSuccessor({c.publicKey(), c.sign(successorSignedData(u8(s), cid, s, aid))});
    fresh();
    check(rawRotation(a, s, u8(s), cid, good_succ), true, true);  // the honest one
    fresh();
    check(rawRotation(a, s, u8(s), NodeId{9}, good_succ), false, false);  // new_node_id is not NodeID(new_ik)
    fresh();
    Bytes short_succ(good_succ.begin(), good_succ.end() - 1);
    check(rawRotation(a, s, u8(s), cid, short_succ), false, false);  // length is not Nik' + Nsig'
    fresh();
    Bytes bad_sig = good_succ;
    bad_sig.back() ^= 1;
    check(rawRotation(a, s, u8(s), cid, bad_sig), false, false);  // successor signature
    fresh();
    // Consent for another predecessor.
    const Bytes other_consent =
        encodeSuccessor({c.publicKey(), c.sign(successorSignedData(u8(s), cid, s, NodeId{1}))});
    check(rawRotation(a, s, u8(s), cid, other_consent), false, false);
    fresh();
    check(rawRotation(a, s, 0x03, NodeId{3}, Bytes(16, 3)), false, false);  // unassigned new_suite: valid, never verified
    fresh();
    check(rawRotation(a, s, 0xFF, NodeId{3}, {}), false, false);  // empty successor
  }
}

TEST("Rotation validity: conditions 1-3 only; the same for every receiver") {
  for (Suite s : kSuites) {
    Identity a = identityFor("alice", s);
    const NodeId aid = computeNodeId(s, a.publicKey());
    World w;
    auto n1 = w.node("n1", {s}), n2 = w.node("n2", kSuites);
    auto both = [&](const Bytes& m) {
      n1->makeFetch(s, aid);
      n2->makeFetch(s, aid);
      auto r1 = n1->processRetirement(m), r2 = n2->processRetirement(m);
      CHECK(ruleOf(r1) == ruleOf(r2));
      return ruleOf(r1);
    };
    // Condition 1: the successor is the retired identity itself.
    CHECK(both(rawRotation(a, s, u8(s), aid, {})) == 1);
    // Condition 2: successor longer than 16384 bytes.
    CHECK(both(rawRotation(a, s, 0x07, NodeId{4}, Bytes(16385, 0))) == 1);
    // Condition 3: the signature.
    Bytes bad = rawRotation(a, s, 0x07, NodeId{4}, Bytes(8, 0));
    bad[8 + params(s).Nik + 33] ^= 1;
    CHECK(both(bad) == 1);
    // Valid: same suite with another Node Identifier; same NodeID in another suite; 16384 bytes.
    CHECK(both(rawRotation(a, s, u8(otherSuite(s)), aid, Bytes(16384, 0))) == -1);
  }
}

// --------------------------------------------- same messages, same status

TEST("same set of Retirement messages in any order, at nodes with different extra suites and at a relay: same status") {
  // Lean: T9_status_depends_on_set, T9_nodes_same_status, T9_relay_node_same_status.
  for (Suite s : kSuites) {
    Identity a = identityFor("alice", s);
    const NodeId aid = computeNodeId(s, a.publicKey());
    const Bytes rev = revocationOf(a, s);
    const Bytes r1 = rawRotation(a, s, u8(s), NodeId{1}, Bytes(4, 1));
    const Bytes r1b = rawRotation(a, s, u8(s), NodeId{1}, Bytes(4, 1));  // agrees with r1
    const Bytes r2 = rawRotation(a, s, 0x09, NodeId{2}, Bytes(4, 2));    // conflicts with r1
    const std::vector<const Bytes*> all{&rev, &r1, &r1b, &r2};
    int runs = 0;
    for (unsigned mask = 0; mask < 16; ++mask) {
      std::vector<int> idx;
      for (int i = 0; i < 4; ++i)
        if (mask & (1u << i)) idx.push_back(i);
      // Expected: the join of the claims.
      bool has_rev = mask & 1, has_r1 = mask & 6, has_r2 = mask & 8;
      RetirementStatus want = has_rev || (has_r1 && has_r2) ? revokedStatus()
                              : has_r1                       ? rotatedTo(r1)
                              : has_r2                       ? rotatedTo(r2)
                                                             : RetirementStatus{};
      do {
        Node::Options o1, o2;
        o1.suites = {s};
        o2.suites = kSuites;
        o2.identity_suites = std::vector<Suite>{otherSuite(s)};  // no key of s at all
        Node x(std::move(o1)), y(std::move(o2));
        Relay relay;
        x.makeFetch(s, aid);
        y.makeFetch(s, aid);
        for (int i : idx) {
          (void)x.processRetirement(*all[i]);
          (void)y.processRetirement(*all[i]);
          (void)relay.handle(*all[i]);
        }
        CHECK(x.retirementStatus(s, aid) == want);
        CHECK(y.retirementStatus(s, aid) == want);
        CHECK(relay.retirementStatus(s, aid) == want);
        ++runs;
      } while (std::next_permutation(idx.begin(), idx.end()));
    }
    CHECK(runs == 1 + 4 + 12 + 24 + 24);
  }
}

// ------------------------------------------------------------------- relay

TEST("relay: stores the Revocation, the Rotation, or both conflicting Rotations; answers a Fetch with them") {
  for (Suite s : kSuites) {
    Identity a = identityFor("alice", s);
    const NodeId aid = computeNodeId(s, a.publicKey());
    const Bytes rev = revocationOf(a, s);
    const Bytes r1 = rawRotation(a, s, u8(s), NodeId{1}, {}), r2 = rawRotation(a, s, u8(s), NodeId{2}, {});
    auto answer = [&](Relay& relay) {
      auto f = relay.handle(encodeFetch(s, aid));
      CHECK(!f.reply);
      return f.retirement;
    };
    {
      Relay relay;
      CHECK(relay.handle(r1).retired);
      CHECK(answer(relay) == std::vector<Bytes>{r1});
      CHECK(relay.handle(rev).retired);  // Revocation after a Rotation
      CHECK(answer(relay) == std::vector<Bytes>{rev});
    }
    {
      Relay relay;
      CHECK(relay.handle(r1).retired && relay.handle(r2).retired);
      CHECK(answer(relay) == (std::vector<Bytes>{r1, r2}));
      // A Revocation after two conflicting Rotations does not change the status: rejected.
      auto rr = relay.handle(rev);
      CHECK(rr.rejected && !rr.retired);
      CHECK(answer(relay) == (std::vector<Bytes>{r1, r2}));
      // A node that receives both, in either order, ends revoked.
      for (bool swap : {false, true}) {
        World w;
        auto n = w.node("n", {s});
        n->makeFetch(s, aid);
        auto msgs = answer(relay);
        if (swap) std::swap(msgs[0], msgs[1]);
        for (const Bytes& m : msgs) CHECK(std::holds_alternative<RetirementAccepted>(n->receive(m)));
        CHECK(n->retirementStatus(s, aid) == revokedStatus());
      }
    }
    {
      Relay relay;
      CHECK(relay.handle(rev).retired);
      CHECK(answer(relay) == std::vector<Bytes>{rev});
      CHECK(relay.handle(r1).rejected);
    }
  }
}

TEST("relay: a Retirement message deletes the Prekey Records; Publish for a retired N is rejected; Sealed Messages") {
  for (Suite s : kSuites) {
    Scene sc(s);
    sc.alice->addOneTimePrekeys(s, 2);
    Bytes pub = sc.alice->makePublish(s).front();
    sc.w.publish(*sc.alice, s);
    CHECK(sc.w.relay.storedPrekeyRecords(s, sc.aliceId) == 3);
    // A Sealed Message to alice stored while offline, and one in transit.
    ValidBundle b = sc.w.bundle(*sc.bob, s, *sc.alice);
    Bytes stored = sc.bob->send(ContentType::kData, dataContent("1"), b);
    Bytes transit = sc.bob->send(ContentType::kData, dataContent("2"), b);
    CHECK(!sc.w.relay.handle(stored).rejected && sc.w.relay.storedMessages(sc.aliceId) == 1);
    Bytes r = sc.rotationTo(*sc.carol);
    CHECK(sc.w.relay.handle(r).retired);
    CHECK(sc.w.relay.storedPrekeyRecords(s, sc.aliceId) == 0);
    CHECK(sc.w.relay.handle(pub).rejected);
    // Rotated: Sealed Messages are still forwarded and stored.
    CHECK(!sc.w.relay.handle(transit).rejected && sc.w.relay.storedMessages(sc.aliceId) == 2);
    // Revoked: rejected, and the stored ones are deleted.
    CHECK(sc.w.relay.handle(sc.revocation()).retired);
    CHECK(sc.w.relay.handle(transit).rejected && sc.w.relay.storedMessages(sc.aliceId) == 0);
  }
}

// ---------------------------------------------------------- owner rules

TEST("owner: a Retirement message is applied to the suite state before it is sent, and a copy is kept") {
  for (Suite s : kSuites) {
    Scene sc(s);
    // alice has a Fetch and a Bundle for her own Node Identifier.
    sc.w.bundleOf(*sc.alice, s, sc.aliceId);
    sc.alice->makeFetch(s, sc.aliceId);
    CHECK(sc.alice->heldBundles(s, sc.aliceId) == 1 && sc.alice->fetchOutstanding(s, sc.aliceId));
    Bytes r = sc.rotationTo(*sc.carol);
    CHECK(!sc.alice->isRetiredKey(sc.aliceId));  // signing does not retire
    sc.alice->retire(r);
    CHECK(sc.alice->retirementStatus(s, sc.aliceId) == rotatedTo(r));
    CHECK(sc.alice->heldBundles(s, sc.aliceId) == 0 && !sc.alice->fetchOutstanding(s, sc.aliceId));
    const OwnRetirement& own = sc.alice->ownRetirement(sc.aliceId);
    CHECK(own.retired && !own.exposed && !own.revoked && own.first_rotation == r && own.sent == std::vector<Bytes>{r});
    // Its own message, fetched back from a relay, is not news (rule 3): never "exposed".
    sc.w.relay.handle(r);
    auto f = sc.w.relay.handle(sc.alice->makeFetch(s, sc.aliceId));
    CHECK(f.retirement.size() == 1 && stepOf(sc.alice->receive(f.retirement[0])) == 2);
    CHECK(!sc.alice->ownRetirement(sc.aliceId).exposed);
  }
}

TEST("owner: after a Retirement message, no Prekey Record, successor consent, Rotation, publish or other Inner Message") {
  for (Suite s : kSuites) {
    Scene sc(s);
    ValidBundle b = sc.w.bundle(*sc.alice, s, *sc.bob);
    const std::uint64_t seq_before = sc.alice->sequence(s);
    // Before: all allowed.
    sc.alice->addOneTimePrekeys(s, 1);
    Bytes consent = sc.alice->signSuccessorConsent(sc.aliceId, s, NodeId{5});
    CHECK(!consent.empty());
    Bytes r = sc.rotationTo(*sc.carol);
    sc.alice->retire(r);
    CHECK_THROWS(sc.alice->rotateSignedPrekey(s));
    CHECK_THROWS(sc.alice->addOneTimePrekeys(s, 1));
    CHECK_THROWS(sc.alice->makePublish(s));
    CHECK_THROWS(sc.alice->signSuccessorConsent(sc.aliceId, s, NodeId{5}));
    CHECK_THROWS(sc.rotationTo(*sc.carol));  // not even the same successor again
    CHECK_THROWS(sc.alice->send(ContentType::kData, dataContent("x"), b));
    CHECK_THROWS(sc.alice->send(ContentType::kRetirementNotice, sc.carol->signRevocation(s), b));  // not for itself
    CHECK(sc.alice->sequence(s) == seq_before);
    // A Retirement Notice that carries its own Retirement message is allowed.
    CHECK(accepted(sc.bob->receive(sc.alice->send(ContentType::kRetirementNotice, r, b))));
    // A Revocation can still be signed and sent.
    Bytes rev = sc.revocation();
    CHECK(accepted(sc.bob->receive(sc.alice->send(ContentType::kRetirementNotice, rev, b))));
    CHECK(sc.alice->ownRetirement(s).revoked && sc.atBob() == revokedStatus());
  }
}

TEST("owner: only the first Rotation it signed and sent, never after a Revocation, never one it did not sign") {
  for (Suite s : kSuites) {
    // Two Rotations signed before any retirement: only the first sent may be sent (again).
    {
      Scene sc(s);
      Bytes r1 = sc.rotationTo(*sc.carol), r2 = sc.rotationTo(*sc.dave);
      sc.alice->retire(r1);
      sc.alice->retire(r1);  // the kept copy again
      CHECK_THROWS(sc.alice->retire(r2));
      CHECK(sc.alice->ownRetirement(s).sent.size() == 1);
      sc.alice->retire(sc.revocation());
      CHECK_THROWS(sc.alice->retire(r1));  // never after a Revocation it sent
      CHECK(sc.alice->retirementStatus(s, sc.aliceId) == revokedStatus());
    }
    // A Rotation it did not sign (a copy of its key signed it): never sent.
    {
      Scene sc(s);
      CHECK_THROWS(sc.alice->retire(sc.foreignRotationTo("eve")));
      CHECK(!sc.alice->isRetiredKey(sc.aliceId));
      // A Revocation signed elsewhere with its key is a Revocation of its key: allowed.
      sc.alice->retire(revocationOf(sc.aliceKey(), s));
      CHECK(sc.alice->ownRetirement(s).revoked);
    }
    // After a Revocation sent, a Rotation signed before is not sent.
    {
      Scene sc(s);
      Bytes r = sc.rotationTo(*sc.carol);
      sc.alice->retire(sc.revocation());
      CHECK_THROWS(sc.alice->retire(r));
    }
    // After a Revocation accepted (not sent by it), no Rotation either.
    {
      Scene sc(s);
      Bytes r = sc.rotationTo(*sc.carol);
      auto acc = sc.alice->processRetirement(revocationOf(sc.aliceKey(), s));
      CHECK(std::holds_alternative<RetirementAccepted>(acc) && std::get<RetirementAccepted>(acc).own_key_exposed);
      CHECK(sc.alice->ownRetirement(s).exposed && sc.alice->ownRetirement(s).revoked);
      CHECK_THROWS(sc.alice->retire(r));
      CHECK(!sc.alice->exposureResponse(sc.aliceId));  // revoked: nothing more is needed
    }
  }
}

TEST("owner: the identity private key and every prekey private key are deleted within 30 days") {
  for (Suite s : kSuites) {
    Scene sc(s);
    sc.alice->addOneTimePrekeys(s, 1);
    sc.alice->retire(sc.rotationTo(*sc.carol));
    // After a Rotation the keys stay until their own deadlines: it still receives.
    *sc.w.now += 28 * 86400;
    sc.alice->expirePrekeys();
    CHECK(sc.alice->holdsIdentityPrivateKey(s) && sc.alice->oneTimePrekeyCount(s) == 1);
    *sc.w.now += 2 * 86400 - 1;
    sc.alice->expirePrekeys();
    // Expired (not_after at 29 days); deleted two days later at the latest,
    // here by the 30-day rule below.
    CHECK(sc.alice->holdsIdentityPrivateKey(s) && sc.alice->oneTimePrekeyCount(s) == 1);
    CHECK(sc.alice->signedPrekeyCount(sc.aliceId) == 1);
    *sc.w.now += 1;
    sc.alice->expirePrekeys();
    CHECK(!sc.alice->holdsIdentityPrivateKey(s) && sc.alice->oneTimePrekeyCount(s) == 0);
    CHECK(sc.alice->signedPrekeyCount(sc.aliceId) == 0);
    CHECK_THROWS(sc.alice->signRevocation(s));
    // On request, after a Revocation: at once, prekeys included.
    Scene sc2(s);
    sc2.alice->addOneTimePrekeys(s, 1);
    sc2.alice->retire(sc2.revocation());
    sc2.alice->deletePrivateKeys(s);
    CHECK(!sc2.alice->holdsIdentityPrivateKey(s) && sc2.alice->oneTimePrekeyCount(s) == 0);
    CHECK(sc2.alice->signedPrekeyCount(sc2.aliceId) == 0);
    // Not before a retirement.
    CHECK_THROWS(sc2.bob->deletePrivateKeys(s));
  }
}

TEST("owner: a Revocation signed in advance; it does not retire; it works after the private key is gone") {
  for (Suite s : kSuites) {
    Scene sc(s);
    Bytes pre = sc.alice->presignRevocation(sc.aliceId);
    CHECK(!sc.alice->isRetiredKey(sc.aliceId) && sc.alice->retirementStatus(s, sc.aliceId) == RetirementStatus{});
    // The Node object that held the key is gone: a new one, without the key,
    // holds the Revocation; any holder can send it.
    sc.accept(pre, revokedStatus());
    auto lost = sc.w.node("lost", {s});
    CHECK_THROWS(lost->holdPresignedRevocation(lost->nodeId(s), pre));  // not its key
    CHECK_THROWS(sc.alice->holdPresignedRevocation(sc.aliceId, sc.carol->signRevocation(s)));
    Bytes bad = pre;
    bad.back() ^= 1;
    CHECK_THROWS(sc.alice->holdPresignedRevocation(sc.aliceId, bad));
  }
}

TEST("exposure: a foreign Rotation for an own key; the response is a Revocation, signed now or in advance, else the kept Rotation") {
  for (Suite s : kSuites) {
    // Holds the key: a new Revocation.
    {
      Scene sc(s);
      Bytes foreign = sc.foreignRotationTo("eve");
      auto r = sc.alice->processRetirement(foreign);
      CHECK(std::holds_alternative<RetirementAccepted>(r) && std::get<RetirementAccepted>(r).own_key_exposed);
      CHECK(sc.alice->ownRetirement(s).exposed && sc.alice->ownRetirement(s).accepted == std::vector<Bytes>{foreign});
      CHECK_THROWS(sc.rotationTo(*sc.carol));  // exposed: no Rotation is signed
      auto resp = sc.alice->exposureResponse(sc.aliceId);
      CHECK(resp && (*resp)[1] == 0x05 && sc.alice->retirementStatus(s, sc.aliceId) == revokedStatus());
      // bob had the foreign succession; the response revokes alice there.
      sc.accept(foreign, rotatedTo(foreign));
      sc.accept(*resp, revokedStatus());
    }
    // Key deleted, a Revocation held from earlier.
    {
      Scene sc(s);
      Bytes pre = sc.alice->presignRevocation(sc.aliceId);
      sc.alice->retire(sc.rotationTo(*sc.carol));
      sc.alice->deletePrivateKeys(s);
      CHECK(std::holds_alternative<RetirementAccepted>(sc.alice->processRetirement(sc.foreignRotationTo("eve"))));
      CHECK(sc.alice->exposureResponse(sc.aliceId) == pre);
    }
    // Key deleted, nothing pre-signed, own Rotation sent: the kept copy, which conflicts.
    {
      Scene sc(s);
      Bytes mine = sc.rotationTo(*sc.carol);
      sc.alice->retire(mine);
      sc.alice->deletePrivateKeys(s);
      Bytes foreign = sc.foreignRotationTo("eve");
      CHECK(std::holds_alternative<RetirementAccepted>(sc.alice->processRetirement(foreign)));
      auto resp = sc.alice->exposureResponse(sc.aliceId);
      CHECK(resp == mine);  // never the foreign one
      // At bob, who had the foreign succession: revoked. At a party that had nothing: alice's own succession.
      sc.accept(foreign, rotatedTo(foreign));
      sc.accept(*resp, revokedStatus());
      auto fresh = sc.w.node("fresh", {s});
      fresh->makeFetch(s, sc.aliceId);
      CHECK(std::holds_alternative<RetirementAccepted>(fresh->processRetirement(*resp)));
      CHECK(fresh->retirementStatus(s, sc.aliceId) == rotatedTo(mine));
    }
    // No means (key deleted 30 days after the exposure, nothing pre-signed,
    // no Rotation of its own): nothing to send.
    {
      Scene sc(s);
      CHECK(std::holds_alternative<RetirementAccepted>(sc.alice->processRetirement(sc.foreignRotationTo("eve"))));
      *sc.w.now += 30 * 86400;
      sc.alice->expirePrekeys();
      CHECK(!sc.alice->holdsIdentityPrivateKey(s));
      CHECK(!sc.alice->exposureResponse(sc.aliceId));
    }
  }
}

TEST("Lean T10_own_message_never_news: an own Rotation is never accepted as news through another key of the suite") {
  for (Suite s : kSuites) {
    World w;
    auto node = w.node("alice", {s}), bob = w.node("bob", {s});
    const NodeId x = node->nodeId(s), y = node->addIdentityKey(s);
    w.publish(*node, y);
    Bytes r = node->makeRotation(x, s, node->identityKey(y), node->signSuccessorConsent(y, s, x));
    node->retire(r);
    // As a message of type 0x06.
    CHECK(ruleOf(node->processRetirement(r)) == 3);
    // In a Retirement Notice to key y, from bob.
    Bytes n = bob->send(ContentType::kRetirementNotice, r, w.bundleOf(*bob, s, y));
    CHECK(stepOf(node->receive(n)) == 11);
    CHECK(!node->ownRetirement(x).exposed && !node->ownRetirement(y).retired);
    // y can carry x's kept Rotation in its own notices (the copy, not a new
    // one), to a peer that deals with x.
    w.publish(*bob, s);
    bob->makeFetch(s, x);
    auto a = bob->receive(node->send(y, ContentType::kRetirementNotice, r, w.bundle(*node, s, *bob)));
    CHECK(accepted(a) && accepted(a)->sender == y);
  }
}

TEST("Lean T10_foreign_rotation_exposes_only_retired_key: a conflicting foreign Rotation exposes only that key") {
  for (Suite s : kSuites) {
    World w;
    auto node = w.node("alice", {s});
    const NodeId x = node->nodeId(s), y = node->addIdentityKey(s);
    Bytes r1 = node->makeRotation(x, s, node->identityKey(y), node->signSuccessorConsent(y, s, x));
    node->retire(r1);
    Bytes r2 = rotationOf(identityFor("alice", s), s, identityFor("eve", s), s);
    auto res = node->processRetirement(r2);
    CHECK(std::holds_alternative<RetirementAccepted>(res));
    CHECK(node->retirementStatus(s, x) == revokedStatus());
    CHECK(node->ownRetirement(x).exposed && node->ownRetirement(x).accepted == std::vector<Bytes>{r2});
    CHECK(!node->ownRetirement(y).exposed && !node->ownRetirement(y).retired);
    // y keeps working.
    CHECK(node->addOneTimePrekeys(y, 1).size() == 1 && node->makePublish(y).size() == 1);
    // Also after x's state was deleted down to its remnant.
    auto n2 = w.node("alice", {s});
    const NodeId x2 = n2->nodeId(s), y2 = n2->addIdentityKey(s);
    n2->retire(n2->makeRotation(x2, s, n2->identityKey(y2), n2->signSuccessorConsent(y2, s, x2)));
    CHECK_THROWS(n2->forgetKey(x2));  // private keys not yet deleted
    *w.now += 30 * 86400;
    n2->expirePrekeys();
    n2->forgetKey(x2);
    CHECK(n2->keyForgotten(x2) && n2->isOwnNodeId(s, x2));
    CHECK(std::holds_alternative<RetirementAccepted>(n2->processRetirement(r2)));
    CHECK(n2->ownRetirement(x2).exposed && !n2->ownRetirement(y2).exposed);
    // A forgotten key receives nothing (step 5: no prekey).
    CHECK_THROWS(n2->forgetKey(y2));  // not retired
  }
}

TEST("Lean T10_own_rotation_signed: no Rotation that the node did not sign is ever emitted, through any key") {
  for (Suite s : kSuites) {
    World w;
    auto node = w.node("alice", {s}), bob = w.node("bob", {s});
    const NodeId x = node->nodeId(s), y = node->addIdentityKey(s);
    w.publish(*bob, s);
    ValidBundle bb = w.bundle(*node, s, *bob);
    const Bytes foreign = rotationOf(identityFor("alice", s), s, identityFor("eve", s), s);
    // Before anything: neither as itself nor in a notice of x or y.
    CHECK_THROWS(node->retire(foreign));
    CHECK_THROWS(node->send(x, ContentType::kRetirementNotice, foreign, bb));
    CHECK_THROWS(node->send(y, ContentType::kRetirementNotice, foreign, bb));
    // After it was accepted (x exposed): still never; exposureResponse sends a Revocation.
    CHECK(std::holds_alternative<RetirementAccepted>(node->processRetirement(foreign)));
    CHECK_THROWS(node->retire(foreign));
    CHECK_THROWS(node->send(y, ContentType::kRetirementNotice, foreign, bb));
    auto resp = node->exposureResponse(x);
    CHECK(resp && *resp != foreign && (*resp)[1] == 0x05);
    // The Revocation may be forwarded by y, and the accepted foreign one may not.
    bob->makeFetch(s, x);
    CHECK(accepted(bob->receive(node->send(y, ContentType::kRetirementNotice, *resp, bb))));
    CHECK(node->ownRetirement(x).sent == std::vector<Bytes>{*resp});
    CHECK(bob->sequence(s) == 0 && node->sequence(x) == 0 && node->sequence(y) == 1);
  }
}

TEST("a retired identity sends no answer; it still receives after a Rotation") {
  for (Suite s : kSuites) {
    Scene sc(s);
    sc.bob->retire(sc.bob->makeRotation(sc.bob->nodeId(s), s, sc.carol->identityKey(s),
                                        sc.carol->signSuccessorConsent(sc.carol->nodeId(s), s, sc.bob->nodeId(s))));
    auto r = sc.bob->receive(sc.alice->send(ContentType::kData, dataContent("x"), sc.w.bundle(*sc.alice, s, *sc.bob)));
    CHECK(accepted(r));
    if (auto* a = accepted(r))
      CHECK_THROWS(sc.bob->answer(*a, ContentType::kAck, encodeAck(AckContent{a->sequence, {}, 0}), sc.w.bundle(*sc.bob, s, *sc.alice)));
  }
}

TEST_MAIN()
