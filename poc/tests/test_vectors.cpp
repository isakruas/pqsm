// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Test vectors: regeneration is byte-for-byte reproducible, matches the
// committed poc/test-vectors.json, and every message is accepted by its
// recipient (generate() throws otherwise).
#include <cstdlib>
#include <fstream>
#include <sstream>

#include "harness.hpp"
#include "vectors.hpp"

using namespace pqsm;

TEST("vectors reproduce identically and are accepted") {
  std::vector<vectors::SuiteVectors> v1;
  std::string a = vectors::generate(&v1);
  std::string b = vectors::generate();
  CHECK(a == b);
  CHECK(v1.size() == 2);
  const char* path = std::getenv("PQSM_VECTORS_FILE");
  CHECK(path != nullptr);
  if (!path) return;
  std::ifstream f(path, std::ios::binary);
  CHECK_MSG(f.good(), std::string("missing ") + path);
  std::stringstream ss;
  ss << f.rdbuf();
  CHECK_MSG(ss.str() == a, "test-vectors.json differs from the generator output");
}

TEST("vector messages are accepted by a freshly reconstructed recipient") {
  std::vector<vectors::SuiteVectors> vs;
  vectors::generate(&vs);
  for (const auto& v : vs) {
    auto bob = vectors::vectorBob({v.suite});
    CHECK(std::holds_alternative<Accepted>(bob->receive(v.sealed_data)));
    CHECK(std::holds_alternative<Accepted>(bob->receive(v.sealed_request)));
    auto alice = vectors::deterministicNode("alice", {v.suite});
    auto r = alice->receive(v.sealed_ack);
    CHECK(std::holds_alternative<Accepted>(r));
    CHECK(std::get<Rejected>(bob->receive(v.sealed_data)).step == 5);  // replay after deletion
    // Retirement of alice: the Rotation in a Retirement Notice from alice,
    // then her Revocation in a Retirement Notice from carol.
    const NodeId aliceId = alice->nodeId(v.suite);
    auto carol = vectors::deterministicNode("carol", {v.suite});
    auto n1 = bob->receive(v.sealed_notice_rotation);
    auto* a1 = std::get_if<Accepted>(&n1);
    CHECK(a1 && a1->content == v.rotation && a1->retirement);
    CHECK(bob->retirementStatus(v.suite, aliceId) == rotatedStatus(decodeRotationBody(params(v.suite), ByteView(v.rotation).subspan(8))));
    auto n2 = bob->receive(v.sealed_notice_revocation);
    auto* a2 = std::get_if<Accepted>(&n2);
    CHECK(a2 && a2->content == v.revocation && a2->sender == carol->nodeId(v.suite) && a2->retirement);
    CHECK(bob->retirementStatus(v.suite, aliceId) == revokedStatus());
  }
}

TEST("vector Retirement messages are valid, and accepted by a relay and by a node that fetches") {
  std::vector<vectors::SuiteVectors> vs;
  vectors::generate(&vs);
  for (const auto& v : vs) {
    for (const Bytes* m : {&v.revocation, &v.rotation, &v.rotation_cross_suite}) {
      RetirementMessage rm = decodeRetirement(*m, SuiteSet::all());
      CHECK(rm.suite == v.suite && !retirementError(rm));
      CHECK(encodeRetirement(rm) == *m);
    }
    const RetirementMessage cross = decodeRetirement(v.rotation_cross_suite, SuiteSet::all());
    CHECK(cross.rotation() && cross.rotation()->new_suite != u8(v.suite));
    const NodeId aliceId = cross.nodeId();
    // Rotation, then the Rotation to another successor: revoked, with both as evidence.
    Relay relay([] { return vectors::kNow; });
    CHECK(relay.handle(v.publish_alice).published.has_value());
    CHECK(relay.handle(v.rotation).retired.has_value());
    CHECK(relay.handle(v.rotation_cross_suite).retired.has_value());
    CHECK(relay.handle(v.revocation).rejected);  // already revoked
    CHECK(relay.handle(v.publish_alice).rejected);
    auto dave = vectors::deterministicNode("erin", {Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing});
    auto f = relay.handle(dave->makeFetch(v.suite, aliceId));
    CHECK(!f.reply && f.retirement.size() == 2);
    for (const Bytes& m : f.retirement) CHECK(std::holds_alternative<RetirementAccepted>(dave->receive(m)));
    CHECK(dave->retirementStatus(v.suite, aliceId) == revokedStatus());
  }
}

TEST_MAIN()
