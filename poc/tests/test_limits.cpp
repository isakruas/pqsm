// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Relay limits (Security Considerations: "Relays SHOULD limit the storage
// and the rate they grant to each network source and to each Node
// Identifier"), one test per limit, and the configurable peer-record
// creation limit of step 11 on nodes. Retirement statuses are never
// deleted and a Retirement message is never refused for a storage limit.
#include "fixture.hpp"

using namespace pqsm;
using namespace fx;

namespace {
const Suite S = Suite::kEd25519_XWing;

struct LimitWorld {
  World w;
  RelayLimits L;
  std::unique_ptr<Relay> relay;
  void make() { relay = std::make_unique<Relay>([n = w.now] { return *n; }, SuiteSet::all(), RelayOptions{L, {}, 0}); }
  // A Sealed Message from a fresh sender to `to` (published at the relay).
  Bytes sealedTo(Node& to, const std::string& sender, std::size_t payload = 10) {
    auto a = w.node(sender, {S});
    auto r = relay->handle(a->makeFetch(S, to.nodeId(S)), Transport::kStream, "fetcher-" + sender);
    if (!r.reply) throw std::runtime_error("no bundle: " + r.reason);
    auto vb = std::get<ValidBundle>(a->processBundle(*r.reply));
    DataContent d;
    d.payload.assign(payload, 1);
    return a->send(ContentType::kData, encodeData(d), vb);
  }
  void publish(Node& n, const std::string& source = "pub") {
    for (const Bytes& m : n.makePublish(S)) relay->handle(m, Transport::kStream, source);
  }
};
}  // namespace

TEST("limit: messages per minute per network source") {
  LimitWorld lw;
  lw.L.source_messages_per_minute = 3;
  lw.make();
  int ok = 0;
  for (int i = 0; i < 5; ++i) ok += lw.relay->handle(encodeFetch(S, NodeId{1}), Transport::kStream, "1.2.3.4").reason.find("rate limit") == std::string::npos;
  CHECK(ok == 3);
  // Another source is not affected; after a minute the source may send again.
  CHECK(lw.relay->handle(encodeFetch(S, NodeId{1}), Transport::kStream, "5.6.7.8").reason.find("rate limit") == std::string::npos);
  *lw.w.now += 60;
  CHECK(lw.relay->handle(encodeFetch(S, NodeId{1}), Transport::kStream, "1.2.3.4").reason.find("rate limit") == std::string::npos);
}

TEST("limit: bytes per minute per network source") {
  LimitWorld lw;
  lw.L.source_bytes_per_minute = 100;
  lw.make();
  const Bytes f = encodeFetch(S, NodeId{1});  // 40 bytes
  CHECK(lw.relay->handle(f, Transport::kStream, "src").reason.find("rate limit") == std::string::npos);
  CHECK(lw.relay->handle(f, Transport::kStream, "src").reason.find("rate limit") == std::string::npos);
  CHECK(lw.relay->handle(f, Transport::kStream, "src").reason.find("rate limit") != std::string::npos);
}

TEST("limit: Publish, Fetch and Sealed Message rates per Node Identifier") {
  LimitWorld lw;
  lw.L.node_publish_per_minute = 2;
  lw.L.node_fetch_per_minute = 3;
  lw.L.node_sealed_per_minute = 2;
  lw.make();
  auto bob = lw.w.node("bob", {S});
  bob->addOneTimePrekeys(S, 5);
  int pub_ok = 0;
  for (int i = 0; i < 3; ++i)
    for (const Bytes& m : bob->makePublish(S)) pub_ok += !lw.relay->handle(m, Transport::kStream, "s" + std::to_string(i)).rejected;
  CHECK(pub_ok == 2);
  int fetch_ok = 0;
  for (int i = 0; i < 5; ++i) fetch_ok += lw.relay->handle(encodeFetch(S, bob->nodeId(S)), Transport::kStream, "f" + std::to_string(i)).reply.has_value();
  CHECK(fetch_ok == 3);
  *lw.w.now += 60;
  int sealed_ok = 0;
  std::vector<Bytes> msgs;
  for (int i = 0; i < 3; ++i) msgs.push_back(lw.sealedTo(*bob, "sender" + std::to_string(i)));
  for (const Bytes& m : msgs) sealed_ok += !lw.relay->handle(m, Transport::kStream, "x").rejected;
  CHECK(sealed_ok == 2);
}

TEST("limit: one-time prekeys stored per Node Identifier") {
  LimitWorld lw;
  lw.L.node_max_one_time_prekeys = 4;
  lw.make();
  auto bob = lw.w.node("bob", {S});
  bob->addOneTimePrekeys(S, 10);
  lw.publish(*bob);
  CHECK(lw.relay->storedOneTimePrekeys(S, bob->nodeId(S)) == 4);
}

TEST("limit: messages and bytes stored per Node Identifier") {
  {
    LimitWorld lw;
    lw.L.node_max_messages = 2;
    lw.make();
    auto bob = lw.w.node("bob", {S});
    bob->addOneTimePrekeys(S, 5);
    lw.publish(*bob);
    int ok = 0;
    for (int i = 0; i < 4; ++i) ok += !lw.relay->handle(lw.sealedTo(*bob, "a" + std::to_string(i))).rejected;
    CHECK(ok == 2);
  }
  {
    LimitWorld lw;
    lw.L.node_max_message_bytes = 3000;
    lw.make();
    auto bob = lw.w.node("bob", {S});
    lw.publish(*bob);
    CHECK(!lw.relay->handle(lw.sealedTo(*bob, "a", 1000)).rejected);
    const auto r = lw.relay->handle(lw.sealedTo(*bob, "b", 1000));
    CHECK(r.rejected && r.reason.find("bytes stored for this Node Identifier") != std::string::npos);
  }
}

TEST("limit: Node Identifiers and stored bytes per network source; total stored bytes") {
  {
    LimitWorld lw;
    lw.L.source_max_nodes = 2;
    lw.make();
    int ok = 0;
    for (const char* n : {"n1", "n2", "n3"}) {
      auto x = lw.w.node(n, {S});
      for (const Bytes& m : x->makePublish(S)) ok += !lw.relay->handle(m, Transport::kStream, "one-source").rejected;
    }
    CHECK(ok == 2);
  }
  {
    LimitWorld lw;
    lw.L.source_max_message_bytes = 3000;
    lw.make();
    auto bob = lw.w.node("bob", {S});
    lw.publish(*bob);
    CHECK(!lw.relay->handle(lw.sealedTo(*bob, "a", 1000), Transport::kStream, "src").rejected);
    const auto r = lw.relay->handle(lw.sealedTo(*bob, "b", 1000), Transport::kStream, "src");
    CHECK(r.rejected && r.reason.find("network source") != std::string::npos);
    CHECK(!lw.relay->handle(lw.sealedTo(*bob, "c", 1000), Transport::kStream, "other").rejected);
  }
  {
    LimitWorld lw;
    lw.L.total_max_message_bytes = 3000;
    lw.make();
    auto bob = lw.w.node("bob", {S}), carol = lw.w.node("carol", {S});
    lw.publish(*bob);
    lw.publish(*carol);
    CHECK(!lw.relay->handle(lw.sealedTo(*bob, "a", 1000), Transport::kStream, "s1").rejected);
    const auto r = lw.relay->handle(lw.sealedTo(*carol, "b", 1000), Transport::kStream, "s2");
    CHECK(r.rejected && r.reason.find("in total") != std::string::npos);
  }
}

TEST("limit: retrieval challenges per network source") {
  LimitWorld lw;
  lw.L.source_challenges_per_minute = 2;
  lw.make();
  int challenges = 0, closed = 0;
  for (int i = 0; i < 4; ++i) {
    RelaySession s;  // a new connection each time, same network source
    s.source = "src";
    auto out = lw.relay->handleRetrieval(s, encodeRetrieveRequest(S, NodeId{static_cast<std::uint8_t>(i + 1)}));
    challenges += out.frames.size() == 1 && out.frames[0][1] == static_cast<std::uint8_t>(MsgType::kChallenge);
    closed += out.close;
  }
  CHECK(challenges == 2 && closed == 2);
}

TEST("limit: a Retirement message is never refused for a storage limit; statuses are never deleted") {
  LimitWorld lw;
  lw.L.total_max_message_bytes = 1;
  lw.L.source_max_nodes = 1;
  lw.L.node_max_one_time_prekeys = 1;
  lw.make();
  auto a = lw.w.node("a", {S}), b = lw.w.node("b", {S});
  lw.publish(*a, "src");
  CHECK(!lw.relay->handle(a->signRevocation(S), Transport::kStream, "src").rejected);
  CHECK(!lw.relay->handle(b->signRevocation(S), Transport::kStream, "src").rejected);
  *lw.w.now += 400 * 86400;
  lw.relay->tick();
  CHECK(lw.relay->retirementStatus(S, a->nodeId(S)).state == RetirementState::kRevoked);
  CHECK(lw.relay->retirementStatus(S, b->nodeId(S)).state == RetirementState::kRevoked);
}

TEST("node: step 11 peer-record creation limit (max_new_peers per new_peer_window) is configurable") {
  World w;
  Node::Options o;
  o.suites = {S};
  o.clock = [n = w.now] { return *n; };
  o.max_new_peers = 2;
  o.new_peer_window = 600;
  auto bob = std::make_unique<Node>(o);
  bob->addOneTimePrekeys(S, 10);
  w.publish(*bob, S);
  int accepted_n = 0, refused = 0;
  for (int i = 0; i < 4; ++i) {
    auto s = w.node("sender" + std::to_string(i), {S});
    auto r = bob->receive(s->send(ContentType::kData, dataContent("x"), w.bundle(*s, S, *bob)));
    if (accepted(r)) ++accepted_n;
    else if (stepOf(r) == 11) ++refused;
  }
  CHECK(accepted_n == 2 && refused == 2);
  *w.now += 600;
  auto late = w.node("late", {S});
  CHECK(accepted(bob->receive(late->send(ContentType::kData, dataContent("x"), w.bundle(*late, S, *bob)))));
}

TEST_MAIN()
