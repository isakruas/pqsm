// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Timers with an injected clock: the library exposes the next deadline and
// a tick (Node, Agent, Relay); prekey expiry, the signed prekey replaced
// every 7 days, the scheduled Rotation every 90 days with the successor's
// prekeys published first, retired keys' private keys deleted, relay
// expiry of prekeys, messages and challenges.
#include "agent_fixture.hpp"

using namespace pqsm;
using namespace fx;

namespace {
const Suite S = Suite::kEd25519_XWing;
constexpr std::uint64_t kDay = 86400;
}  // namespace

TEST("node: nextDeadline is the earliest prekey expiry; tick deletes what is due") {
  World w;
  auto bob = w.node("bob", {S});
  bob->addOneTimePrekeys(S, 2);
  const auto d = bob->nextDeadline();
  CHECK(d.has_value());
  CHECK(*d > *w.now && *d <= *w.now + 31 * kDay);  // one-time: not_after (29 days) + 2 days
  *w.now = *d - 1;
  CHECK(!bob->tick() || bob->oneTimePrekeyCount(S) == 2);
  const std::size_t before = bob->oneTimePrekeyCount(S) + bob->signedPrekeyCount(bob->nodeId(S));
  *w.now = *d;
  bob->tick();
  CHECK(bob->oneTimePrekeyCount(S) + bob->signedPrekeyCount(bob->nodeId(S)) < before ||
        bob->nextDeadline().value_or(0) > *d);
  // Far in the future: every prekey private key is gone.
  *w.now += 60 * kDay;
  bob->tick();
  CHECK(bob->oneTimePrekeyCount(S) == 0);
}

TEST("agent: the signed prekey is replaced every signed_prekey_interval (7 days) and published") {
  AgentNet net;
  net.add("alice");
  net.connect("alice");
  net.pump();
  const NodeId a = net.id("alice");
  const std::uint32_t sp0 = net["alice"].node().currentSignedPrekeyId(a);
  const auto d = net["alice"].nextDeadline();
  CHECK(d.has_value() && *d <= *net.now + 7 * kDay);
  net.advance(7 * kDay - 10);
  CHECK(net["alice"].node().currentSignedPrekeyId(a) == sp0);
  net.advance(10);
  const std::uint32_t sp1 = net["alice"].node().currentSignedPrekeyId(a);
  CHECK(sp1 != sp0);
  // The relay serves the new signed prekey.
  auto f = net.relay.handle(encodeFetch(S, a));
  CHECK(f.reply.has_value());
  CHECK(f.reply && decodeBundleBody(params(S), ByteView(*f.reply).subspan(8)).signed_prekey.prekey_id == sp1);
  // Two more weeks: replaced each week, never older than 7 days.
  for (int i = 0; i < 14; ++i) net.advance(kDay);
  CHECK(*net.now - net["alice"].node().signedPrekeyCreatedAt(a) <= 7 * kDay);
}

TEST("agent: scheduled Rotation after rotation_interval; the successor's Publish goes before the Rotation") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net["bob"].sendData(net.id("alice"), bytesOf("peer"));
  net.pump();
  const NodeId a0 = net.id("alice");
  // Without pumping, look at the queue right after the tick.
  *net.now += 90 * kDay;
  net.peers.at("alice").online = false;  // hold the frames
  net["alice"].tick();
  CHECK(net["alice"].node().ownRetirement(a0).retired);
  const NodeId a1 = net.id("alice");
  CHECK(a1 != a0);
  std::optional<std::size_t> first_publish_of_successor, rotation;
  std::size_t i = 0;
  for (const Outgoing& o : net["alice"].outgoing()) {
    if (o.publish_of == a1 && !first_publish_of_successor) first_publish_of_successor = i;
    if (!Relay::isRetrievalMessage(o.frame) && o.frame[1] == 0x06 && !rotation) rotation = i;
    ++i;
  }
  CHECK(first_publish_of_successor && rotation && *first_publish_of_successor < *rotation);
  net.peers.at("alice").online = true;
  net.pump();
  CHECK(net.relay.retirementStatus(S, a0).state == RetirementState::kRotated);
  // bob, a peer, learns it from alice's Retirement Notice, and follows.
  net["bob"].tick();
  net.pump();
  CHECK(net["bob"].node().retirementStatus(S, a0).state == RetirementState::kRotated);
  const std::uint64_t job = net["bob"].sendData(a0, bytesOf("after rotation"));
  net.pump();
  CHECK(net["bob"].job(job)->state == "done" && net["bob"].job(job)->recipient == a1);
  if (net["bob"].job(job)->state != "done") {
    for (auto& l : net.peers.at("alice").log) std::printf("A: %s\n", l.c_str());
    for (auto& l : net.peers.at("bob").log) std::printf("B: %s\n", l.c_str());
  }
  // The identity private key of the rotated key is deleted within retired_key_grace.
  net.advance(kDay + 1);
  CHECK(!net["alice"].node().holdsIdentityPrivateKey(a0) || net["alice"].node().keyForgotten(a0));
  // A rotated key retrieves with its own key while it holds it.
  CHECK(net["alice"].nextDeadline().has_value());
}

TEST("agent: nextDeadline covers resends and Fetch timeouts") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net.advance(0);  // the first self-check
  net.disconnect("bob");
  net["alice"].sendData(net.id("bob"), bytesOf("x"));
  net.pump();
  const auto d = net["alice"].nextDeadline();
  CHECK_MSG(d && *d > *net.now && *d <= *net.now + 60, net["alice"].describeStatus());
  // Ticking only at the deadlines reaches the resend.
  for (int i = 0; i < 100 && net["alice"].jobs().back().attempts < 2; ++i) {
    *net.now = *net["alice"].nextDeadline();
    net["alice"].tick();
    net.pump();
  }
  CHECK(net["alice"].jobs().back().attempts == 2);
}

TEST("relay: nextDeadline and tick: expired prekeys, old messages and challenges") {
  World w;
  RelayOptions o;
  o.mail_max_age = 3600;
  const RelayAddress self{kRelayTransportTcp, 7000, "relay.test"};
  o.addresses = {self};
  Relay relay([n = w.now] { return *n; }, SuiteSet::all(), o);
  auto alice = w.node("alice", {S}), bob = w.node("bob", {S});
  bob->addOneTimePrekeys(S, 1);
  for (const Bytes& m : bob->makePublish(S)) relay.handle(m);
  auto r = relay.handle(alice->makeFetch(S, bob->nodeId(S)));
  auto vb = std::get<ValidBundle>(alice->processBundle(*r.reply));
  relay.handle(alice->send(ContentType::kData, dataContent("x"), vb));
  CHECK(relay.storedMessages(bob->nodeId(S)) == 1);
  CHECK(relay.nextDeadline() <= *w.now + 3600);
  *w.now += 3600;
  CHECK(relay.tick());
  CHECK(relay.storedMessages(bob->nodeId(S)) == 0);
  // Challenge expiry: a Retrieve 60 seconds after its Challenge is rejected.
  RelaySession sess;
  auto ch = relay.handleRetrieval(sess, encodeRetrieveRequest(S, bob->nodeId(S)));
  const ChallengeValue c = decodeChallengeBody(ByteView(ch.frames.at(0)).subspan(8));
  *w.now += 60;
  auto res = relay.handleRetrieval(sess, bob->makeRetrieve(bob->nodeId(S), c, self));
  CHECK(res.close && res.frames.empty() && !sess.retrieving);
  // The published-prekey record and the prekeys expire (30 days).
  *w.now += 31 * kDay;
  relay.tick();
  CHECK(relay.storedPrekeyRecords(S, bob->nodeId(S)) == 0);
  CHECK(!relay.handle(encodeFetch(S, bob->nodeId(S))).reply);
}

TEST_MAIN()
