// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Restart at every operation boundary: the node state (peer records and
// last_sequence, retirement table, own Node Identifiers, Retirement
// messages sent and accepted, outstanding Fetches and held Bundles, used
// one-time prekeys, sequence counters, next prekey_id, prekeys with their
// deadlines, pre-signed Revocations) and the Agent state survive an export
// and import at each step, with the same behaviour as without restarts:
// no replay after restart, no one-time prekey reuse, retirement statuses
// kept. The encodings are canonical and strictly parsed.
#include <filesystem>
#include <set>

#include "agent_fixture.hpp"
#include "pqsm/storage.hpp"

using namespace pqsm;
using namespace fx;

namespace {
const Suite S = Suite::kEd25519_XWing;

Node::Options optsFor(World& w, const std::string& name) {
  Node::Options o;
  o.suites = kSuites;
  o.clock = [n = w.now] { return *n; };
  o.test_seed = [name](const std::string& l, std::size_t k) { return vectors::testSeed(name, l, k); };
  return o;
}

// Export, import, and check that the import exports to the same bytes.
void restart(std::unique_ptr<Node>& n, const Node::Options& o) {
  SecretBytes st = n->exportState();
  // Pre-signed Revocations are stored apart from the state.
  const auto presigned = n->presignedRevocations();
  n = Node::importState(st.view(), o);
  for (const auto& [id, rev] : presigned) n->holdPresignedRevocation(id, rev);
  SecretBytes again = n->exportState();
  CHECK(again.size() == st.size() && std::equal(st.data(), st.data() + st.size(), again.data()));
}

// The scenario, with or without restarts between the operations; returns
// a trace of observable results.
std::vector<std::string> scenario(bool restarts) {
  World w;
  const auto ao = optsFor(w, "alice"), bo = optsFor(w, "bob"), co = optsFor(w, "carol");
  auto alice = std::make_unique<Node>(ao), bob = std::make_unique<Node>(bo), carol = std::make_unique<Node>(co);
  std::vector<std::string> trace;
  auto boundary = [&] {
    if (!restarts) return;
    restart(alice, ao);
    restart(bob, bo);
    restart(carol, co);
  };
  auto res = [](const ReceiveResult& r) {
    if (auto* a = std::get_if<Accepted>(&r)) return "accepted seq " + std::to_string(a->sequence);
    if (auto* x = std::get_if<Rejected>(&r)) return "rejected step " + std::to_string(x->step);
    if (std::holds_alternative<RetirementAccepted>(r)) return std::string("retirement accepted");
    return std::string("bundle");
  };
  for (Suite s : kSuites) {
    bob->addOneTimePrekeys(s, 2);
    boundary();
    w.publish(*bob, s);
    boundary();
    const Bytes fetch = alice->makeFetch(s, bob->nodeId(s));  // outstanding Fetch
    boundary();
    trace.push_back("fetches " + std::to_string(alice->outstandingFetches(s, bob->nodeId(s))));
    auto r = w.relay.handle(fetch);
    auto pb = alice->processBundle(*r.reply);  // held Bundle
    boundary();
    trace.push_back("held " + std::to_string(alice->heldBundles(s, bob->nodeId(s))));
    const ValidBundle vb = alice->heldBundleList(s, bob->nodeId(s)).at(0);
    const Bytes m1 = alice->send(ContentType::kData, dataContent("one"), vb);
    boundary();
    trace.push_back("alice seq " + std::to_string(alice->sequence(s)));
    trace.push_back(res(bob->receive(m1)));
    boundary();
    trace.push_back("last_sequence " + std::to_string(bob->lastSequence(s, alice->nodeId(s)).value_or(0)));
    // Replay after restart.
    trace.push_back(res(bob->receive(m1)));
    boundary();
    // The same one-time prekey used again (a second message on the same Bundle).
    const Bytes m2 = alice->send(ContentType::kData, dataContent("two"), vb);
    boundary();
    trace.push_back(res(bob->receive(m2)));
    boundary();
    // Prekey state: ids, next id, deadlines.
    trace.push_back("bob otp " + std::to_string(bob->oneTimePrekeyCount(s)) + " next " +
                    std::to_string(bob->nextPrekeyId(bob->nodeId(s))) + " deadline " +
                    std::to_string(bob->nextDeadline().value_or(0)));
    // Retirement: carol rotates (sent, accepted), alice accepts it.
    const NodeId c0 = carol->nodeId(s);
    const NodeId c1 = carol->addIdentityKey(s);
    boundary();
    const Bytes rot = carol->makeRotation(c0, s, carol->identityKey(c1), carol->signSuccessorConsent(c1, s, c0));
    carol->retire(rot);
    boundary();
    trace.push_back(std::string("carol retired ") + (carol->ownRetirement(c0).retired ? "yes" : "no") + " first rotation " +
                    (carol->ownRetirement(c0).first_rotation ? "kept" : "none"));
    trace.push_back(res(alice->receive(rot)));
    boundary();
    trace.push_back("alice sees carol " + std::to_string(static_cast<int>(alice->retirementStatus(s, c0).state)));
    // Pre-signed Revocation of bob, kept across restarts.
    bob->presignRevocation(bob->nodeId(s));
    boundary();
    trace.push_back(std::string("presigned ") + (bob->presignedRevocation(bob->nodeId(s)) ? "kept" : "lost"));
    // Revocation of bob accepted by alice; kept.
    trace.push_back(res(alice->receive(*bob->presignedRevocation(bob->nodeId(s)))));
    boundary();
    trace.push_back("alice sees bob " + std::to_string(static_cast<int>(alice->retirementStatus(s, bob->nodeId(s)).state)));
    trace.push_back("alice peers " + std::to_string(alice->peerCount(s)) + " bob peers " + std::to_string(bob->peerCount(s)));
    (void)pb;
  }
  return trace;
}
}  // namespace

TEST("node: restart at every operation boundary behaves as without restarts") {
  const auto without = scenario(false);
  const auto with = scenario(true);
  CHECK(without == with);
  // Spot checks of the expected behaviour.
  CHECK(std::find(with.begin(), with.end(), "rejected step 9") != with.end() ||
        std::count_if(with.begin(), with.end(), [](const std::string& t) { return t.rfind("rejected", 0) == 0; }) >= 4);
  for (const std::string& t : with) CHECK_MSG(t != "presigned lost", t);
}

TEST("node: state import is strict: truncation, trailing bytes, flipped version are refused") {
  World w;
  const auto o = optsFor(w, "alice");
  auto alice = std::make_unique<Node>(o);
  alice->addOneTimePrekeys(S, 3);
  SecretBytes st = alice->exportState();
  Bytes b(st.view().begin(), st.view().end());
  CHECK_THROWS(Node::importState(ByteView(b).first(b.size() - 1), o));
  Bytes longer = b;
  longer.push_back(0);
  CHECK_THROWS(Node::importState(longer, o));
  Bytes v = b;
  v[1] ^= 0x01;
  CHECK_THROWS(Node::importState(v, o));
  // Every truncation is refused, never accepted as a shorter state.
  for (std::size_t n = 0; n < b.size(); n += 97) CHECK_THROWS(Node::importState(ByteView(b).first(n), o));
}

TEST("agent: restart in the middle of exchanges (every pump step) loses nothing") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  std::vector<std::uint64_t> jobs;
  for (int i = 0; i < 3; ++i) jobs.push_back(net["alice"].sendData(net.id("bob"), bytesOf("msg" + std::to_string(i))));
  // One frame at a time, restarting both agents after each.
  // (Every third round: a retrieval needs two rounds on one connection.)
  for (int step = 0; step < 600; ++step) {
    net.pump(1);
    if (step % 3 == 2) net.restart(step % 2 ? "alice" : "bob");
    bool active = false;
    for (std::uint64_t j : jobs) active = active || net["alice"].job(j)->state != "done";
    if (!active) break;
  }
  for (std::uint64_t j : jobs) CHECK_MSG(net["alice"].job(j)->state == "done", net["alice"].job(j)->state);
  std::set<std::string> got;
  for (const InboxItem& i : net["bob"].inbox()) got.insert(text(i.payload));
  CHECK(got == (std::set<std::string>{"msg0", "msg1", "msg2"}));
}

TEST("agent: a restart while a Fetch is outstanding resends the Fetch; queued Publishes and Revocations survive") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net.peers.at("alice").online = false;  // frames stay queued
  const std::uint64_t job = net["alice"].sendData(net.id("bob"), bytesOf("x"));
  CHECK(net["alice"].job(job)->state == "fetching");
  const NodeId a0 = net.id("alice");
  net["alice"].revoke(a0);
  std::size_t durable = 0;
  for (const Outgoing& o : net["alice"].outgoing()) durable += o.durable;
  CHECK(durable > 0);
  net.peers.at("alice").online = true;
  net.restart("alice");
  net.pump();
  CHECK(net.relay.retirementStatus(S, a0).state == RetirementState::kRevoked);
  CHECK(net["alice"].job(job)->state == "done");
}

TEST("agent: replay of an old message after the receiver restarted is rejected") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net["alice"].sendData(net.id("bob"), bytesOf("once"));
  net.pump();
  CHECK(net["bob"].inbox().size() == 1);
  net.restart("bob");
  // Replay every Sealed Message bob ever got: stored again at the relay,
  // retrieved again by bob, rejected, and the batch acknowledged.
  std::size_t for_bob = 0;
  for (const Bytes& m : std::vector<Bytes>(net.sealed_seen)) {
    const auto r = net.relay.handle(m);
    CHECK(!r.rejected);
    for_bob += r.stored_for == net.id("bob") ? 1 : 0;
  }
  CHECK(for_bob >= 2);  // the Relay List and the Data message
  CHECK(net.relay.storedMessages(net.id("bob")) == for_bob);
  net.advance(3601);  // the next retrieval
  CHECK(net["bob"].inbox().size() == 1);
  CHECK(net.relay.storedMessages(net.id("bob")) == 0);
}

TEST("agent: state and pre-signed parsing is strict") {
  AgentNet net;
  net.add("alice");
  net.connect("alice");
  net.pump();
  SecretBytes st = net["alice"].exportState();
  SecretBytes pre = net["alice"].exportPresigned();
  const auto opts = net.peers.at("alice").opts;
  Bytes b(st.view().begin(), st.view().end()), p(pre.view().begin(), pre.view().end());
  CHECK_THROWS(Agent::load(ByteView(b).first(b.size() - 1), p, opts));
  Bytes longer = b;
  longer.push_back(0);
  CHECK_THROWS(Agent::load(longer, p, opts));
  Bytes v = b;
  v[1] = 9;  // an unknown version
  CHECK_THROWS(Agent::load(v, p, opts));
  Bytes pp = p;
  pp[pp.size() - 1] ^= 1;  // the Revocation's signature
  CHECK_THROWS(Agent::load(b, pp, opts));
  CHECK_THROWS(Agent::validatePresigned(pp));
  Agent::validatePresigned(p);
}

TEST("agent through the encrypted store: commit, reopen with the passphrase, same state") {
  namespace st = pqsm::storage;
  const std::string tmpl = pqsm::os::makeTempDir("pqsm-persist");
  const st::NodeStore::Paths paths{tmpl + "/state", tmpl + "/presigned"};
  const std::string pass = "pass";
  const ByteView pv(reinterpret_cast<const std::uint8_t*>(pass.data()), pass.size());
  AgentNet net;
  net.add("alice");
  net.connect("alice");
  net.pump();
  {
    st::NodeStore s = st::NodeStore::create(paths, pv, st::kMinLog2N);
    SecretBytes pre = net["alice"].exportPresigned();
    s.commitPresigned(pre.view());
    SecretBytes state = net["alice"].exportState();
    s.commit(state.view());
  }
  {
    st::NodeStore s = st::NodeStore::open(paths, pv);
    st::NodeStore::Loaded l = s.load();
    auto a = Agent::load(l.state.view(), l.presigned.view(), net.peers.at("alice").opts);
    CHECK(a->describeIds() == net["alice"].describeIds());
  }
  // (After the store is closed: Windows does not remove an open file's directory.)
  std::filesystem::remove_all(tmpl);
}

TEST_MAIN()
