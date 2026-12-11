// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// The policy engine (Agent): Data and Acknowledgments, resending, datagram
// and stream transport per recipient, following verified successors,
// Revocation and Rotation distribution, the exposure response, Data
// Requests, Publish splitting and prekey restocking after retrieval; the
// relays of a node (relay lists, Contacts, Relay List contents, one relay
// per recipient, removed relays) and the step-11 rule of retrieval.
#include "agent_fixture.hpp"

using namespace pqsm;
using namespace fx;

namespace {
const Suite S = Suite::kEd25519_XWing;

}  // namespace

TEST("agent: Data is delivered and acknowledged; the job is done") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  const std::uint64_t job = net["alice"].sendData(net.id("bob"), bytesOf("hello"));
  net.pump();
  CHECK(net["bob"].inbox().size() == 1);
  CHECK(text(net["bob"].inbox().at(0).payload) == "hello");
  CHECK(net["bob"].inbox().at(0).sender == net.id("alice"));
  CHECK(net["alice"].job(job)->state == "done");
  CHECK(net["alice"].job(job)->attempts == 1);
  // Delivered once the daemon wrote it out.
  net["bob"].delivered(net["bob"].inbox().at(0).id);
  CHECK(net["bob"].inbox().empty());
  // The relay keeps nothing once the batches are acknowledged.
  CHECK(net.relay.storedMessages(net.id("bob")) == 0);
  CHECK(net.relay.storedMessages(net.id("alice")) == 0);
}

TEST("agent: no Acknowledgment -> resent in a new message; duplicates are not delivered twice") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net.disconnect("bob");
  const std::uint64_t job = net["alice"].sendData(net.id("bob"), bytesOf("again"));
  net.pump();
  CHECK(net["alice"].job(job)->state == "awaiting-ack");
  net.advance(61);  // resend_interval
  CHECK(net["alice"].job(job)->attempts == 2);
  // The Relay List (before the first message to bob), then two Data messages.
  CHECK(net.relay.storedMessages(net.id("bob")) == 3);
  net.connect("bob");
  net.pump();
  CHECK(net["bob"].inbox().size() == 1);
  CHECK(net["alice"].job(job)->state == "done");
  CHECK(net.logged("bob", "was delivered before"));
}

TEST("agent: max_send_attempts reached -> failed") {
  AgentNet net;
  net.add("alice", [](AgentOptions& o) { o.max_send_attempts = 2; });
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net.disconnect("bob");
  const std::uint64_t job = net["alice"].sendData(net.id("bob"), bytesOf("x"));
  net.pump();
  net.advance(61);
  net.advance(61);
  CHECK(net["alice"].job(job)->state == "failed");
  CHECK(net["alice"].job(job)->attempts == 2);
}

TEST("agent: one transport per recipient: datagrams while they fit, the stream from the first that does not") {
  AgentNet net;
  net.udp = true;
  net.add("alice", [](AgentOptions& o) {
    o.use_datagrams = true;
    o.max_datagram = 2000;
  });
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  auto channelOfNextData = [&](std::size_t size) {
    net["alice"].sendData(net.id("bob"), Bytes(size, 0x55));
    // Run up to the Bundle: the Data message is then queued.
    for (int i = 0; i < 20; ++i) {
      for (const Outgoing& o : net["alice"].outgoing())
        if (o.what.rfind("Data to", 0) == 0) {
          const bool datagram = o.datagram;
          CHECK(o.link.addr == (datagram ? AgentNet::udpAddr("relay.test") : AgentNet::tcp("relay.test")));
          net.pump();
          return datagram;
        }
      net.pump(1);
    }
    return false;
  };
  CHECK(channelOfNextData(100));
  CHECK(channelOfNextData(100));
  CHECK(!channelOfNextData(5000));
  CHECK(!channelOfNextData(100));  // stays on the stream
  CHECK(net["bob"].inbox().size() == 4);
}

TEST("agent: a sender follows the verified successor of a rotated recipient (Fetch first)") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  const NodeId old_bob = net.id("bob");
  const NodeId new_bob = net["bob"].rotate(old_bob);
  net.pump();
  CHECK(net.relay.retirementStatus(S, old_bob).state == RetirementState::kRotated);
  const std::uint64_t job = net["alice"].sendData(old_bob, bytesOf("to the successor"));
  net.pump();
  const auto j = net["alice"].job(job);
  CHECK(j->state == "done");
  if (j->state != "done") {
    for (auto& l : net.peers.at("alice").log) std::printf("A: %s\n", l.c_str());
    for (auto& l : net.peers.at("bob").log) std::printf("B: %s\n", l.c_str());
  }
  CHECK(j->followed == 1 && j->recipient == new_bob);
  CHECK(net["bob"].inbox().size() == 1 && net["bob"].inbox()[0].receiver == new_bob);
  auto sc = net["alice"].successorOf(S, old_bob);
  CHECK(sc && sc->verified && sc->new_node_id == new_bob);
}

TEST("agent: max_rotations_followed bounds the chain; an unverified successor is not followed") {
  AgentNet net;
  net.add("alice", [](AgentOptions& o) { o.max_rotations_followed = 1; });
  net.add("bob");
  net.add("carol");
  net.connect("alice");
  net.connect("bob");
  net.connect("carol");
  net.pump();
  const NodeId b0 = net.id("bob");
  const NodeId b1 = net["bob"].rotate(b0);
  net.pump();
  net["bob"].rotate(b1);
  net.pump();
  const std::uint64_t job = net["alice"].sendData(b0, bytesOf("x"));
  net.pump();
  CHECK(net["alice"].job(job)->state == "failed");
  CHECK(net["alice"].job(job)->result.find("Rotations followed") != std::string::npos);
  // carol's key is rotated by a Rotation whose successor field does not verify.
  const NodeId c0 = net.id("carol");
  NodeId fake{};
  fake[0] = 0x77;
  CHECK(!net.relay.handle(rawRotation(identityFor("carol", S), S, u8(S), fake, Bytes(10, 1))).rejected);
  const std::uint64_t job2 = net["alice"].sendData(c0, bytesOf("y"));
  net.pump();
  CHECK(net["alice"].job(job2)->state == "failed");
  CHECK(net["alice"].job(job2)->result.find("not verified") != std::string::npos);
}

TEST("agent: revoke sends the Revocation to every relay and a Retirement Notice to every peer") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net["alice"].sendData(net.id("bob"), bytesOf("introduce"));
  net.pump();
  const NodeId b0 = net.id("bob");
  net.disconnect("alice");  // alice learns it from the Notice, stored at the relay
  net["bob"].revoke(b0);
  net.pump();
  CHECK(net.relay.retirementStatus(S, b0).state == RetirementState::kRevoked);
  CHECK(net["bob"].node().ownRetirement(b0).revoked);
  CHECK(net["bob"].node().oneTimePrekeyCount(b0) == 0);
  // A replacement key exists and is published.
  const NodeId b1 = net.id("bob");
  CHECK(b1 != b0);
  CHECK(net.relay.storedPrekeyRecords(S, b1) > 0);
  net.connect("alice");
  net.pump();
  CHECK(net["alice"].node().retirementStatus(S, b0).state == RetirementState::kRevoked);
  // Once the Notice is sent, the identity private key is deleted at the next tick.
  net.advance(1);
  CHECK(!net["bob"].node().holdsIdentityPrivateKey(b0) || net["bob"].node().keyForgotten(b0));
  // Revoke again: refused.
  CHECK_THROWS(net["bob"].revoke(b0));
}

TEST("agent: revoke of a rotated key whose private key is deleted uses the pre-signed Revocation") {
  AgentNet net;
  net.add("alice");
  net.connect("alice");
  net.pump();
  const NodeId a0 = net.id("alice");
  CHECK(net["alice"].node().presignedRevocation(a0).has_value());
  net["alice"].rotate(a0);
  net.pump();
  net.advance(86401);  // retired_key_grace: the identity private key is deleted
  CHECK(!net["alice"].node().holdsIdentityPrivateKey(a0));
  net["alice"].revoke(a0);
  net.pump();
  CHECK(net.relay.retirementStatus(S, a0).state == RetirementState::kRevoked);
  CHECK(net.logged("alice", "signed in advance"));
}

TEST("agent: a foreign Rotation of an own key triggers the exposure response (Revocation to relays and peers)") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net.pump();
  net["bob"].sendData(net.id("alice"), bytesOf("introduce"));
  net.pump();
  const NodeId a0 = net.id("alice");
  // An attacker who holds alice's identity private key rotates it to its own key.
  World w;
  const Identity mallory = identityFor("mallory", S);
  const Bytes rot = rotationOf(identityFor("alice", S), S, mallory, S);
  CHECK(!net.relay.handle(rot).rejected);
  CHECK(net.relay.retirementStatus(S, a0).state == RetirementState::kRotated);
  // alice notices it at her next self-check.
  net.advance(3601);
  CHECK(net.logged("alice", "treated as exposed"));
  CHECK(net.relay.retirementStatus(S, a0).state == RetirementState::kRevoked);
  CHECK(net["alice"].node().ownRetirement(a0).revoked);
  CHECK(net["bob"].node().retirementStatus(S, a0).state == RetirementState::kRevoked);
  // A sender does not follow the attacker's successor.
  const std::uint64_t job = net["bob"].sendData(a0, bytesOf("x"));
  net.pump();
  CHECK(net["bob"].job(job)->state == "failed");
}

TEST("agent: Data Requests are answered with offered data, or Not Found") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  NodeId offered{};
  offered[0] = 0x0F;
  net["bob"].lookupOffer = [&](const NodeId& id) -> std::optional<Bytes> {
    if (id == offered) return bytesOf("the offered file");
    return std::nullopt;
  };
  net.connect("alice");
  net.connect("bob");
  net.pump();
  const std::uint64_t ok = net["alice"].requestData(net.id("bob"), offered);
  net.pump();
  CHECK(net["alice"].job(ok)->state == "done");
  CHECK(net["alice"].inbox().size() == 1 && text(net["alice"].inbox()[0].payload) == "the offered file");
  NodeId missing{};
  missing[0] = 0x10;
  const std::uint64_t nf = net["alice"].requestData(net.id("bob"), missing);
  net.pump();
  CHECK(net["alice"].job(nf)->state == "failed");
  CHECK(net["alice"].job(nf)->result.find("Not Found") != std::string::npos);
}

TEST("agent: Publish split so that body_length <= 65535; restocking after retrieval") {
  AgentNet net;
  net.add("alice", [](AgentOptions& o) {
    o.one_time_prekeys = 400;
    o.one_time_prekeys_low = 390;
    o.retrieval_interval = 600;
  });
  net.add("bob");
  // The relay list is staged: a full Publish at its relay, split.
  std::size_t publishes = 0;
  for (const Outgoing& o : net["alice"].outgoing())
    if (o.frame[1] == 0x02) {
      ++publishes;
      CHECK(o.frame.size() <= 8 + 65535);
      CHECK(o.link == (LinkId{AgentNet::tcp("relay.test"), std::nullopt}));
    }
  CHECK(publishes >= 2);
  CHECK(!net["alice"].contact(net.id("alice")));  // not in effect before the Publish is sent
  net.connect("alice");
  CHECK(net.relay.storedOneTimePrekeys(S, net.id("alice")) == 400);
  CHECK(net["alice"].contact(net.id("alice")).has_value());
  // Use some one-time prekeys; the next retrieval restocks.
  net.connect("bob");
  for (int i = 0; i < 15; ++i) net["bob"].sendData(net.id("alice"), bytesOf("x"));
  net.pump();
  CHECK(net.relay.storedOneTimePrekeys(S, net.id("alice")) == 385);
  net.advance(601);  // a new retrieval (retrieval_interval): batch 0, then the restock
  CHECK(net.relay.storedOneTimePrekeys(S, net.id("alice")) >= 390);
}

TEST("agent: no relay list for N -> no sending to N; a Contact gives one") {
  AgentNet net;
  net.auto_contacts = false;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  CHECK_THROWS(net["alice"].sendData(net.id("bob"), bytesOf("x")));
  CHECK_THROWS(net["alice"].requestData(net.id("bob"), NodeId{}));
  // The Contact in its text form, as an application passes it on.
  const std::string text_form = contactText(net.contact("bob"));
  CHECK(text_form.rfind("pqsm1:", 0) == 0);
  net["alice"].addContact(parseContactText(text_form));
  const std::uint64_t job = net["alice"].sendData(net.id("bob"), bytesOf("x"));
  net.pump();
  // bob answers through the relay list that alice sent in a Relay List
  // content before her first message: bob had no Contact of alice.
  CHECK(net["alice"].job(job)->state == "done");
  auto pr = net["bob"].node().peerRelays(S, net.id("alice"));
  CHECK(pr && pr->sequence && pr->relays == net.contact("alice").relays);
  CHECK(net.logged("bob", "accepted Relay List from"));
  // A Contact for an own key is refused.
  CHECK_THROWS(net["alice"].addContact(net.contact("alice")));
}

TEST("agent: a Relay List is never acknowledged; it goes once per list to each peer") {
  AgentNet net;
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net["alice"].sendData(net.id("bob"), bytesOf("1"));
  net.pump();
  net["alice"].sendData(net.id("bob"), bytesOf("2"));
  net.pump();
  std::size_t lists = 0, acks = 0;
  for (const std::string& l : net.peers.at("bob").log) lists += l.rfind("accepted Relay List", 0) == 0 ? 1 : 0;
  for (const std::string& l : net.peers.at("alice").log) acks += l.rfind("accepted Acknowledgment", 0) == 0 ? 1 : 0;
  CHECK(lists == 1);
  CHECK(acks == 2);  // the two Data messages, not the Relay List
}

TEST("agent: a new relay list: Publish first, then Relay List to peers; senders move; the removed relay is retrieved for 30 days") {
  AgentNet net;
  Relay& r2 = net.addRelay("relay2.test");
  net.add("alice", [](AgentOptions& o) { o.retrieval_interval = 86400; });
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net["bob"].sendData(net.id("alice"), bytesOf("before"));
  net.pump();
  const NodeId a = net.id("alice");
  // alice moves to relay2: published there first, the list takes effect once
  // the Publish is sent, then bob gets it in a Relay List.
  net.disconnect("alice");
  net["alice"].setRelayList(a, {AgentNet::tcp("relay2.test")});
  CHECK(net["alice"].stagedRelayList(a).has_value());
  CHECK(net["alice"].contact(a)->relays == RelayList{AgentNet::tcp("relay.test")});
  net.connect("alice");
  CHECK(!net["alice"].stagedRelayList(a));
  CHECK(r2.storedPrekeyRecords(S, a) > 0);
  CHECK(net["alice"].contact(a)->relays == RelayList{AgentNet::tcp("relay2.test")});
  auto pr = net["bob"].node().peerRelays(S, a);
  CHECK(pr && pr->relays == RelayList{AgentNet::tcp("relay2.test")} && pr->sequence);
  // bob now sends through relay2.
  const std::uint64_t job = net["bob"].sendData(a, bytesOf("after"));
  net.pump();
  CHECK(net["bob"].job(job)->state == "done");
  CHECK(net["bob"].job(job)->relay == AgentNet::tcp("relay2.test"));
  CHECK(net["alice"].inbox().size() == 2);
  // A sender that still holds a Bundle of relay.test sends there: alice
  // keeps retrieving there (30 days after her last Publish, and once after).
  CHECK(net["alice"].node().retrievalRelays(a).size() == 2);
  CHECK(net["alice"].linkConnected(LinkId{AgentNet::tcp("relay.test"), a}));
  net.runFor(29 * 86400, 86400);
  CHECK(net["alice"].node().retrievalRelays(a).size() == 2);
  net.runFor(2 * 86400, 86400);
  CHECK(net["alice"].node().retrievalRelays(a) == std::vector<RelayAddress>{AgentNet::tcp("relay2.test")});
  CHECK(net.logged("alice", "no longer retrieved"));
  CHECK(!net["alice"].linkConnected(LinkId{AgentNet::tcp("relay.test"), a}));
}

TEST("agent: a Relay List with a smaller sequence than the recorded one changes nothing") {
  AgentNet net;
  net.addRelay("relay2.test");
  net.add("alice");
  net.add("bob");
  net.connect("alice");
  net.connect("bob");
  net["alice"].sendData(net.id("bob"), bytesOf("x"));
  net.pump();
  const NodeId a = net.id("alice");
  auto first = net["bob"].node().peerRelays(S, a);
  CHECK(first && first->sequence);
  // A Contact replaces the list and keeps the sequence.
  Contact c = net.contact("alice");
  c.relays = {AgentNet::tcp("relay2.test")};
  net["bob"].addContact(c);
  auto after = net["bob"].node().peerRelays(S, a);
  CHECK(after->relays == c.relays && after->sequence == first->sequence);
}

TEST("agent: one relay per recipient; another relay of the list only when it does not answer") {
  AgentNet net;
  net.addRelay("relay2.test");
  net.add("alice");
  net.add("bob", [](AgentOptions& o) { o.default_relays = {AgentNet::tcp("relay.test"), AgentNet::tcp("relay2.test")}; });
  net.connect("alice");
  net.connect("bob");
  const NodeId b = net.id("bob");
  for (int i = 0; i < 3; ++i) {
    const std::uint64_t j = net["alice"].sendData(b, bytesOf("x"));
    net.pump();
    CHECK(net["alice"].job(j)->state == "done");
    CHECK(net["alice"].job(j)->relay == AgentNet::tcp("relay.test"));
  }
  // relay.test stops answering: alice switches to relay2.test and stays there.
  net.down["alice"].insert(AgentNet::tcp("relay.test"));
  net.disconnect("alice");
  net.connect("alice");
  const std::uint64_t j = net["alice"].sendData(b, bytesOf("y"));
  net.pump();
  net.advance(11);
  CHECK(net["alice"].job(j)->relay == AgentNet::tcp("relay2.test"));
  CHECK(net.logged("alice", "does not answer"));
  // bob's Acknowledgment waits at relay.test, alice's only relay, until it
  // answers alice again (her retrieval retries with backoff).
  CHECK(net["alice"].job(j)->state == "awaiting-ack");
  net.down.clear();
  net.runFor(40, 5);
  CHECK(net["alice"].job(j)->state == "done");
  CHECK(net.relays.at("relay2.test")->storedMessages(b) == 0);  // retrieved and acknowledged there
  const std::uint64_t j2 = net["alice"].sendData(b, bytesOf("z"));
  net.pump();
  CHECK(net["alice"].job(j2)->relay == AgentNet::tcp("relay2.test"));
}

TEST("agent: each Sealed Message goes to the relay that gave the Bundle") {
  AgentNet net;
  net.addRelay("relay2.test");
  net.add("alice");
  net.add("bob", [](AgentOptions& o) { o.default_relays = {AgentNet::tcp("relay2.test")}; });
  net.connect("alice");
  net.connect("bob");
  net.disconnect("bob");
  net["alice"].sendData(net.id("bob"), bytesOf("x"));
  net.pump();
  CHECK(net.relays.at("relay2.test")->storedMessages(net.id("bob")) == 2);  // Relay List + Data
  CHECK(net.relay.storedMessages(net.id("bob")) == 0);
}

TEST("agent: after a Rotation the successor publishes at the retired key's relays; peers inherit the list") {
  AgentNet net;
  net.addRelay("relay2.test");
  net.add("alice");
  net.add("bob", [](AgentOptions& o) { o.default_relays = {AgentNet::tcp("relay2.test")}; });
  net.connect("alice");
  net.connect("bob");
  net["alice"].sendData(net.id("bob"), bytesOf("x"));
  net.pump();
  const NodeId b0 = net.id("bob");
  const NodeId b1 = net["bob"].rotate(b0);
  net.pump();
  CHECK(net.relays.at("relay2.test")->storedPrekeyRecords(S, b1) > 0);
  CHECK(net["bob"].node().relayList(b1) == RelayList{AgentNet::tcp("relay2.test")});
  // alice accepted the Rotation (Notice) with a verified successor: she
  // records bob's relay list for the successor, without a sequence.
  auto pr = net["alice"].node().peerRelays(S, b1);
  CHECK(pr && pr->relays == RelayList{AgentNet::tcp("relay2.test")});
  const std::uint64_t j = net["alice"].sendData(b0, bytesOf("to the successor"));
  net.pump();
  CHECK(net["alice"].job(j)->state == "done");
  CHECK(net["alice"].job(j)->recipient == b1);
}

TEST("agent: a batch with a message rejected only by the step-11 limit is not acknowledged; retrieved again later") {
  AgentNet net;
  net.add("alice", [](AgentOptions& o) {
    o.max_new_peers = 1;
    o.new_peer_window = 600;
  });
  net.add("bob");
  net.add("carol");
  net.connect("bob");
  net.connect("carol");
  net.connect("alice");
  net.disconnect("alice");
  net["bob"].sendData(net.id("alice"), bytesOf("from bob"));
  net["carol"].sendData(net.id("alice"), bytesOf("from carol"));
  net.pump();
  const NodeId a = net.id("alice");
  CHECK(net.relay.storedMessages(a) == 4);
  net.connect("alice");
  // bob's messages are accepted; carol's are over the limit: no Ack, the
  // connection is closed, and the messages stay at the relay.
  CHECK(net["alice"].inbox().size() == 1);
  CHECK(net.logged("alice", "not acknowledged"));
  CHECK(net.relay.storedMessages(a) == 4);
  // Once the window has passed, a new retrieval accepts carol's messages and
  // rejects bob's as replays; the batch is acknowledged.
  net.advance(601);
  net.runFor(120, 10);
  CHECK(net["alice"].inbox().size() == 2);
  CHECK(net.relay.storedMessages(a) == 0);
}

TEST("agent: retrieval at least every retrieval_interval, on a new connection") {
  AgentNet net;
  net.add("alice", [](AgentOptions& o) { o.retrieval_interval = 3600; });
  net.connect("alice");
  const NodeId a = net.id("alice");
  const auto first = net["alice"].lastRetrieval(a, AgentNet::tcp("relay.test"));
  CHECK(first.has_value());
  net.advance(3601);
  const auto second = net["alice"].lastRetrieval(a, AgentNet::tcp("relay.test"));
  CHECK(second && *second > *first);
}

TEST("agent: a relay without the key's current prekeys (a lost Publish) gets them again after the self-check") {
  AgentNet net;
  net.add("alice", [](AgentOptions& o) { o.self_check_interval = 600; });
  // The first Publish messages are lost (written to a connection that the
  // relay closed).
  for (const Outgoing& o : std::vector<Outgoing>(net["alice"].outgoing().begin(), net["alice"].outgoing().end()))
    if (o.frame[1] == 0x02) net["alice"].sent(o.id);
  net.connect("alice");
  const NodeId a = net.id("alice");
  CHECK(net.relay.storedPrekeyRecords(S, a) == 0);
  net.advance(601);  // the self-check Fetch: no answer
  CHECK(net.relay.storedPrekeyRecords(S, a) == 0);
  net.advance(11);   // fetch_timeout: published again
  CHECK(net.logged("alice", "publishing again"));
  CHECK(net.relay.storedPrekeyRecords(S, a) > 1);
  CHECK(net.relay.storedOneTimePrekeys(S, a) == 10);
}

TEST("agent: relay lists must be valid; a udp address needs a tcp address of the same host") {
  AgentNet net;
  net.add("alice");
  const NodeId a = net.id("alice");
  CHECK_THROWS(net["alice"].setRelayList(a, {}));
  CHECK_THROWS(net["alice"].setRelayList(a, {AgentNet::udpAddr("relay.test")}));
  CHECK_THROWS(net["alice"].setRelayList(a, {AgentNet::tcp("relay.test"), AgentNet::tcp("relay.test")}));
  RelayList many;
  for (int i = 0; i < 17; ++i) many.push_back(RelayAddress{kRelayTransportTcp, static_cast<std::uint16_t>(7000 + i), "relay.test"});
  CHECK_THROWS(net["alice"].setRelayList(a, many));
  net["alice"].setRelayList(a, {AgentNet::tcp("relay.test"), AgentNet::udpAddr("relay.test")});
}

TEST("agent: validation of options") {
  AgentOptions o;
  o.signed_prekey_lifetime = 30 * 86400;
  CHECK_THROWS(o.validate());
  o = AgentOptions{};
  o.retired_key_grace = 31 * 86400;
  CHECK_THROWS(o.validate());
  o = AgentOptions{};
  o.signed_prekey_interval = o.signed_prekey_lifetime;
  CHECK_THROWS(o.validate());
  o = AgentOptions{};
  o.one_time_prekeys_low = o.one_time_prekeys + 1;
  CHECK_THROWS(o.validate());
  o = AgentOptions{};
  o.max_message_size = 1000;
  CHECK_THROWS(o.validate());
  o = AgentOptions{};
  o.retrieval_interval = 86401;  // SHOULD retrieve at least once a day
  CHECK_THROWS(o.validate());
  o = AgentOptions{};
  o.default_relays = {RelayAddress{kRelayTransportTcp, 0, "relay.test"}};
  CHECK_THROWS(o.validate());
  AgentOptions{}.validate();
}

TEST_MAIN()
