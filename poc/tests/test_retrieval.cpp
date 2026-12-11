// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Relay addresses, relay lists and Contacts (codecs, validity, text form);
// the relay table of a node (Contacts, Relay List contents, inheritance by
// a verified successor); the relay's rules for storing Sealed Messages;
// retrieval ("Retrieving Stored Messages": Retrieve Request, Challenge,
// Retrieve, batches, Retrieval End and Ack).
#include "fixture.hpp"

using namespace pqsm;
using namespace fx;

namespace {

const Suite S = Suite::kEd25519_XWing;
constexpr std::uint64_t kDay = 86400;

RelayAddress tcp(const std::string& host, std::uint16_t port = 7000) { return {kRelayTransportTcp, port, host}; }
RelayAddress udp(const std::string& host, std::uint16_t port = 7001) { return {kRelayTransportUdp, port, host}; }

Bytes concat(std::initializer_list<Bytes> parts) {
  Bytes out;
  for (const Bytes& p : parts) out.insert(out.end(), p.begin(), p.end());
  return out;
}

// A relay with the address tcp:relay.test:7000, on the World's clock.
struct RelayWorld {
  World w;
  RelayAddress self = tcp("relay.test");
  Relay relay{[n = w.now] { return *n; }, SuiteSet::all(), RelayOptions{{}, {tcp("relay.test"), udp("relay.test")}, 0}};

  void publish(Node& n, const NodeId& key) {
    for (const Bytes& m : n.makePublish(key)) CHECK(!relay.handle(m).rejected);
  }
  // A Sealed Message from `from` to `to`'s key (published here).
  Bytes sealed(Node& from, Node& to, const NodeId& key, const std::string& text) {
    auto r = relay.handle(from.makeFetch(to.suiteOf(key), key));
    CHECK_MSG(r.reply.has_value(), r.reason);
    auto vb = std::get<ValidBundle>(from.processBundle(*r.reply));
    return from.send(ContentType::kData, dataContent(text), vb);
  }
  // Retrieve Request and Challenge on `sess`; returns the Challenge.
  ChallengeValue challenge(RelaySession& sess, Suite s, const NodeId& n) {
    auto out = relay.handleRetrieval(sess, encodeRetrieveRequest(s, n));
    CHECK(!out.close && out.frames.size() == 1);
    CHECK(out.frames.size() == 1 && out.frames[0][1] == static_cast<std::uint8_t>(MsgType::kChallenge));
    return out.frames.empty() ? ChallengeValue{} : decodeChallengeBody(ByteView(out.frames[0]).subspan(8));
  }
  // The whole exchange up to batch 0.
  Relay::RetrievalOutput retrieve(RelaySession& sess, Node& n, const NodeId& key) {
    const ChallengeValue c = challenge(sess, n.suiteOf(key), key);
    return relay.handleRetrieval(sess, n.makeRetrieve(key, c, self));
  }
};

RetrievalEndBody endOf(const Bytes& m) {
  CHECK(m[1] == static_cast<std::uint8_t>(MsgType::kRetrievalEnd));
  return decodeRetrievalEndBody(ByteView(m).subspan(8));
}

}  // namespace

// ------------------------------------------------------------ the formats

TEST("RelayAddress and RelayList: encoding and every validity rule") {
  const RelayList l{tcp("relay.example"), udp("2001:db8::1")};
  const Bytes enc = encodeRelayList(l);
  CHECK(enc == concat({Bytes{0x02, 0x01, 0x1b, 0x58, 13}, Bytes{'r', 'e', 'l', 'a', 'y', '.', 'e', 'x', 'a', 'm', 'p', 'l', 'e'},
                       Bytes{0x02, 0x1b, 0x59, 11}, Bytes{'2', '0', '0', '1', ':', 'd', 'b', '8', ':', ':', '1'}}));
  CHECK(decodeRelayList(enc) == l);
  CHECK(relayListSize(l) == enc.size());
  // count 1..16
  CHECK_THROWS(decodeRelayList(Bytes{0x00}));
  RelayList many;
  for (int i = 0; i < 17; ++i) many.push_back(tcp("h", static_cast<std::uint16_t>(i + 1)));
  CHECK(relayListError(many).has_value());
  CHECK_THROWS(encodeRelayList(many));
  // transport 0x01 or 0x02, port != 0, host_length >= 1
  CHECK_THROWS(decodeRelayList(Bytes{0x01, 0x03, 0x1b, 0x58, 0x01, 'h'}));
  CHECK_THROWS(decodeRelayList(Bytes{0x01, 0x01, 0x00, 0x00, 0x01, 'h'}));
  CHECK_THROWS(decodeRelayList(Bytes{0x01, 0x01, 0x1b, 0x58, 0x00}));
  CHECK(decodeRelayList(Bytes{0x01, 0x02, 0x1b, 0x58, 0x01, 'h'}) == RelayList{udp("h", 7000)});
  // no two equal addresses
  CHECK_THROWS(decodeRelayList(Bytes{0x02, 0x01, 0x1b, 0x58, 0x01, 'h', 0x01, 0x1b, 0x58, 0x01, 'h'}));
  CHECK(decodeRelayList(Bytes{0x02, 0x01, 0x1b, 0x58, 0x01, 'h', 0x02, 0x1b, 0x58, 0x01, 'h'}).size() == 2);
  // truncated, trailing bytes
  CHECK_THROWS(decodeRelayList(ByteView(enc).first(enc.size() - 1)));
  CHECK_THROWS(decodeRelayList(concat({enc, Bytes{0}})));
  // The largest list: 16 addresses with 255-byte hosts, 4145 bytes.
  RelayList big;
  for (int i = 0; i < 16; ++i) big.push_back(tcp(std::string(255, 'a'), static_cast<std::uint16_t>(i + 1)));
  CHECK(relayListSize(big) == kMaxRelayListSize && encodeRelayList(big).size() == 4145);
  CHECK(decodeRelayList(encodeRelayList(big)) == big);
  CHECK_THROWS(encodeRelayAddress(tcp(std::string(256, 'a'))));
  // As the content of type 0x05: exactly a valid RelayList.
  CHECK(contentOk(0x05, enc));
  CHECK(!contentOk(0x05, concat({enc, Bytes{0}})));
  CHECK(!contentOk(0x05, Bytes{0x00}));
}

TEST("relay addresses in text: tcp:HOST:PORT, udp:HOST:PORT, IPv6 in brackets; host syntax") {
  CHECK(relayAddressText(tcp("relay.example")) == "tcp:relay.example:7000");
  CHECK(relayAddressText(udp("2001:db8::1")) == "udp:[2001:db8::1]:7001");
  CHECK(parseRelayAddressText("tcp:[2001:db8::1]:7000") == tcp("2001:db8::1"));
  CHECK(parseRelayAddressText("udp:192.0.2.1:1") == udp("192.0.2.1", 1));
  for (const char* bad : {"tcp:relay.example", "tcp:relay.example:0", "tcp:relay.example:65536", "tls:relay.example:1",
                          "tcp::1", "tcp:2001:db8::1:7000", "tcp:[2001:0db8::1]:7000", "tcp:[::ffff:192.0.2.1x]:1",
                          "tcp:relay..example:1", "tcp:-relay.example:1", "tcp:relay_example:1", "tcp: relay:1"})
    CHECK_MSG(([&] {
                try {
                  parseRelayAddressText(bad);
                  return false;
                } catch (const std::invalid_argument&) {
                  return true;
                }
              })(),
              bad);
  CHECK(!hostSyntaxError("a-b.example"));
  CHECK(hostSyntaxError(std::string(64, 'a') + ".example").has_value());  // label longer than 63
}

TEST("Contact: encoding, pqsm1: base64url text form without padding, strict parsing") {
  NodeId n{};
  n[0] = 0xAB;
  n[31] = 0xCD;
  const Contact c{S, n, {tcp("relay.example"), udp("relay.example")}};
  const Bytes enc = encodeContact(c);
  CHECK(enc == concat({Bytes{0x01}, Bytes(n.begin(), n.end()), encodeRelayList(c.relays)}));
  CHECK(decodeContact(enc) == c);
  const std::string t = contactText(c);
  CHECK(t.rfind("pqsm1:", 0) == 0);
  CHECK(t.find('=') == std::string::npos && t.find('+') == std::string::npos && t.find('/') == std::string::npos);
  CHECK(t.substr(6) == base64UrlEncode(enc));
  CHECK(parseContactText(t) == c);
  // Strict: other prefix, padding, whitespace, non-canonical last character.
  CHECK_THROWS(parseContactText("pqsm2:" + t.substr(6)));
  CHECK_THROWS(parseContactText("PQSM1:" + t.substr(6)));
  CHECK_THROWS(parseContactText(t + "="));
  CHECK_THROWS(parseContactText(t + " "));
  CHECK_THROWS(parseContactText(t.substr(0, t.size() - 1)));
  CHECK(base64UrlEncode(Bytes{0xff}) == "_w");
  CHECK(base64UrlDecode("_w") == Bytes{0xff});
  CHECK_THROWS(base64UrlDecode("_x"));  // non-zero trailing bits
  CHECK_THROWS(base64UrlDecode("_w=="));
  CHECK_THROWS(base64UrlDecode("A"));
  // Unassigned suite, invalid list, trailing bytes.
  Bytes bad = enc;
  bad[0] = 0x03;
  CHECK_THROWS(decodeContact(bad));
  CHECK_THROWS(decodeContact(concat({enc, Bytes{0}})));
  CHECK_THROWS(decodeContact(concat({Bytes{0x01}, Bytes(n.begin(), n.end()), Bytes{0x00}})));
}

TEST("retrieval messages: bodies, lengths, retrieve_signed_data") {
  NodeId n{};
  n[3] = 7;
  const Bytes rr = encodeRetrieveRequest(S, n);
  CHECK(rr.size() == 8 + 32 && rr[1] == 0x07 && decodeRetrieveRequestBody(ByteView(rr).subspan(8)) == n);
  CHECK_THROWS(decodeRetrieveRequestBody(ByteView(rr).subspan(9)));
  ChallengeValue c{};
  c[0] = 0x42;
  const Bytes ch = encodeChallenge(S, c);
  CHECK(ch.size() == 40 && ch[1] == 0x08 && decodeChallengeBody(ByteView(ch).subspan(8)) == c);
  const Bytes end = encodeRetrievalEnd(S, {3, 9});
  CHECK(end.size() == 16 && end[1] == 0x0A && endOf(end).batch == 3 && endOf(end).count == 9);
  CHECK_THROWS(decodeRetrievalEndBody(ByteView(end).subspan(9)));
  const Bytes ack = encodeRetrievalAck(S, 5);
  CHECK(ack.size() == 12 && ack[1] == 0x0B && decodeRetrievalAckBody(ByteView(ack).subspan(8)) == 5);
  CHECK_THROWS(decodeRetrievalAckBody(concat({Bytes(ack.begin() + 8, ack.end()), Bytes{0}})));
  const RelayAddress self = tcp("relay.test");
  const Bytes expect = concat({Bytes{'P', 'Q', 'S', 'M', '-', 'v', '1', '-', 'r', 'e', 't', 'r', 'i', 'e', 'v', 'e', 0x00, 0x01},
                               Bytes(n.begin(), n.end()), Bytes(c.begin(), c.end()), encodeRelayAddress(self)});
  CHECK(retrieveSignedData(S, n, c, self) == expect);
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob", {s});
    const Bytes r = bob->makeRetrieve(bob->nodeId(s), c, self);
    CHECK(r[1] == 0x09);
    const RetrieveBody b = decodeRetrieveBody(params(s), ByteView(r).subspan(8));
    CHECK(b.ik == bob->identityKey(s) && b.relay == self);
    CHECK(verify(s, b.ik, retrieveSignedData(s, bob->nodeId(s), c, self), b.signature));
    CHECK_THROWS(decodeRetrieveBody(params(s), ByteView(r).subspan(8, r.size() - 9)));
    // The structure only: an address that is no relay's address parses, and
    // the relay rejects it (it is not one of its own addresses).
    Bytes other = r;
    other[8 + params(s).Nik] = 0x07;
    CHECK(decodeRetrieveBody(params(s), ByteView(other).subspan(8)).relay.transport == 0x07);
  }
}

// ----------------------------------------------------- the relay table

TEST("relay table: a Contact replaces the list and keeps the sequence; a Relay List needs a greater sequence") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice", {s}), bob = w.node("bob", {s});
    const NodeId b1 = bob->nodeId(s), b2 = bob->addIdentityKey(s);
    w.publish(*bob, b1);
    w.publish(*bob, b2);
    const NodeId a = alice->nodeId(s);
    CHECK(!bob->peerRelays(s, a));
    // A Relay List to bob's second key with sequence 1, delivered last.
    const RelayList l1{tcp("one.example")}, l2{tcp("two.example")}, l3{tcp("three.example")};
    ValidBundle vb2 = w.bundleOf(*alice, s, b2);
    const Bytes early = alice->send(ContentType::kRelayList, encodeRelayList(l2), vb2);
    // Data (2) and a Relay List (3) to bob's first key.
    ValidBundle vb1 = w.bundleOf(*alice, s, b1);
    CHECK(accepted(bob->receive(alice->send(ContentType::kData, dataContent("1"), vb1))));
    const ReceiveResult rl = bob->receive(alice->send(ContentType::kRelayList, encodeRelayList(l1), vb1));
    const auto* acc = accepted(rl);
    CHECK(acc && acc->content_type == ContentType::kRelayList && acc->sequence == 3);
    auto pr = bob->peerRelays(s, a);
    CHECK(pr && pr->relays == l1 && pr->sequence == 3u);
    // The early one (sequence 1) is accepted with the other key, not recorded.
    CHECK(accepted(bob->receive(early)));
    CHECK(bob->peerRelays(s, a)->relays == l1 && bob->peerRelays(s, a)->sequence == 3u);
    // A Contact replaces the list, keeps the sequence.
    bob->addContact(Contact{s, a, l3});
    pr = bob->peerRelays(s, a);
    CHECK(pr && pr->relays == l3 && pr->sequence == 3u);
    // A greater sequence through the other key: recorded.
    CHECK(accepted(bob->receive(alice->send(ContentType::kRelayList, encodeRelayList(l2), vb2))));
    pr = bob->peerRelays(s, a);
    CHECK(pr && pr->relays == l2 && pr->sequence == 4u);
    // A Contact for an own key, an invalid list or an unsupported suite is refused.
    CHECK_THROWS(bob->addContact(Contact{s, b1, l1}));
    CHECK_THROWS(bob->addContact(Contact{s, a, {}}));
    // A Contact for a new N: no sequence.
    NodeId other{};
    other[0] = 9;
    bob->addContact(Contact{s, other, l1});
    CHECK(bob->peerRelays(s, other) && !bob->peerRelays(s, other)->sequence);
    CHECK(bob->relayTable(s).size() == 2);
  }
}

TEST("Relay List content: step 7 rejects an invalid RelayList; send refuses one") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice", {s}), bob = w.node("bob", {s});
    w.publish(*bob, s);
    ValidBundle vb = w.bundle(*alice, s, *bob);
    CHECK_THROWS(alice->send(ContentType::kRelayList, Bytes{0x00}, vb));
    const Identity id = identityFor("alice", s);
    const PrekeyRecord& spk = vb.signed_prekey;
    for (const Bytes& content : {Bytes{0x00}, Bytes{0x01, 0x01, 0x00, 0x00, 0x01, 'h'},
                                 concat({encodeRelayList({tcp("h")}), Bytes{0}}), Bytes{0x01, 0x01}}) {
      const Bytes m = craft(s, bob->nodeId(s), spk, innerSize(params(s), content.size()), [&](const Bytes& h, const Bytes& e) {
        return signedInner(id, s, h, e, 0x05, content, 1);
      });
      CHECK(stepOf(bob->receive(m)) == 7);
    }
    CHECK(!bob->peerRelays(s, alice->nodeId(s)));
    CHECK(bob->relayTable(s).empty());
  }
}

TEST("relay table: accepting a Rotation with a verified successor records N's list for it, without a sequence") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice", {s}), carol = w.node("carol", {s});
    const NodeId c0 = carol->nodeId(s);
    const RelayList list{tcp("carol.example")};
    alice->addContact(Contact{s, c0, list});
    alice->makeFetch(s, c0);  // concerns alice
    const NodeId c1 = carol->addIdentityKey(s);
    const Bytes rot = carol->makeRotation(c0, s, carol->identityKey(c1), carol->signSuccessorConsent(c1, s, c0));
    auto r = alice->processRetirement(rot);
    CHECK(std::holds_alternative<RetirementAccepted>(r));
    CHECK(std::get<RetirementAccepted>(r).successor_verified);
    auto pr = alice->peerRelays(s, c1);
    CHECK(pr && pr->relays == list && !pr->sequence);
    // An entry that exists for the successor is kept.
    World w2;
    auto bob = w2.node("bob", {s});
    bob->addContact(Contact{s, c0, list});
    bob->addContact(Contact{s, c1, {tcp("own.example")}});
    bob->makeFetch(s, c0);
    CHECK(std::holds_alternative<RetirementAccepted>(bob->processRetirement(rot)));
    CHECK(bob->peerRelays(s, c1)->relays == RelayList{tcp("own.example")});
  }
}

// --------------------------------------------------- relay: storing

TEST("relay: a Sealed Message only for a receiver with a Publish with a valid signed prekey in the last 30 days") {
  RelayWorld rw;
  auto alice = rw.w.node("alice", {S}), bob = rw.w.node("bob", {S});
  rw.publish(*bob, bob->nodeId(S));
  const Bytes m = rw.sealed(*alice, *bob, bob->nodeId(S), "x");
  // A relay that saw no Publish for bob.
  Relay other([n = rw.w.now] { return *n; });
  const auto r0 = other.handle(m);
  CHECK(r0.rejected && r0.reason.find("no Publish") != std::string::npos);
  // A Publish whose signed prekey record is invalid does not count.
  Bytes pub = bob->makePublish(S).front();
  pub[8 + params(S).Nik + 13] ^= 1;
  CHECK(!other.handle(pub).rejected);
  CHECK(other.handle(m).rejected);
  // Stored here; still 29 days later; not 30 days after the last Publish.
  CHECK(rw.relay.handle(m).stored_for == bob->nodeId(S));
  *rw.w.now += 29 * kDay;
  CHECK(!rw.relay.handle(m).rejected);
  *rw.w.now += kDay;
  rw.relay.tick();
  CHECK(rw.relay.handle(m).rejected);
  // Messages already stored stay until retrieved (no relay-to-relay forwarding, no expiry).
  CHECK(rw.relay.storedMessages(bob->nodeId(S)) == 2);
  // A new Publish (with a new, unexpired signed prekey): accepted again.
  bob->rotateSignedPrekey(S);
  rw.publish(*bob, bob->nodeId(S));
  CHECK(!rw.relay.handle(m).rejected);
}

TEST("relay: Fetch, Retrieve Request and Retrieve over an unverified datagram transport are rejected") {
  RelayWorld rw;
  auto bob = rw.w.node("bob", {S});
  rw.publish(*bob, bob->nodeId(S));
  for (const Bytes& m : {encodeFetch(S, bob->nodeId(S)), encodeRetrieveRequest(S, bob->nodeId(S)),
                         bob->makeRetrieve(bob->nodeId(S), ChallengeValue{}, rw.self)}) {
    const auto r = rw.relay.handle(m, Transport::kDatagram);
    CHECK(r.rejected && !r.reply && r.retirement.empty());
    CHECK(r.reason.find("datagram") != std::string::npos);
  }
  // Over a stream they belong to the retrieval exchange, not to handle().
  CHECK(rw.relay.handle(encodeRetrieveRequest(S, bob->nodeId(S))).rejected);
  CHECK(Relay::isRetrievalMessage(encodeRetrieveRequest(S, bob->nodeId(S))));
  CHECK(Relay::isRetrievalMessage(encodeRetrievalAck(S, 0)));
  CHECK(!Relay::isRetrievalMessage(encodeFetch(S, bob->nodeId(S))));
  // Messages that only relays send are rejected.
  CHECK(rw.relay.handle(encodeChallenge(S, ChallengeValue{})).rejected);
  CHECK(rw.relay.handle(encodeRetrievalEnd(S, {0, 0})).rejected);
  RelaySession sess;
  CHECK(rw.relay.handleRetrieval(sess, encodeChallenge(S, ChallengeValue{})).close);
}

// ---------------------------------------------------- relay: retrieval

TEST("retrieval: batch 0 is every stored message in order, then Retrieval End; the Ack deletes them") {
  for (Suite s : kSuites) {
    RelayWorld rw;
    auto alice = rw.w.node("alice", {s}), bob = rw.w.node("bob", {s});
    const NodeId b = bob->nodeId(s);
    rw.publish(*bob, b);
    std::vector<Bytes> sent;
    for (int i = 0; i < 3; ++i) {
      sent.push_back(rw.sealed(*alice, *bob, b, "m" + std::to_string(i)));
      CHECK(rw.relay.handle(sent.back()).stored_for == b);
    }
    RelaySession sess;
    auto out = rw.retrieve(sess, *bob, b);
    CHECK(!out.close && sess.retrieving);
    CHECK(out.frames.size() == 4);
    for (int i = 0; i < 3 && out.frames.size() == 4; ++i) CHECK(out.frames[i] == sent[i]);
    CHECK(endOf(out.frames.back()).batch == 0 && endOf(out.frames.back()).count == 3);
    for (int i = 0; i < 3; ++i) CHECK(accepted(bob->receive(out.frames[i])));
    // Nothing is deleted before the Ack.
    CHECK(rw.relay.storedMessages(b) == 3);
    // A later Retrieve Request on the connection is ignored.
    auto again = rw.relay.handleRetrieval(sess, encodeRetrieveRequest(s, b));
    CHECK(again.frames.empty() && !again.close);
    // An Ack of a batch that was not sent is ignored.
    CHECK(rw.relay.handleRetrieval(sess, encodeRetrievalAck(s, 1)).frames.empty());
    CHECK(rw.relay.storedMessages(b) == 3);
    rw.relay.handleRetrieval(sess, encodeRetrievalAck(s, 0));
    CHECK(rw.relay.storedMessages(b) == 0);
    // The same Ack again: ignored.
    auto dup = rw.relay.handleRetrieval(sess, encodeRetrievalAck(s, 0));
    CHECK(dup.frames.empty() && !dup.close);
  }
}

TEST("retrieval: later batches only after the previous Ack, only messages not yet sent on the connection") {
  RelayWorld rw;
  auto alice = rw.w.node("alice", {S}), bob = rw.w.node("bob", {S});
  const NodeId b = bob->nodeId(S);
  rw.publish(*bob, b);
  const Bytes m0 = rw.sealed(*alice, *bob, b, "0");
  rw.relay.handle(m0);
  RelaySession sess, other;
  auto out = rw.retrieve(sess, *bob, b);
  CHECK(out.frames.size() == 2);
  // A message arrives while batch 0 is not acknowledged: no batch yet.
  const Bytes m1 = rw.sealed(*alice, *bob, b, "1");
  rw.relay.handle(m1);
  CHECK(rw.relay.pollRetrieval(sess).empty());
  // The Ack of batch 0 brings batch 1 with only m1.
  auto b1 = rw.relay.handleRetrieval(sess, encodeRetrievalAck(S, 0));
  CHECK(b1.frames.size() == 2 && b1.frames[0] == m1 && endOf(b1.frames[1]).batch == 1 && endOf(b1.frames[1]).count == 1);
  CHECK(rw.relay.storedMessageList(b) == std::vector<Bytes>{m1});
  // A second connection retrieves what is stored: m1 (not yet acknowledged).
  auto o = rw.retrieve(other, *bob, b);
  CHECK(o.frames.size() == 2 && o.frames[0] == m1);
  // An Ack of batch 1 on the first connection deletes m1; batch 2 comes
  // only with new messages.
  CHECK(rw.relay.handleRetrieval(sess, encodeRetrievalAck(S, 1)).frames.empty());
  CHECK(rw.relay.storedMessages(b) == 0);
  CHECK(rw.relay.pollRetrieval(sess).empty());
  const Bytes m2 = rw.sealed(*alice, *bob, b, "2");
  rw.relay.handle(m2);
  auto b2 = rw.relay.pollRetrieval(sess);
  CHECK(b2.size() == 2 && b2[0] == m2 && endOf(b2[1]).batch == 2);
  // The other connection's batch 0 Ack deletes nothing more (m1 is gone) and
  // its batch 1 holds m2 only.
  auto o1 = rw.relay.handleRetrieval(other, encodeRetrievalAck(S, 0));
  CHECK(o1.frames.size() == 2 && o1.frames[0] == m2 && endOf(o1.frames[1]).batch == 1);
  CHECK(rw.relay.storedMessages(b) == 1);
}

TEST("retrieval: a Retrieve is rejected unless every check passes; the connection is closed") {
  for (Suite s : kSuites) {
    RelayWorld rw;
    auto alice = rw.w.node("alice", {s}), bob = rw.w.node("bob", {s}), eve = rw.w.node("eve", {s});
    const NodeId b = bob->nodeId(s);
    rw.publish(*bob, b);
    rw.relay.handle(rw.sealed(*alice, *bob, b, "secret"));
    auto rejectedWith = [&](const Relay::RetrievalOutput& o, const std::string& why) {
      return o.close && o.frames.empty() && o.reason.find(why) != std::string::npos;
    };
    // No Challenge on the connection.
    {
      RelaySession sess;
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, ChallengeValue{}, rw.self)), "no Challenge"));
    }
    // The relay field is not one of the relay's addresses.
    {
      RelaySession sess;
      const ChallengeValue c = rw.challenge(sess, s, b);
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c, tcp("other.example"))), "addresses"));
      CHECK(!sess.retrieving);
    }
    // The udp address of the relay is one of its addresses too.
    {
      RelaySession sess;
      const ChallengeValue c = rw.challenge(sess, s, b);
      CHECK(!rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c, udp("relay.test"))).close);
    }
    // ik of another Node Identifier than the Retrieve Request's.
    {
      RelaySession sess;
      const ChallengeValue c = rw.challenge(sess, s, b);
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, eve->makeRetrieve(eve->nodeId(s), c, rw.self)), "Node Identifier"));
    }
    // A signature over another challenge, and over another relay address.
    {
      RelaySession sess;
      const ChallengeValue c = rw.challenge(sess, s, b);
      ChallengeValue c2 = c;
      c2[0] ^= 1;
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c2, rw.self)), "signature"));
      RelaySession sess2;
      const ChallengeValue d = rw.challenge(sess2, s, b);
      Bytes r = bob->makeRetrieve(b, d, rw.self);
      r[r.size() - 1] ^= 1;
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess2, r), "signature"));
    }
    // A Challenge is single use: after a rejected Retrieve, the right one fails too.
    {
      RelaySession sess;
      const ChallengeValue c = rw.challenge(sess, s, b);
      rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c, tcp("other.example")));
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c, rw.self)), "used"));
    }
    // Only the last Challenge of the connection.
    {
      RelaySession sess;
      const ChallengeValue c1 = rw.challenge(sess, s, b);
      const ChallengeValue c2 = rw.challenge(sess, s, b);
      CHECK(c1 != c2);
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c1, rw.self)), "signature"));
    }
    // 60 seconds: answered at 59, not at 60.
    {
      RelaySession sess, sess2;
      const ChallengeValue c = rw.challenge(sess, s, b);
      const ChallengeValue c2 = rw.challenge(sess2, s, b);
      *rw.w.now += 59;
      CHECK(!rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c, rw.self)).close);
      *rw.w.now += 1;
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess2, bob->makeRetrieve(b, c2, rw.self)), "60 seconds"));
    }
    // A revoked Node Identifier: nothing is handed out.
    CHECK(rw.relay.handle(bob->signRevocation(s)).retired.has_value());
    {
      RelaySession sess;
      const ChallengeValue c = rw.challenge(sess, s, b);
      CHECK(rejectedWith(rw.relay.handleRetrieval(sess, bob->makeRetrieve(b, c, rw.self)), "revoked"));
    }
    CHECK(!rw.relay.handle(encodeFetch(s, b)).reply);
  }
}

TEST("retrieval: a rotated identity key retrieves with its own key; messages to it are still stored") {
  for (Suite s : kSuites) {
    RelayWorld rw;
    auto alice = rw.w.node("alice", {s}), carol = rw.w.node("carol", {s});
    const NodeId c0 = carol->nodeId(s);
    rw.publish(*carol, c0);
    const Bytes before = rw.sealed(*alice, *carol, c0, "before");
    const NodeId c1 = carol->addIdentityKey(s);
    const Bytes rot = carol->makeRotation(c0, s, carol->identityKey(c1), carol->signSuccessorConsent(c1, s, c0));
    carol->retire(rot);
    CHECK(rw.relay.handle(rot).retired.has_value());
    // A sender still holding a Bundle of c0 sends to it: stored.
    CHECK(rw.relay.handle(before).stored_for == c0);
    RelaySession sess;
    auto out = rw.retrieve(sess, *carol, c0);
    CHECK(!out.close && out.frames.size() == 2 && out.frames[0] == before);
    CHECK(accepted(carol->receive(before)));
  }
}

TEST("retrieval: the rate limit of Challenges per network source closes the connection") {
  RelayWorld rw;
  RelayLimits l;
  l.source_challenges_per_minute = 1;
  rw.relay.setLimits(l);
  RelaySession a, b;
  a.source = b.source = "203.0.113.9";
  CHECK(rw.relay.handleRetrieval(a, encodeRetrieveRequest(S, NodeId{})).frames.size() == 1);
  auto r = rw.relay.handleRetrieval(b, encodeRetrieveRequest(S, NodeId{}));
  CHECK(r.close && r.frames.empty());
}

TEST("retrieval: malformed retrieval messages close the connection") {
  RelayWorld rw;
  RelaySession sess;
  Bytes rr = encodeRetrieveRequest(S, NodeId{});
  rr.push_back(0);
  CHECK(rw.relay.handleRetrieval(sess, rr).close);
  RelaySession s2;
  Bytes ack = encodeRetrievalAck(S, 0);
  ack[8 + 3] = 0;
  ack.pop_back();
  CHECK(rw.relay.handleRetrieval(s2, ack).close);
}

TEST_MAIN()
