// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// In-process demo: two nodes and a relay exchange Data, Acknowledgment and
// Data Request messages over both prekey kinds, for every implemented suite.
// Then one node replaces its identity key with a Rotation to a second key of
// the same suite, and the other revokes its key with a Revocation signed in
// advance. A last scenario rotates a suite 0x01 identity to a suite 0x02
// successor and shows the successor check at parties with and without
// suite 0x02.
#include <cstdio>
#include <map>
#include <stdexcept>
#include <string>

#include "pqsm/node.hpp"
#include "pqsm/relay.hpp"

using namespace pqsm;

namespace {

std::string shortId(const NodeId& id) { return toHex(ByteView(id).first(4)); }

const RelayAddress kRelayAddr{kRelayTransportTcp, 7400, "relay.example"};

struct Net {
  Relay relay{systemNow, SuiteSet::all(), RelayOptions{{}, {kRelayAddr}, 0}};
  std::map<NodeId, Node*> online;

  // Retrieval of the messages stored for `key` ("Retrieving Stored
  // Messages"): Retrieve Request, Challenge, Retrieve, batch 0, Retrieval
  // Ack. Returns batch 0.
  std::vector<Bytes> retrieve(const NodeId& key) {
    Node& n = *online.at(key);
    const Suite s = n.suiteOf(key);
    RelaySession session;
    auto ch = relay.handleRetrieval(session, encodeRetrieveRequest(s, key));
    if (ch.frames.size() != 1) throw std::runtime_error("no Challenge: " + ch.reason);
    auto b = relay.handleRetrieval(session, n.makeRetrieve(key, decodeChallengeBody(ByteView(ch.frames[0]).subspan(8)), kRelayAddr));
    if (b.close || b.frames.empty()) throw std::runtime_error("retrieval refused: " + b.reason);
    b.frames.pop_back();  // Retrieval End
    relay.handleRetrieval(session, encodeRetrievalAck(s, 0));
    return b.frames;
  }

  ValidBundle fetch(Node& from, Suite s, const NodeId& to) {
    auto r = relay.handle(from.makeFetch(s, to));
    if (!r.reply) throw std::runtime_error("relay did not answer");
    auto b = from.processBundle(*r.reply);
    if (auto* e = std::get_if<BundleRejected>(&b)) throw std::runtime_error("bundle rejected: " + e->reason);
    auto vb = std::get<ValidBundle>(b);
    std::printf("    fetched bundle of %s: %s\n", shortId(to).c_str(),
                vb.one_time_prekey ? "signed + one-time prekey" : "signed prekey only");
    return vb;
  }
  // Delivers through the relay; returns the recipient's acceptance.
  Accepted transmit(const Bytes& sealed) {
    auto r = relay.handle(sealed);
    if (r.rejected) throw std::runtime_error("relay rejected: " + r.reason);
    std::printf("    relay: %s (%zu bytes, prekey kind %u)\n", r.reason.c_str(), sealed.size(), sealed[40]);
    if (!r.stored_for || !online.count(*r.stored_for)) throw std::runtime_error("not delivered (offline)");
    const NodeId to = *r.stored_for;
    auto batch = retrieve(to);
    if (batch.empty()) throw std::runtime_error("nothing retrieved");
    return deliver(to, batch.back());
  }
  Accepted deliver(const NodeId& to, const Bytes& msg) {
    auto res = online.at(to)->receive(msg);
    if (auto* rj = std::get_if<Rejected>(&res))
      throw std::runtime_error("rejected at step " + std::to_string(rj->step) + ": " + rj->reason);
    return std::get<Accepted>(res);
  }
  void publish(Node& n, const NodeId& key) {
    for (const Bytes& m : n.makePublish(key))
      if (relay.handle(m).rejected) throw std::runtime_error("relay rejected a Publish");
  }
  void join(Node& n, const NodeId& key) {
    publish(n, key);
    online[key] = &n;
    retrieve(key);
  }
  void join(Node& n, Suite s) { join(n, n.nodeId(s)); }
  // A Retirement message sent to the relay by any party.
  void retireAtRelay(const Bytes& msg) {
    auto r = relay.handle(msg);
    if (!r.retired) throw std::runtime_error("relay rejected the Retirement message: " + r.reason);
    std::printf("    relay: %s\n", r.reason.c_str());
  }
  // A Fetch for a retired Node Identifier: the relay answers with the
  // Retirement message(s), which the node processes (receive step 2).
  RetirementStatus fetchRetired(Node& from, Suite s, const NodeId& to) {
    auto r = relay.handle(from.makeFetch(s, to));
    if (r.reply || r.retirement.empty()) throw std::runtime_error("expected Retirement messages, not a Bundle");
    std::printf("    relay: %s\n", r.reason.c_str());
    for (const Bytes& m : r.retirement) {
      auto res = from.receive(m);
      if (auto* rj = std::get_if<Rejected>(&res)) throw std::runtime_error("Retirement message rejected: " + rj->reason);
    }
    return from.retirementStatus(s, to);
  }
};

std::string statusName(const RetirementStatus& st) {
  switch (st.state) {
    case RetirementState::kActive: return "active";
    case RetirementState::kRevoked: return "revoked";
    case RetirementState::kRotated:
      return "rotated to " + shortId(st.new_node_id) + " (suite 0x0" + std::to_string(st.new_suite) + ")";
  }
  return "?";
}

// Runs `f` and returns the message of the exception it must throw.
template <typename F>
std::string refusal(F&& f) {
  try {
    f();
  } catch (const std::exception& e) {
    return e.what();
  }
  throw std::runtime_error("an operation that must be refused was not");
}

Bytes dataWith(const std::string& t) {
  DataContent d;
  d.data_id[0] = 0x07;
  d.payload.assign(t.begin(), t.end());
  return encodeData(d);
}

const char* typeName(ContentType t) {
  switch (t) {
    case ContentType::kData: return "Data";
    case ContentType::kAck: return "Acknowledgment";
    case ContentType::kRequest: return "Data Request";
    case ContentType::kRetirementNotice: return "Retirement Notice";
    case ContentType::kRelayList: return "Relay List";
  }
  return "?";
}

void runSuite(Suite s) {
  std::printf("== suite 0x%02x ==\n", u8(s));
  Net net;
  auto opts = [s] {
    Node::Options o;
    o.suites = {s};
    return o;
  };
  Node alice(opts()), bob(opts());
  bob.addOneTimePrekeys(s, 1);
  std::printf("  alice %s, bob %s\n", shortId(alice.nodeId(s)).c_str(), shortId(bob.nodeId(s)).c_str());
  // bob signs a Revocation when he generates his identity key and stores it
  // apart from the private key, without sending it (used in step 6).
  const Bytes bobRevocation = bob.presignRevocation(bob.nodeId(s));
  const Bytes bobPublish = bob.makePublish(s).front();
  for (Node* n : {&alice, &bob})
    for (const Bytes& m : n->makePublish(s)) net.relay.handle(m);
  net.online[alice.nodeId(s)] = &alice;
  net.retrieve(alice.nodeId(s));

  // 1. Data to bob (offline): stored by the relay, encrypted to the one-time prekey.
  std::printf("  alice -> bob: Data (bob offline)\n");
  DataContent d;
  d.data_id[0] = 0x01;
  std::string text = "hello bob";
  d.payload.assign(text.begin(), text.end());
  Bytes dataMsg = alice.send(ContentType::kData, encodeData(d), net.fetch(alice, s, bob.nodeId(s)));
  auto r = net.relay.handle(dataMsg);
  std::printf("    relay: %s\n", r.reason.c_str());
  net.online[bob.nodeId(s)] = &bob;
  auto stored = net.retrieve(bob.nodeId(s));
  Accepted a = net.deliver(bob.nodeId(s), stored.at(0));
  DataContent got = decodeData(a.content);
  std::printf("    bob accepted %s seq=%llu: \"%s\"\n", typeName(a.content_type), (unsigned long long)a.sequence,
              std::string(got.payload.begin(), got.payload.end()).c_str());
  if (a.content != encodeData(d)) throw std::runtime_error("content mismatch");

  // 2. Bob acknowledges (alice has no one-time prekeys: signed prekey).
  std::printf("  bob -> alice: Acknowledgment\n");
  AckContent ack{a.sequence, {}, static_cast<std::uint8_t>(AckStatus::kSuccess)};
  Bytes h = sha256(dataMsg);
  std::copy(h.begin(), h.end(), ack.message_hash.begin());
  Accepted a2 = net.transmit(bob.send(ContentType::kAck, encodeAck(ack), net.fetch(bob, s, a.sender)));
  std::printf("    alice accepted %s for seq %llu\n", typeName(a2.content_type),
              (unsigned long long)decodeAck(a2.content).acked_sequence);

  // 3. Alice requests data (bob's one-time prekey is used up: signed prekey).
  std::printf("  alice -> bob: Data Request\n");
  RequestContent q;
  q.data_id[0] = 0x42;
  Accepted a3 = net.transmit(alice.send(ContentType::kRequest, encodeRequest(q), net.fetch(alice, s, bob.nodeId(s))));
  std::printf("    bob accepted %s\n", typeName(a3.content_type));

  // 4. Bob answers with Data carrying the requested data_id; alice acknowledges it.
  std::printf("  bob -> alice: Data (answer)\n");
  DataContent ans;
  ans.data_id = decodeRequest(a3.content).data_id;
  std::string t2 = "the requested data";
  ans.payload.assign(t2.begin(), t2.end());
  Accepted a4 = net.transmit(bob.send(ContentType::kData, encodeData(ans), net.fetch(bob, s, a3.sender)));
  std::printf("    alice accepted %s with data_id %s\n", typeName(a4.content_type),
              toHex(ByteView(decodeData(a4.content).data_id).first(2)).c_str());
  std::printf("  alice -> bob: Acknowledgment\n");
  AckContent ack2{a4.sequence, {}, 0};
  Accepted a5 = net.transmit(alice.send(ContentType::kAck, encodeAck(ack2), net.fetch(alice, s, bob.nodeId(s))));
  std::printf("    bob accepted %s\n", typeName(a5.content_type));

  // 5. Rotation: alice replaces her identity key (planned replacement) with
  //    a second identity key of the same suite, which shares her retirement table.
  std::printf("  alice rotates her identity key\n");
  const NodeId aliceOld = alice.nodeId(s);
  const NodeId aliceNew = alice.addIdentityKey(s);
  net.join(alice, aliceNew);  // prekeys of the successor are published first
  Bytes consent = alice.signSuccessorConsent(aliceNew, s, aliceOld);
  Bytes rotation = alice.makeRotation(aliceOld, s, alice.identityKey(aliceNew), consent);
  alice.retire(rotation);  // applied to alice's own state before it is sent
  net.retireAtRelay(rotation);
  // The last message signed with the retired key: a Retirement Notice to bob.
  Accepted a6 =
      net.transmit(alice.send(aliceOld, ContentType::kRetirementNotice, rotation, net.fetch(alice, s, bob.nodeId(s))));
  if (!a6.retirement || a6.retirement->status.new_node_id != aliceNew || !a6.retirement->successor_verified)
    throw std::runtime_error("bob did not record the Rotation");
  std::printf("    bob accepted %s: %s is %s, successor verified\n", typeName(a6.content_type),
              shortId(a6.retirement->node_id).c_str(), statusName(a6.retirement->status).c_str());
  std::printf("    alice refuses to publish for the old key: %s\n", refusal([&] { alice.makePublish(aliceOld); }).c_str());
  std::printf("    alice refuses a second Rotation: %s\n",
              refusal([&] { alice.makeRotation(aliceOld, s, alice.identityKey(aliceNew), consent); }).c_str());
  alice.deletePrivateKeys(aliceOld);
  std::printf("    alice deleted the old identity private key\n");
  // carol never dealt with alice: she learns of the Rotation from the relay
  // and sends to the successor, a new recipient with its own Bundles.
  Node carol(opts());
  RetirementStatus seen = net.fetchRetired(carol, s, aliceOld);
  std::printf("    carol: alice is %s\n", statusName(seen).c_str());
  Accepted a7 = net.transmit(carol.send(ContentType::kData, dataWith("hello successor"), net.fetch(carol, s, seen.new_node_id)));
  if (a7.sender != carol.nodeId(s) || a7.receiver != aliceNew) throw std::runtime_error("unexpected sender or receiver");
  std::printf("    alice's successor key accepted %s from carol\n", typeName(a7.content_type));
  // Material for step 6: Bundles fetched, and a message sent, before bob is revoked.
  net.publish(carol, carol.nodeId(s));
  ValidBundle carolBundle = net.fetch(bob, s, carol.nodeId(s));
  ValidBundle bobBundle = net.fetch(carol, s, bob.nodeId(s));
  Bytes inTransit = carol.send(ContentType::kData, dataWith("sent before carol knew"), bobBundle);

  // 6. Revocation: bob's private key may be exposed. Any holder of the
  //    Revocation signed in advance can send it.
  std::printf("  bob's identity key is revoked\n");
  bob.retire(bobRevocation);  // applied before it is sent
  net.retireAtRelay(bobRevocation);
  bob.deletePrivateKeys(s);  // the identity key and every prekey private key
  auto pub = net.relay.handle(bobPublish);
  if (!pub.rejected) throw std::runtime_error("relay accepted a Publish of a revoked identity");
  std::printf("    relay: Publish with the revoked key REJECTED (%s)\n", pub.reason.c_str());
  auto late = net.relay.handle(inTransit);
  if (!late.rejected) throw std::runtime_error("relay forwarded to a revoked identity");
  std::printf("    relay: Sealed Message to bob REJECTED (%s)\n", late.reason.c_str());
  std::printf("    carol: bob is %s\n", statusName(net.fetchRetired(carol, s, bob.nodeId(s))).c_str());
  std::printf("    carol refuses to send to bob: %s\n",
              refusal([&] { carol.send(ContentType::kData, dataWith("x"), bobBundle); }).c_str());
  std::printf("    bob refuses to send: %s\n",
              refusal([&] { bob.send(ContentType::kData, dataWith("x"), carolBundle); }).c_str());
}

// A suite 0x01 identity is replaced by a suite 0x02 successor of the same
// node. A peer that supports suite 0x02 verifies the successor; a peer and a
// relay that support only suite 0x01 accept the same Rotation (validity does
// not depend on new_suite) but cannot verify the successor.
void runCrossSuite() {
  const Suite s1 = Suite::kEd25519_XWing, s2 = Suite::kMlDsa65Ed25519_XWing;
  std::printf("== cross-suite Rotation: suite 0x01 to suite 0x02 ==\n");
  Net net;
  Node::Options ho;
  ho.suites = {s1, s2};
  ho.identity_suites = std::vector<Suite>{s1};  // supports 0x02, no key of it yet
  Node holder(ho), peer(Node::Options{});
  Node::Options po;
  po.suites = {s1};
  Node peer01(po);
  net.join(holder, s1);
  net.join(peer, s1);
  net.join(peer, s2);
  net.join(peer01, s1);
  const NodeId old = holder.nodeId(s1);
  net.transmit(holder.send(ContentType::kData, dataWith("from the old identity"), net.fetch(holder, s1, peer.nodeId(s1))));
  net.transmit(holder.send(ContentType::kData, dataWith("from the old identity"), net.fetch(holder, s1, peer01.nodeId(s1))));
  const NodeId successor = holder.addIdentityKey(s2);
  net.join(holder, successor);
  Bytes consent = holder.signSuccessorConsent(successor, s1, old);
  Bytes rotation = holder.makeRotation(old, s2, holder.identityKey(successor), consent);
  holder.retire(rotation);
  net.retireAtRelay(rotation);
  Accepted a = net.transmit(holder.send(old, ContentType::kRetirementNotice, rotation, net.fetch(holder, s1, peer.nodeId(s1))));
  if (!a.retirement || a.retirement->status.new_node_id != successor || !a.retirement->successor_verified)
    throw std::runtime_error("peer did not record and verify the Rotation");
  std::printf("    peer: %s is %s, successor verified\n", shortId(a.retirement->node_id).c_str(),
              statusName(a.retirement->status).c_str());
  Accepted c = net.transmit(holder.send(old, ContentType::kRetirementNotice, rotation, net.fetch(holder, s1, peer01.nodeId(s1))));
  if (!c.retirement || c.retirement->status != a.retirement->status || c.retirement->successor_verified)
    throw std::runtime_error("peer01 must record the same status without verifying the successor");
  std::printf("    peer without suite 0x02: %s is %s, successor NOT verified\n", shortId(c.retirement->node_id).c_str(),
              statusName(c.retirement->status).c_str());
  holder.deletePrivateKeys(old);
  Accepted b = net.transmit(peer.send(ContentType::kData, dataWith("to the successor"),
                                      net.fetch(peer, static_cast<Suite>(a.retirement->status.new_suite),
                                                a.retirement->status.new_node_id)));
  std::printf("    the successor accepted %s in suite 0x%02x\n", typeName(b.content_type), u8(b.suite));
  // A relay that supports only suite 0x01 accepts the Rotation too.
  Relay relay01(systemNow, SuiteSet::of(s1));
  auto r = relay01.handle(rotation);
  if (r.rejected || !r.retired || r.retired->status != a.retirement->status)
    throw std::runtime_error("a relay without suite 0x02 must accept the Rotation");
  std::printf("    a relay that supports only suite 0x01: %s\n", r.reason.c_str());
}

}  // namespace

int main() {
  try {
    for (Suite s : {Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing}) runSuite(s);
    runCrossSuite();
    std::printf("in-process demo: OK\n");
    return 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "demo failed: %s\n", e.what());
    return 1;
  }
}
