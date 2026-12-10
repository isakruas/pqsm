// In-process demo: two nodes and a relay exchange Data, Acknowledgment and
// Data Request messages over both prekey kinds, for every implemented suite.
#include <cstdio>
#include <map>
#include <stdexcept>
#include <string>

#include "pqsm/node.hpp"
#include "pqsm/relay.hpp"

using namespace pqsm;

namespace {

std::string shortId(const NodeId& id) { return toHex(ByteView(id).first(4)); }

struct Net {
  Relay relay;
  std::map<NodeId, Node*> online;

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
    for (auto& d : r.deliveries) return deliver(d.to, d.msg);
    throw std::runtime_error("not delivered (offline)");
  }
  Accepted deliver(const NodeId& to, const Bytes& msg) {
    auto res = online.at(to)->receive(msg);
    if (auto* rj = std::get_if<Rejected>(&res))
      throw std::runtime_error("rejected at step " + std::to_string(rj->step) + ": " + rj->reason);
    return std::get<Accepted>(res);
  }
};

const char* typeName(ContentType t) {
  switch (t) {
    case ContentType::kData: return "Data";
    case ContentType::kAck: return "Acknowledgment";
    case ContentType::kRequest: return "Data Request";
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
  for (const Node* n : {&alice, &bob})
    for (const Bytes& m : n->makePublish(s)) net.relay.handle(m);
  net.online[alice.nodeId(s)] = &alice;
  net.relay.setOnline(alice.nodeId(s));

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
  auto pending = net.relay.setOnline(bob.nodeId(s));
  Accepted a = net.deliver(bob.nodeId(s), pending.at(0));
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
}

}  // namespace

int main() {
  try {
    for (Suite s : {Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing}) runSuite(s);
    std::printf("suites 0x03 and 0x04: not implemented (no BoringSSL HPKE KEM for MLKEM768-P256 / MLKEM1024-P384)\n");
    std::printf("in-process demo: OK\n");
    return 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "demo failed: %s\n", e.what());
    return 1;
  }
}
