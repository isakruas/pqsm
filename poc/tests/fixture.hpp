// Shared fixtures for node and security tests.
#pragma once

#include <functional>
#include <memory>

#include "pqsm/node.hpp"
#include "pqsm/relay.hpp"
#include "harness.hpp"
#include "vectors.hpp"

namespace fx {
using namespace pqsm;

inline const std::vector<Suite> kSuites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};

// A world with a controllable clock, a relay and named deterministic nodes.
struct World {
  std::shared_ptr<std::uint64_t> now = std::make_shared<std::uint64_t>(vectors::kNow);
  Relay relay{[n = now] { return *n; }};
  std::unique_ptr<Node> node(const std::string& name, std::vector<Suite> suites = kSuites, bool deterministic = true) {
    Node::Options o;
    o.suites = std::move(suites);
    o.clock = [n = now] { return *n; };
    if (deterministic)
      o.test_seed = [name](const std::string& l, std::size_t k) { return vectors::testSeed(name, l, k); };
    return std::make_unique<Node>(std::move(o));
  }
  void publish(const Node& n, Suite s) {
    for (const Bytes& m : n.makePublish(s)) {
      auto r = relay.handle(m);
      CHECK_MSG(!r.rejected, r.reason);
    }
  }
  Bytes fetch(Suite s, const NodeId& id) {
    auto r = relay.handle(encodeFetch(s, id));
    CHECK(r.reply.has_value());
    return r.reply ? *r.reply : Bytes{};
  }
  ValidBundle bundle(Node& from, Suite s, const Node& to) {
    auto r = relay.handle(from.makeFetch(s, to.nodeId(s)));
    CHECK(r.reply.has_value());
    auto res = from.processBundle(r.reply ? *r.reply : Bytes{});
    if (auto* e = std::get_if<BundleRejected>(&res)) throw std::runtime_error("bundle rejected: " + e->reason);
    return std::get<ValidBundle>(res);
  }
};

inline const Rejected* rejected(const ReceiveResult& r) { return std::get_if<Rejected>(&r); }
inline const Accepted* accepted(const ReceiveResult& r) { return std::get_if<Accepted>(&r); }
inline int stepOf(const ReceiveResult& r) { return rejected(r) ? rejected(r)->step : 0; }

inline Bytes dataContent(const std::string& text) {
  DataContent d;
  d.data_id[0] = 0xDA;
  d.payload.assign(text.begin(), text.end());
  return encodeData(d);
}

// Builds a Sealed Message to `pk` whose Inner Message bytes are produced by
// `inner(header, enc)`; `inner_len` fixes body_length before encryption.
inline Bytes craft(Suite s, const NodeId& receiver, const PrekeyRecord& pk, std::size_t inner_len,
                   const std::function<Bytes(const Bytes& header, const Bytes& enc)>& inner) {
  const SuiteParams& p = params(s);
  auto body_len = static_cast<std::uint32_t>(37 + p.Nenc + inner_len + p.Nt);
  Bytes header = envelopeHeader(s, body_len, receiver, pk.kind, pk.prekey_id);
  auto snd = HpkeSender::setup(pk.prekey_pk, sealedInfo(s, receiver, pk.kind, pk.prekey_id));
  if (!snd) throw std::runtime_error("setup failed");
  Bytes in = inner(header, snd->enc());
  Bytes ct = snd->seal(header, in);
  Bytes out = header;
  out.insert(out.end(), snd->enc().begin(), snd->enc().end());
  out.insert(out.end(), ct.begin(), ct.end());
  return out;
}

// A correctly signed Inner Message from `id` (any mutation applied before signing).
inline Bytes signedInner(const Identity& id, Suite s, const Bytes& header, const Bytes& enc, std::uint8_t ct,
                         const Bytes& content, std::uint64_t seq) {
  InnerMessage m;
  m.content_type = ct;
  m.sender = computeNodeId(s, id.publicKey());
  m.sender_ik = id.publicKey();
  m.sequence = seq;
  m.content = content;
  m.signature = id.sign(messageSignedData(header, enc, ct, m.sender, m.sender_ik, seq, content));
  return encodeInner(params(s), m);
}

}  // namespace fx
