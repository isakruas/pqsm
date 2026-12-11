// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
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
  std::unique_ptr<Node> node(const std::string& name, std::vector<Suite> suites = kSuites, bool deterministic = true,
                             std::optional<std::vector<Suite>> identity_suites = std::nullopt) {
    Node::Options o;
    o.suites = std::move(suites);
    o.identity_suites = std::move(identity_suites);
    o.clock = [n = now] { return *n; };
    if (deterministic)
      o.test_seed = [name](const std::string& l, std::size_t k) { return vectors::testSeed(name, l, k); };
    return std::make_unique<Node>(std::move(o));
  }
  void publish(Node& n, const NodeId& key) {
    for (const Bytes& m : n.makePublish(key)) {
      auto r = relay.handle(m);
      CHECK_MSG(!r.rejected, r.reason);
    }
  }
  void publish(Node& n, Suite s) { publish(n, n.nodeId(s)); }
  Bytes fetch(Suite s, const NodeId& id) {
    auto r = relay.handle(encodeFetch(s, id));
    CHECK(r.reply.has_value());
    return r.reply ? *r.reply : Bytes{};
  }
  // `from` fetches the Bundle of `to` (suite s) and accepts it.
  ValidBundle bundleOf(Node& from, Suite s, const NodeId& to) {
    auto r = relay.handle(from.makeFetch(s, to));
    CHECK_MSG(r.reply.has_value(), r.reason);
    auto res = from.processBundle(r.reply ? *r.reply : Bytes{});
    if (auto* e = std::get_if<BundleRejected>(&res)) throw std::runtime_error("bundle rejected: " + e->reason);
    return std::get<ValidBundle>(res);
  }
  ValidBundle bundle(Node& from, Suite s, const Node& to) { return bundleOf(from, s, to.nodeId(s)); }
  // `from` sends a Data message to `to` (published at the relay), which
  // accepts it: `to` then has a peer record for `from`.
  void introduce(Node& from, Suite s, Node& to) {
    auto r = to.receive(from.send(ContentType::kData, encodeData(DataContent{}), bundle(from, s, to)));
    CHECK(std::holds_alternative<Accepted>(r));
  }
};

// The other implemented suite.
inline Suite otherSuite(Suite s) {
  return s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
}

// The identity key pair of the deterministic node `name` for suite `s`.
inline Identity identityFor(const std::string& name, Suite s) {
  std::string pre = "suite-0" + std::to_string(u8(s)) + "/";
  return Identity::fromSeeds(s, vectors::testSeed(name, pre + "identity/ed25519", 32),
                             vectors::testSeed(name, pre + "identity/mldsa65", 32));
}

// A Revocation of `id` (suite s), built without a Node.
inline RevocationBody revocationBody(const Identity& id, Suite s) {
  return {id.publicKey(), id.sign(revocationSignedData(s, computeNodeId(s, id.publicKey())))};
}
inline Bytes revocationOf(const Identity& id, Suite s) { return encodeRevocation(s, revocationBody(id, s)); }

// A Rotation of `old` (suite s) to `successor` (suite ns), built without a Node.
inline RotationBody rotationBody(const Identity& old, Suite s, const Identity& successor, Suite ns) {
  const NodeId nid = computeNodeId(s, old.publicKey());
  const NodeId new_nid = computeNodeId(ns, successor.publicKey());
  RotationBody b;
  b.ik = old.publicKey();
  b.new_suite = u8(ns);
  b.new_node_id = new_nid;
  b.successor = encodeSuccessor({successor.publicKey(), successor.sign(successorSignedData(u8(ns), new_nid, s, nid))});
  b.signature = old.sign(rotationSignedData(s, nid, b.new_suite, new_nid, b.successor));
  return b;
}
inline Bytes rotationOf(const Identity& old, Suite s, const Identity& successor, Suite ns) {
  return encodeRotation(s, rotationBody(old, s, successor, ns));
}
// A Rotation of `old` signed with `old` only: any new_suite byte, any
// new_node_id and any successor field (validity does not look at them).
inline Bytes rawRotation(const Identity& old, Suite s, std::uint8_t new_suite, const NodeId& new_node_id,
                         const Bytes& successor) {
  RotationBody b;
  b.ik = old.publicKey();
  b.new_suite = new_suite;
  b.new_node_id = new_node_id;
  b.successor = successor;
  b.signature = old.sign(rotationSignedData(s, computeNodeId(s, old.publicKey()), new_suite, new_node_id, successor));
  return encodeRotation(s, b);
}
inline RetirementStatus rotatedTo(const Bytes& rotation_msg) {
  return rotatedStatus(decodeRotationBody(params(static_cast<Suite>(rotation_msg[2])), ByteView(rotation_msg).subspan(8)));
}

inline const RetirementAccepted* retirementAccepted(const ReceiveResult& r) {
  return std::get_if<RetirementAccepted>(&r);
}
inline int ruleOf(const RetirementResult& r) {
  auto* e = std::get_if<RetirementRejected>(&r);
  return e ? e->rule : -1;
}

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

// A Sealed Message to prekey `pk` of `receiver` that carries a correctly
// signed Retirement Notice from `sender` with arbitrary `content`.
inline Bytes noticeFrom(const Identity& sender, Suite s, const NodeId& receiver, const PrekeyRecord& pk,
                        const Bytes& content, std::uint64_t seq) {
  return craft(s, receiver, pk, innerSize(params(s), content.size()), [&](const Bytes& header, const Bytes& enc) {
    return signedInner(sender, s, header, enc, 0x04, content, seq);
  });
}

}  // namespace fx
