// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "vectors.hpp"

#include <sstream>
#include <stdexcept>

namespace pqsm::vectors {

Bytes testSeed(const std::string& node, const std::string& label, std::size_t n) {
  Bytes out;
  for (std::uint32_t i = 0; out.size() < n; ++i) {
    Writer w;
    w.str("PQSM-PoC-test-seed").u8(0).str(node).u8(0).str(label).u8(0).u32(i);
    Bytes h = sha256(w.out);
    out.insert(out.end(), h.begin(), h.end());
  }
  out.resize(n);
  return out;
}

std::unique_ptr<Node> deterministicNode(const std::string& name, std::vector<Suite> suites) {
  Node::Options o;
  o.suites = std::move(suites);
  o.clock = [] { return kNow; };
  o.test_seed = [name](const std::string& label, std::size_t n) { return testSeed(name, label, n); };
  return std::make_unique<Node>(std::move(o));
}

std::unique_ptr<Node> vectorBob(std::vector<Suite> suites) {
  auto bob = deterministicNode("bob", suites);
  for (Suite s : suites) bob->addOneTimePrekeys(s, 2);
  return bob;
}

Identity trentIdentity(Suite s) {
  return Identity::fromSeeds(s, testSeed("trent", "ed25519", 32), testSeed("trent", "mldsa65", 32));
}

Bytes trentRevocation(Suite s) {
  const Identity id = trentIdentity(s);
  const NodeId n = computeNodeId(s, id.publicKey());
  return encodeRevocation(s, RevocationBody{id.publicKey(), id.sign(revocationSignedData(s, n), SignMode::kDeterministic)});
}

Bytes trentRotation(Suite s, int which) {
  const Identity id = trentIdentity(s);
  RotationBody b;
  b.ik = id.publicKey();
  b.new_suite = u8(s);
  const Bytes nn = testSeed("trent-successor", std::to_string(which), 32);
  std::copy(nn.begin(), nn.end(), b.new_node_id.begin());
  b.successor = testSeed("trent-successor-field", std::to_string(which), 16);
  b.signature = id.sign(rotationSignedData(s, computeNodeId(s, b.ik), b.new_suite, b.new_node_id, b.successor),
                        SignMode::kDeterministic);
  return encodeRotation(s, b);
}

namespace {

// Minimal ordered JSON writer.
class Json {
 public:
  void open(const std::string& key, char c) {
    sep();
    if (!key.empty()) os_ << '"' << key << "\": ";
    os_ << c << '\n';
    ++depth_;
    first_ = true;
  }
  void close(char c) {
    --depth_;
    os_ << '\n';
    indent();
    os_ << c;
    first_ = false;
  }
  void str(const std::string& key, const std::string& v) {
    sep();
    if (!key.empty()) os_ << '"' << key << "\": ";
    os_ << '"' << v << '"';
  }
  void hex(const std::string& key, ByteView v) { str(key, toHex(v)); }
  void num(const std::string& key, std::uint64_t v) {
    sep();
    os_ << '"' << key << "\": " << v;
  }
  std::string done() { return os_.str() + "\n"; }

 private:
  void sep() {
    if (!first_) os_ << ",\n";
    if (depth_ > 0 || !first_) indent();
    first_ = false;
  }
  void indent() {
    for (int i = 0; i < depth_; ++i) os_ << "  ";
  }
  std::ostringstream os_;
  int depth_ = 0;
  bool first_ = true;
};

Bytes fetchBundle(Node& requester, Relay& relay, Suite s, const NodeId& target) {
  auto r = relay.handle(requester.makeFetch(s, target));
  if (!r.reply) throw std::runtime_error("relay did not answer the Fetch");
  return *r.reply;
}

ValidBundle checkBundle(Node& n, const Bytes& b) {
  auto res = n.processBundle(b);
  if (auto* e = std::get_if<BundleRejected>(&res)) throw std::runtime_error("bundle rejected: " + e->reason);
  return std::get<ValidBundle>(res);
}

void nodeJson(Json& j, const std::string& name, Suite s, const Node& n, const Bytes& publish) {
  j.open(name, '{');
  std::string pre = "suite-0" + std::to_string(u8(s)) + "/";
  j.hex("identity_seed_ed25519", testSeed(name, pre + "identity/ed25519", 32));
  if (params(s).hybrid_signature) j.hex("identity_seed_mldsa65", testSeed(name, pre + "identity/mldsa65", 32));
  j.hex("identity_public_key", n.identityKey(s));
  j.hex("node_id", view(n.nodeId(s)));
  j.open("prekeys", '[');
  auto one = [&](PrekeyKind k, std::uint32_t id) {
    const PrekeyRecord& r = n.prekeyRecord(s, k, id);
    j.open("", '{');
    j.num("kind", r.kind);
    j.num("prekey_id", r.prekey_id);
    j.num("not_after", r.not_after);
    j.hex("derive_key_pair_ikm", testSeed(name, pre + "prekey/" + std::to_string(id), 32));
    j.hex("private_key", n.prekeyPrivate(s, k, id).view());
    j.hex("public_key", r.prekey_pk);
    j.hex("signature", r.signature);
    Writer w;
    encodePrekeyRecord(w, params(s), r);
    j.hex("prekey_record", w.out);
    j.close('}');
  };
  one(PrekeyKind::kSigned, n.currentSignedPrekeyId(s));
  for (std::uint32_t id = 1; id < 16; ++id)
    if (n.holdsPrekey(s, PrekeyKind::kOneTime, id)) one(PrekeyKind::kOneTime, id);
  j.close(']');
  j.hex("publish", publish);
  j.close('}');
}

std::string seedPrefix(Suite s) { return "suite-0" + std::to_string(u8(s)) + "/"; }

// A Rotation of the identity of `old` for suite s to the identity of
// `successor` for `new_suite`.
struct RotationVector {
  std::string successor;
  Suite new_suite{};
  NodeId new_node_id{};
  Bytes message;
};

RotationVector makeRotationVector(Suite s, Node& old, const std::string& successor_name, Suite new_suite,
                                  const Node& successor) {
  Bytes consent = successor.signSuccessorConsent(successor.nodeId(new_suite), s, old.nodeId(s));
  Bytes msg = old.makeRotation(old.nodeId(s), new_suite, successor.identityKey(new_suite), consent);
  return {successor_name, new_suite, successor.nodeId(new_suite), std::move(msg)};
}

// The Rotation with everything that was signed.
void rotationJson(Json& j, const std::string& key, Suite s, const NodeId& nid, const RotationVector& rv) {
  RotationBody b = decodeRotationBody(params(s), ByteView(rv.message).subspan(8));
  if (rotationError(s, b) || !successorVerified(s, b, SuiteSet::all()))
    throw std::runtime_error("Rotation vector is not valid");
  const SuccessorBody succ = *decodeSuccessor(b.new_suite, b.successor);
  j.open(key, '{');
  j.str("successor_name", rv.successor);
  j.num("new_suite", b.new_suite);
  j.hex("new_identity_seed_ed25519", testSeed(rv.successor, seedPrefix(rv.new_suite) + "identity/ed25519", 32));
  if (params(rv.new_suite).hybrid_signature)
    j.hex("new_identity_seed_mldsa65", testSeed(rv.successor, seedPrefix(rv.new_suite) + "identity/mldsa65", 32));
  j.hex("new_identity_public_key", succ.new_ik);
  j.hex("new_node_id", view(b.new_node_id));
  j.hex("successor_signed_data", successorSignedData(b.new_suite, b.new_node_id, s, nid));
  j.hex("new_signature", succ.new_signature);
  j.hex("successor", b.successor);
  j.hex("successor_sha256", sha256(b.successor));
  j.hex("rotation_signed_data", rotationSignedData(s, nid, b.new_suite, b.new_node_id, b.successor));
  j.hex("signature", b.signature);
  j.hex("message", rv.message);
  j.close('}');
}

}  // namespace

std::string generate(std::vector<SuiteVectors>* out) {
  const std::vector<Suite> suites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};
  Json j;
  j.open("", '{');
  j.str("description", "PQSM deterministic test vectors (draft-ruas-pqsm), suites 0x01 and 0x02");
  j.str("generator", "poc/tools/gen_vectors.cpp (BoringSSL e03ce00244c9e38f60a52245d3c8a4e4669780ea)");
  j.str("seed_derivation",
        "seed(node,label,n) = first n bytes of SHA256(ASCII(PQSM-PoC-test-seed)||0x00||node||0x00||label||0x00||uint32(i)) for i=0,1,...");
  j.str("determinism",
        "identity: Ed25519 RFC 8032 seed, ML-DSA-65 FIPS 204 seed xi; prekeys: HPKE DeriveKeyPair(ikm) "
        "(draft-ietf-hpke-pq); encapsulation: X-Wing EncapsDerand with ikmE = ML-KEM m (32) || X25519 "
        "ephemeral secret (32); ML-DSA deterministic variant (rnd = 0^32), used for vectors only");
  j.num("now", kNow);
  j.open("suites", '[');
  for (Suite s : suites) {
    SuiteVectors v;
    v.suite = s;
    auto alice = deterministicNode("alice", {s});
    auto bob = vectorBob({s});
    Relay relay([] { return kNow; });
    v.publish_alice = alice->makePublish(s).front();
    v.publish_bob = bob->makePublish(s).front();
    if (relay.handle(v.publish_alice).rejected || relay.handle(v.publish_bob).rejected)
      throw std::runtime_error("relay rejected a Publish");

    struct Msg {
      std::string name;
      std::string from, to;
      Bytes sealed;
      Bytes inner;
    };
    std::vector<Msg> msgs;
    auto sendAndCheck = [&](Node& from, const std::string& fname, Node& to, const std::string& tname,
                            const Bytes& bundle, ContentType ct, const Bytes& content, const std::string& name) {
      ValidBundle vb = checkBundle(from, bundle);
      Bytes sealed = from.send(ct, content, vb);
      // Decrypt with the recipient's prekey before it is deleted, for the vector.
      ByteView sv(sealed);
      std::uint8_t kind = sv[40];
      std::uint32_t id = (std::uint32_t(sv[41]) << 24) | (std::uint32_t(sv[42]) << 16) | (std::uint32_t(sv[43]) << 8) | sv[44];
      KemKeyPair sk = KemKeyPair::fromPrivate(to.prekeyPrivate(s, static_cast<PrekeyKind>(kind), id).view());
      const SuiteParams& p = params(s);
      auto pt = openBase(sk, sv.subspan(45, p.Nenc), sealedInfo(s, to.nodeId(s), kind, id), sv.first(45),
                         sv.subspan(45 + p.Nenc));
      if (!pt) throw std::runtime_error("vector does not decrypt");
      auto res = to.receive(sealed);
      if (auto* r = std::get_if<Rejected>(&res))
        throw std::runtime_error("vector rejected at step " + std::to_string(r->step) + ": " + r->reason);
      auto& acc = std::get<Accepted>(res);
      if (acc.content != content || acc.sender != from.nodeId(s)) throw std::runtime_error("delivered content differs");
      if ((ct == ContentType::kRetirementNotice) != acc.retirement.has_value())
        throw std::runtime_error("Retirement Notice was not applied");
      msgs.push_back({name, fname, tname, sealed, Bytes(pt->data(), pt->data() + pt->size())});
      return sealed;
    };

    v.bundle_bob_1 = fetchBundle(*alice, relay, s, bob->nodeId(s));
    DataContent data;
    Bytes did = testSeed("alice", "data_id", 32);
    std::copy(did.begin(), did.end(), data.data_id.begin());
    std::string text = "Hello Bob, this is a PQSM Data message.";
    data.payload.assign(text.begin(), text.end());
    v.sealed_data = sendAndCheck(*alice, "alice", *bob, "bob", v.bundle_bob_1, ContentType::kData, encodeData(data), "data");

    v.bundle_bob_2 = fetchBundle(*alice, relay, s, bob->nodeId(s));
    RequestContent req;
    Bytes rid = testSeed("alice", "requested_data_id", 32);
    std::copy(rid.begin(), rid.end(), req.data_id.begin());
    v.sealed_request = sendAndCheck(*alice, "alice", *bob, "bob", v.bundle_bob_2, ContentType::kRequest,
                                    encodeRequest(req), "request");

    v.bundle_alice = fetchBundle(*bob, relay, s, alice->nodeId(s));
    AckContent ack;
    ack.acked_sequence = 1;
    Bytes h = sha256(v.sealed_data);
    std::copy(h.begin(), h.end(), ack.message_hash.begin());
    ack.status = 0x00;
    v.sealed_ack = sendAndCheck(*bob, "bob", *alice, "alice", v.bundle_alice, ContentType::kAck, encodeAck(ack), "ack");

    // Retirement of alice's identity. carol is the successor in the same
    // suite, dave the successor in the other implemented suite.
    const Suite other = s == Suite::kEd25519_XWing ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
    auto carol = deterministicNode("carol", {s});
    auto dave = deterministicNode("dave", {other});
    v.revocation = alice->signRevocation(s);
    const RotationVector rot = makeRotationVector(s, *alice, "carol", s, *carol);
    const RotationVector rot_cross = makeRotationVector(s, *alice, "dave", other, *dave);
    v.rotation = rot.message;
    v.rotation_cross_suite = rot_cross.message;

    // alice retires with the Rotation to carol: she sends it to the relay
    // and, with the retired key, to bob in a Retirement Notice.
    alice->retire(v.rotation);
    if (!relay.handle(v.rotation).retired) throw std::runtime_error("relay rejected the Rotation");
    v.sealed_notice_rotation =
        sendAndCheck(*alice, "alice", *bob, "bob", fetchBundle(*alice, relay, s, bob->nodeId(s)),
                     ContentType::kRetirementNotice, v.rotation, "retirement_notice_rotation");
    if (bob->retirementStatus(s, alice->nodeId(s)) != rotatedStatus(decodeRotationBody(params(s), ByteView(v.rotation).subspan(8))))
      throw std::runtime_error("bob did not record the Rotation");
    // Later the Revocation that alice signed in advance is sent by carol.
    v.sealed_notice_revocation =
        sendAndCheck(*carol, "carol", *bob, "bob", fetchBundle(*carol, relay, s, bob->nodeId(s)),
                     ContentType::kRetirementNotice, v.revocation, "retirement_notice_revocation");
    if (bob->retirementStatus(s, alice->nodeId(s)) != revokedStatus())
      throw std::runtime_error("bob did not record the Revocation");

    // Fresh copies of the nodes for the identity/prekey listing (the
    // exchanged ones deleted the used one-time prekeys).
    auto alice0 = deterministicNode("alice", {s});
    auto bob0 = vectorBob({s});

    j.open("", '{');
    j.num("suite", u8(s));
    j.num("kem_id", kKemXWing);
    j.num("kdf_id", kKdfHkdfSha256);
    j.num("aead_id", kAeadChaCha20Poly1305);
    j.open("nodes", '{');
    nodeJson(j, "alice", s, *alice0, v.publish_alice);
    nodeJson(j, "bob", s, *bob0, v.publish_bob);
    j.close('}');
    j.open("bundles", '{');
    j.hex("bob_first_fetch", v.bundle_bob_1);
    j.hex("bob_second_fetch", v.bundle_bob_2);
    j.hex("alice_fetch_no_one_time_prekey", v.bundle_alice);
    j.close('}');
    j.open("messages", '[');
    const SuiteParams& p = params(s);
    for (const auto& m : msgs) {
      ByteView sv(m.sealed);
      std::uint8_t kind = sv[40];
      std::uint32_t id = (std::uint32_t(sv[41]) << 24) | (std::uint32_t(sv[42]) << 16) | (std::uint32_t(sv[43]) << 8) | sv[44];
      NodeId recv;
      std::copy_n(sv.begin() + 8, 32, recv.begin());
      InnerMessage im = decodeInner(p, m.inner);
      j.open("", '{');
      j.str("name", m.name);
      j.str("from", m.from);
      j.str("to", m.to);
      j.num("content_type", im.content_type);
      j.num("sequence", im.sequence);
      j.num("prekey_kind", kind);
      j.num("prekey_id", id);
      j.hex("ikmE", testSeed(m.from, "suite-0" + std::to_string(u8(s)) + "/ikmE/" + std::to_string(im.sequence), 64));
      j.hex("info", sealedInfo(s, recv, kind, id));
      j.hex("aad", sv.first(45));
      j.hex("enc", sv.subspan(45, p.Nenc));
      j.hex("content", im.content);
      j.hex("inner_message", m.inner);
      j.hex("ciphertext", sv.subspan(45 + p.Nenc));
      j.hex("sealed_message", m.sealed);
      j.close('}');
    }
    j.close(']');
    j.open("retirement", '{');
    j.str("retired", "alice");
    j.hex("node_id", view(alice->nodeId(s)));
    {
      RevocationBody rb = decodeRevocationBody(p, ByteView(v.revocation).subspan(8));
      if (revocationError(s, rb)) throw std::runtime_error("Revocation vector is not valid");
      j.open("revocation", '{');
      j.hex("revocation_signed_data", revocationSignedData(s, alice->nodeId(s)));
      j.hex("signature", rb.signature);
      j.hex("message", v.revocation);
      j.close('}');
    }
    rotationJson(j, "rotation", s, alice->nodeId(s), rot);
    rotationJson(j, "rotation_cross_suite", s, alice->nodeId(s), rot_cross);
    j.close('}');
    j.close('}');
    if (out) out->push_back(std::move(v));
  }
  j.close(']');
  j.close('}');
  return j.done();
}

}  // namespace pqsm::vectors
