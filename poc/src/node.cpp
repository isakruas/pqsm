#include "ecdp/node.hpp"

#include <chrono>
#include <limits>
#include <stdexcept>

namespace ecdp {

namespace {
constexpr std::uint64_t kThirtyDays = 30ull * 86400;  // retention of replaced signed prekeys
// A node gives its signed prekey a not_after at most 29 days ahead; validity
// allows 30, the extra day absorbing clock skew between node and validators.
constexpr std::uint64_t kMaxOwnSignedPrekeyLifetime = 29ull * 86400;

std::string label(Suite s, const std::string& what) {
  return "suite-0" + std::to_string(u8(s)) + "/" + what;
}
}  // namespace

std::uint64_t systemNow() {
  return static_cast<std::uint64_t>(
      std::chrono::duration_cast<std::chrono::seconds>(std::chrono::system_clock::now().time_since_epoch())
          .count());
}

Node::SuiteState& Node::st(Suite s) {
  auto it = state_.find(s);
  if (it == state_.end()) throw std::invalid_argument("suite not supported by this node");
  return it->second;
}
const Node::SuiteState& Node::st(Suite s) const {
  auto it = state_.find(s);
  if (it == state_.end()) throw std::invalid_argument("suite not supported by this node");
  return it->second;
}

Node::Node(Options opts) : opts_(std::move(opts)) {
  if (opts_.signed_prekey_lifetime > kMaxOwnSignedPrekeyLifetime)
    throw std::invalid_argument("signed prekey not_after must be at most 29 days in the future");
  for (Suite s : opts_.suites) {
    if (!suiteParams(u8(s))) throw std::invalid_argument("suite not implemented");
    suites_.insert(s);
    // Identity; a NodeID equal to ZERO_ID forces a new identity key pair.
    for (int attempt = 0;; ++attempt) {
      Identity id = [&] {
        if (!opts_.test_seed) return Identity::generate(s);
        std::string sfx = attempt ? "/" + std::to_string(attempt) : "";
        Bytes ed = opts_.test_seed(label(s, "identity/ed25519" + sfx), 32);
        Bytes ml = opts_.test_seed(label(s, "identity/mldsa65" + sfx), 32);
        Identity r = Identity::fromSeeds(s, ed, ml);
        cleanse(ed.data(), ed.size());
        cleanse(ml.data(), ml.size());
        return r;
      }();
      NodeId nid = computeNodeId(s, id.publicKey());
      if (nid == kZeroId) continue;
      SuiteState ss{std::move(id), nid, {}, {}, 0, 1, 0, {}, {}};
      state_.emplace(s, std::move(ss));
      break;
    }
    rotateSignedPrekey(s);
  }
}

Node::Prekey Node::makePrekey(Suite s, SuiteState& ss, PrekeyKind kind, std::uint64_t not_after) {
  std::uint32_t id = ss.next_prekey_id;
  if (id == std::numeric_limits<std::uint32_t>::max()) throw std::runtime_error("prekey_id space exhausted");
  ss.next_prekey_id++;
  KemKeyPair kp = [&] {
    if (!opts_.test_seed) return KemKeyPair::generate();
    Bytes ikm = opts_.test_seed(label(s, "prekey/" + std::to_string(id)), 32);
    KemKeyPair k = KemKeyPair::derive(ikm);  // HPKE DeriveKeyPair(ikm)
    cleanse(ikm.data(), ikm.size());
    return k;
  }();
  PrekeyRecord rec;
  rec.kind = static_cast<std::uint8_t>(kind);
  rec.prekey_id = id;
  rec.not_after = not_after;
  rec.prekey_pk = kp.publicKey();
  rec.signature =
      ss.identity.sign(prekeySignedData(s, ss.node_id, rec.kind, id, not_after, rec.prekey_pk), signMode());
  return Prekey{std::move(kp), std::move(rec), std::nullopt};
}

void Node::rotateSignedPrekey(Suite s) {
  SuiteState& ss = st(s);
  std::uint64_t now = opts_.clock();
  Prekey pk = makePrekey(s, ss, PrekeyKind::kSigned, now + opts_.signed_prekey_lifetime);
  if (ss.current_signed) ss.signed_pks.at(ss.current_signed).replaced_at = now;
  ss.current_signed = pk.record.prekey_id;
  ss.signed_pks.emplace(pk.record.prekey_id, std::move(pk));
}

std::vector<std::uint32_t> Node::addOneTimePrekeys(Suite s, std::size_t count) {
  SuiteState& ss = st(s);
  std::uint64_t now = opts_.clock();
  std::vector<std::uint32_t> ids;
  for (std::size_t i = 0; i < count; ++i) {
    Prekey pk = makePrekey(s, ss, PrekeyKind::kOneTime, now + opts_.one_time_prekey_lifetime);
    ids.push_back(pk.record.prekey_id);
    ss.one_time.emplace(pk.record.prekey_id, std::move(pk));
  }
  return ids;
}

void Node::expirePrekeys() {
  std::uint64_t now = opts_.clock();
  for (auto& [s, ss] : state_) {
    std::erase_if(ss.one_time, [&](const auto& kv) { return kv.second.record.not_after <= now; });
    std::erase_if(ss.used_remote_otpks, [&](const auto& kv) { return kv.second <= now; });
    std::erase_if(ss.signed_pks, [&](const auto& kv) {
      return kv.second.replaced_at && now - *kv.second.replaced_at >= kThirtyDays;
    });
  }
}

bool Node::holdsPrekey(Suite s, PrekeyKind k, std::uint32_t id) const {
  const SuiteState& ss = st(s);
  return k == PrekeyKind::kSigned ? ss.signed_pks.count(id) != 0 : ss.one_time.count(id) != 0;
}

const PrekeyRecord& Node::prekeyRecord(Suite s, PrekeyKind k, std::uint32_t id) const {
  const SuiteState& ss = st(s);
  return (k == PrekeyKind::kSigned ? ss.signed_pks : ss.one_time).at(id).record;
}

SecretBytes Node::prekeyPrivate(Suite s, PrekeyKind k, std::uint32_t id) const {
  const SuiteState& ss = st(s);
  return (k == PrekeyKind::kSigned ? ss.signed_pks : ss.one_time).at(id).key.privateKey();
}

std::optional<std::uint64_t> Node::lastSequence(Suite s, const NodeId& peer) const {
  const SuiteState& ss = st(s);
  auto it = ss.peers.find(peer);
  if (it == ss.peers.end()) return std::nullopt;
  return it->second.last_sequence;
}

std::vector<Bytes> Node::makePublish(Suite s) const {
  const SuiteState& ss = st(s);
  const SuiteParams& p = params(s);
  // body_length = Nik + 2 + (count + 1) * record <= 65535
  const std::size_t per = (kMaxPublishBody - p.Nik - 2) / prekeyRecordSize(p) - 1;
  std::vector<Bytes> out;
  auto it = ss.one_time.begin();
  do {
    PublishBody b;
    b.ik = ss.identity.publicKey();
    b.signed_prekey = ss.signed_pks.at(ss.current_signed).record;
    for (std::size_t i = 0; i < per && it != ss.one_time.end(); ++i, ++it) b.one_time_prekeys.push_back(it->second.record);
    out.push_back(encodePublish(s, b));
  } while (it != ss.one_time.end());
  return out;
}

Bytes Node::makeFetch(Suite s, const NodeId& target) {
  st(s);  // suite must be supported
  pending_fetches_.insert({s, target});
  return encodeFetch(s, target);
}

BundleResult Node::processBundle(ByteView msg) {
  SuiteSet supported;
  for (Suite x : suites_) supported.bits |= 1u << u8(x);
  OuterHeader h;
  BundleBody b;
  try {
    h = decodeHeader(msg, supported);
    if (h.type != MsgType::kBundle) return BundleRejected{"not a Bundle"};
    b = decodeBundleBody(params(h.suite), msg.subspan(8));
  } catch (const DecodeError& e) {
    return BundleRejected{std::string("malformed Bundle: ") + e.what()};
  }
  // A Bundle answers the Fetch for N = NodeID(suite, ik) with the Bundle's suite.
  const std::pair<Suite, NodeId> key{h.suite, computeNodeId(h.suite, b.ik)};
  if (!pending_fetches_.count(key)) return BundleRejected{"Bundle does not answer an outstanding Fetch"};
  BundleResult res = validateBundle(msg, key.second, key.first);
  // The Fetch stays outstanding until a Bundle answering it is accepted.
  if (std::holds_alternative<ValidBundle>(res)) pending_fetches_.erase(key);
  return res;
}

BundleResult Node::validateBundle(ByteView msg, const NodeId& requested, Suite suite) const {
  OuterHeader h;
  try {
    h = decodeHeader(msg, SuiteSet{[&] {
                       std::uint32_t b = 0;
                       for (Suite x : suites_) b |= 1u << u8(x);
                       return b;
                     }()});
  } catch (const DecodeError& e) {
    return BundleRejected{std::string("outer header: ") + e.what()};
  }
  if (h.type != MsgType::kBundle) return BundleRejected{"not a Bundle"};
  if (h.suite != suite) return BundleRejected{"suite differs from the Fetch"};
  const SuiteParams& p = params(suite);
  BundleBody b;
  try {
    b = decodeBundleBody(p, msg.subspan(8));
  } catch (const DecodeError& e) {
    return BundleRejected{e.what()};
  }
  NodeId nid = computeNodeId(suite, b.ik);
  if (nid != requested) return BundleRejected{"NodeID of ik differs from the requested NodeID"};
  std::uint64_t now = opts_.clock();
  if (b.signed_prekey.kind != 0x01) return BundleRejected{"signed prekey kind is not 0x01"};
  if (auto e = prekeyRecordError(suite, b.ik, nid, b.signed_prekey, now)) return BundleRejected{"signed prekey: " + *e};
  if (b.one_time_prekey) {
    if (b.one_time_prekey->kind != 0x02) return BundleRejected{"one-time prekey kind is not 0x02"};
    if (auto e = prekeyRecordError(suite, b.ik, nid, *b.one_time_prekey, now))
      return BundleRejected{"one-time prekey: " + *e};
  }
  return ValidBundle{suite, nid, std::move(b.ik), std::move(b.signed_prekey), std::move(b.one_time_prekey)};
}

Bytes Node::send(ContentType type, ByteView content, const ValidBundle& bundle) {
  const Suite s = bundle.suite;
  SuiteState& ss = st(s);
  const SuiteParams& p = params(s);
  const std::uint8_t ct = static_cast<std::uint8_t>(type);
  if (!contentLengthOk(ct, content.size())) throw std::invalid_argument("content_length violates content type");
  if (type == ContentType::kAck && content[40] > 0x02) throw std::invalid_argument("invalid Ack status");
  if (bundle.node_id == ss.node_id) throw std::invalid_argument("cannot send to self");
  std::uint64_t now = opts_.clock();

  // Step 2 of "Sending": the one-time prekey if there is one (and this node
  // has not already encrypted to it), otherwise the signed prekey.
  // Forget used one-time prekeys whose not_after has passed (MAY).
  std::erase_if(ss.used_remote_otpks, [&](const auto& kv) { return kv.second <= now; });
  const PrekeyRecord* pk = nullptr;
  if (bundle.one_time_prekey && bundle.one_time_prekey->not_after > now &&
      !ss.used_remote_otpks.count({bundle.node_id, bundle.one_time_prekey->prekey_id}))
    pk = &*bundle.one_time_prekey;
  else
    pk = &bundle.signed_prekey;
  if (!(pk->not_after > now)) throw std::runtime_error("prekey of the Bundle has expired");

  // Never send a sequence above 2^64 - 1; after sending 2^64 - 1 a new
  // identity key pair is required.
  if (ss.sequence == std::numeric_limits<std::uint64_t>::max())
    throw std::runtime_error("sequence counter exhausted: a new identity key pair is required");

  const std::size_t inner_len = innerSize(p, content.size());
  const std::uint64_t body_len = 37 + p.Nenc + inner_len + p.Nt;
  if (body_len > std::numeric_limits<std::uint32_t>::max()) throw std::invalid_argument("content too large");
  Bytes header = envelopeHeader(s, static_cast<std::uint32_t>(body_len), bundle.node_id, pk->kind, pk->prekey_id);
  Bytes info = sealedInfo(s, bundle.node_id, pk->kind, pk->prekey_id);

  const std::uint64_t seq = ss.sequence + 1;
  Bytes seed;
  if (opts_.test_seed) seed = opts_.test_seed(label(s, "ikmE/" + std::to_string(seq)), 64);
  auto sender = HpkeSender::setup(pk->prekey_pk, info,
                                  opts_.test_seed ? std::optional<ByteView>(ByteView(seed)) : std::nullopt);
  cleanse(seed.data(), seed.size());
  if (!sender) throw std::runtime_error("HPKE SetupBaseS failed (invalid prekey_pk)");
  ss.sequence = seq;

  InnerMessage m;
  m.content_type = ct;
  m.sender = ss.node_id;
  m.sender_ik = ss.identity.publicKey();
  m.sequence = seq;
  m.content.assign(content.begin(), content.end());
  m.signature = ss.identity.sign(
      messageSignedData(header, sender->enc(), ct, m.sender, m.sender_ik, seq, content), signMode());
  Bytes inner = encodeInner(p, m);
  Bytes ciphertext = sender->seal(header, inner);
  cleanse(inner.data(), inner.size());
  if (ciphertext.size() != inner_len + p.Nt) throw std::logic_error("unexpected ciphertext length");

  if (pk->kind == 0x02) ss.used_remote_otpks[{bundle.node_id, pk->prekey_id}] = pk->not_after;
  Bytes out = std::move(header);
  out.insert(out.end(), sender->enc().begin(), sender->enc().end());
  out.insert(out.end(), ciphertext.begin(), ciphertext.end());
  return out;
}

ReceiveResult Node::receive(ByteView msg) {
  // Step 1: Outer Header.
  SuiteSet supported;
  for (Suite x : suites_) supported.bits |= 1u << u8(x);
  OuterHeader h;
  try {
    h = decodeHeader(msg, supported);
  } catch (const DecodeError& e) {
    return Rejected{1, e.what()};
  }
  // Step 2: a Bundle is processed as such; any other non-Sealed type is rejected.
  if (h.type == MsgType::kBundle) {
    BundleResult br = processBundle(msg);
    if (auto* e = std::get_if<BundleRejected>(&br)) return Rejected{2, "Bundle rejected: " + e->reason};
    return std::get<ValidBundle>(std::move(br));
  }
  if (h.type != MsgType::kSealed) return Rejected{2, "message type is not accepted by a node"};

  const Suite s = h.suite;
  const SuiteParams& p = params(s);
  SuiteState& ss = st(s);
  ByteView body = msg.subspan(8);

  // Step 3: minimum body_length, then parse.
  if (body.size() < minSealedBody(p)) return Rejected{3, "body_length below minimum"};
  SealedBody sb;
  try {
    sb = decodeSealedBody(p, body);
  } catch (const DecodeError& e) {
    return Rejected{3, e.what()};
  }
  // Step 4: receiver.
  if (sb.receiver != ss.node_id) return Rejected{4, "receiver is not this node"};
  // Step 5: prekey lookup by kind and identifier.
  const Prekey* prekey = nullptr;
  if (sb.prekey_kind == 0x01) {
    auto it = ss.signed_pks.find(sb.prekey_id);
    if (it != ss.signed_pks.end()) prekey = &it->second;
  } else if (sb.prekey_kind == 0x02) {
    auto it = ss.one_time.find(sb.prekey_id);
    if (it != ss.one_time.end()) prekey = &it->second;
  }
  if (!prekey) return Rejected{5, "no prekey private key for prekey_kind/prekey_id"};
  // Step 6: OpenBase with info and aad = Envelope Header.
  Bytes info = sealedInfo(s, sb.receiver, sb.prekey_kind, sb.prekey_id);
  ByteView aad = msg.first(kEnvelopeHeaderLen);
  auto pt = openBase(prekey->key, sb.enc, info, aad, sb.ciphertext);
  if (!pt) return Rejected{6, "HPKE decryption failed"};
  // Step 7: minimum plaintext length, then parse the Inner Message.
  if (pt->size() < innerSize(p, 0)) return Rejected{7, "plaintext shorter than 45 + Nik + Nsig"};
  InnerMessage m;
  try {
    m = decodeInner(p, pt->view());
  } catch (const DecodeError& e) {
    return Rejected{7, e.what()};
  }
  pt->wipe();
  // Step 8: sender NodeID.
  if (m.sender != computeNodeId(s, m.sender_ik)) return Rejected{8, "sender is not the NodeID of sender_ik"};
  if (m.sender == kZeroId || m.sender == ss.node_id) return Rejected{8, "sender is ZERO_ID or this node"};
  // Step 9: signature.
  Bytes signed_data = messageSignedData(aad, sb.enc, m.content_type, m.sender, m.sender_ik, m.sequence, m.content);
  if (!verify(s, m.sender_ik, signed_data, m.signature)) return Rejected{9, "signature does not verify"};
  // Step 10: sequence.
  auto peer = ss.peers.find(m.sender);
  if (peer != ss.peers.end() && !(m.sequence > peer->second.last_sequence))
    return Rejected{10, "sequence not greater than last_sequence"};
  // Step 11: Acknowledgment status.
  if (m.content_type == 0x02 && m.content[40] > 0x02) return Rejected{11, "invalid Acknowledgment status"};
  // Step 11: rate limit on creating new peer records (read-only check).
  const std::uint64_t now = opts_.clock();
  auto inWindow = [&](std::uint64_t t) { return t + opts_.new_peer_window > now; };
  if (peer == ss.peers.end() && opts_.max_new_peers != 0 &&
      static_cast<std::size_t>(std::count_if(peer_creations_.begin(), peer_creations_.end(), inWindow)) >=
          opts_.max_new_peers)
    return Rejected{11, "new peer record rate limit exceeded"};

  // Step 12: accept. The only place where state changes. Peer records are
  // never deleted and last_sequence only increases (step 10).
  if (sb.prekey_kind == 0x02) ss.one_time.erase(sb.prekey_id);  // KemKeyPair dtor wipes the key
  if (peer == ss.peers.end()) {
    ss.peers.emplace(m.sender, Peer{m.sender_ik, m.sequence});
    if (opts_.max_new_peers != 0) {
      while (!peer_creations_.empty() && !inWindow(peer_creations_.front())) peer_creations_.pop_front();
      peer_creations_.push_back(now);
    }
  }
  else
    peer->second.last_sequence = m.sequence;
  return Accepted{m.sender, static_cast<ContentType>(m.content_type), std::move(m.content), s, m.sequence};
}

}  // namespace ecdp
