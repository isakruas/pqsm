// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/node.hpp"


#include <algorithm>
#include <chrono>
#include <limits>
#include <stdexcept>

namespace pqsm {

namespace {
// Retention of replaced or expired signed prekeys, and of the private keys of
// a retired identity key.
constexpr std::uint64_t kThirtyDays = 30ull * 86400;

std::uint64_t addSat(std::uint64_t a, std::uint64_t b) {
  return a > std::numeric_limits<std::uint64_t>::max() - b ? std::numeric_limits<std::uint64_t>::max() : a + b;
}

std::string suitePrefix(Suite s) { return "suite-0" + std::to_string(u8(s)) + "/"; }
}  // namespace

std::uint64_t systemNow() {
  return static_cast<std::uint64_t>(
      std::chrono::duration_cast<std::chrono::seconds>(std::chrono::system_clock::now().time_since_epoch())
          .count());
}

// ------------------------------------------------------------------ state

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

Node::KeyState* Node::findOwn(Suite s, const NodeId& n) {
  auto it = state_.find(s);
  if (it == state_.end()) return nullptr;
  auto k = it->second.keys.find(n);
  return k == it->second.keys.end() ? nullptr : &k->second;
}
const Node::KeyState* Node::findOwn(Suite s, const NodeId& n) const {
  return const_cast<Node*>(this)->findOwn(s, n);
}

Node::KeyState& Node::ks(const NodeId& key) {
  for (auto& [s, ss] : state_)
    if (auto it = ss.keys.find(key); it != ss.keys.end()) return it->second;
  throw std::invalid_argument("not an identity key of this node");
}
const Node::KeyState& Node::ks(const NodeId& key) const { return const_cast<Node*>(this)->ks(key); }

void Node::checkOptions() const {
  if (opts_.signed_prekey_lifetime > kMaxOwnPrekeyLifetime || opts_.one_time_prekey_lifetime > kMaxOwnPrekeyLifetime)
    throw std::invalid_argument("a prekey not_after must be at most 29 days in the future");
  if (opts_.signed_prekey_lifetime == 0 || opts_.one_time_prekey_lifetime == 0)
    throw std::invalid_argument("a prekey lifetime must be positive");
}

Node::Node(Options opts) : opts_(std::move(opts)) {
  checkOptions();
  for (Suite s : opts_.suites) {
    if (!suiteParams(u8(s))) throw std::invalid_argument("suite is not one of the suites of the specification");
    suites_.insert(s);
    state_[s];
  }
  for (Suite s : opts_.identity_suites ? *opts_.identity_suites : opts_.suites) addIdentityKey(s);
}

SuiteSet Node::supportedSuites() const {
  SuiteSet supported;
  for (Suite x : suites_) supported.add(x);
  return supported;
}

Node::KeyState& Node::createKey(Suite s) {
  SuiteState& ss = st(s);
  // Deterministic labels: the first key of a suite keeps the labels of the
  // published test vectors; later keys get their own.
  const std::string prefix =
      ss.order.empty() ? suitePrefix(s) : suitePrefix(s) + "key-" + std::to_string(ss.order.size()) + "/";
  // A Node Identifier equal to ZERO_ID forces a new identity key pair.
  for (int attempt = 0;; ++attempt) {
    Identity id = [&] {
      if (!opts_.test_seed) return Identity::generate(s);
      std::string sfx = attempt ? "/" + std::to_string(attempt) : "";
      Bytes ed = opts_.test_seed(prefix + "identity/ed25519" + sfx, 32);
      Bytes ml = opts_.test_seed(prefix + "identity/mldsa65" + sfx, 32);
      Identity r = Identity::fromSeeds(s, ed, ml);
      cleanse(ed.data(), ed.size());
      cleanse(ml.data(), ml.size());
      return r;
    }();
    NodeId nid = computeNodeId(s, id.publicKey());
    if (nid == kZeroId || ss.keys.count(nid)) continue;
    KeyState k{s, std::move(id), nid, prefix, {}, {}, 0, 1, 0, {}, {}, std::nullopt, {}, false, opts_.clock(), {}, {}};
    ss.order.push_back(nid);
    return ss.keys.emplace(nid, std::move(k)).first->second;
  }
}

NodeId Node::addIdentityKey(Suite s) {
  KeyState& k = createKey(s);
  rotateSignedPrekey(k.node_id);
  return k.node_id;
}

std::vector<NodeId> Node::ownNodeIds(Suite s) const { return st(s).order; }
bool Node::isOwnNodeId(Suite s, const NodeId& n) const { return findOwn(s, n) != nullptr; }
bool Node::hasIdentityKey(Suite s) const { return !st(s).order.empty(); }
const NodeId& Node::nodeId(Suite s) const {
  const SuiteState& ss = st(s);
  if (ss.order.empty()) throw std::invalid_argument("the node has no identity key of this suite");
  return ss.order.front();
}
Suite Node::suiteOf(const NodeId& key) const { return ks(key).suite; }
const Bytes& Node::identityKey(const NodeId& key) const { return ks(key).identity.publicKey(); }

bool Node::keyDeletionDue(const KeyState& k) const {
  if (!k.own.since) return false;
  const std::uint64_t now = opts_.clock();
  return now >= *k.own.since && now - *k.own.since >= kThirtyDays;
}

const Identity& Node::signingIdentity(const KeyState& k) const {
  if (k.forgotten || !k.identity.hasPrivateKey()) throw std::logic_error("identity private key has been deleted");
  // MUST be deleted no later than 30 days after the key was retired.
  if (keyDeletionDue(k)) throw std::logic_error("key was retired 30 days ago: its private key must be deleted");
  return k.identity;
}

// --------------------------------------------------------------- prekeys

Node::Prekey Node::makePrekey(KeyState& k, PrekeyKind kind, std::uint64_t not_after) {
  // A retired identity key signs no Prekey Record.
  if (k.own.retired) throw std::logic_error("identity key is retired: it signs no Prekey Record");
  const Identity& identity = signingIdentity(k);
  std::uint32_t id = k.next_prekey_id;
  if (id == std::numeric_limits<std::uint32_t>::max())
    throw std::runtime_error("prekey_id space exhausted: replace the identity key with a Rotation");
  k.next_prekey_id++;
  KemKeyPair kp = [&] {
    if (!opts_.test_seed) return KemKeyPair::generate();
    Bytes ikm = opts_.test_seed(k.seed_prefix + "prekey/" + std::to_string(id), 32);
    KemKeyPair r = KemKeyPair::derive(ikm);  // HPKE DeriveKeyPair(ikm)
    cleanse(ikm.data(), ikm.size());
    return r;
  }();
  PrekeyRecord rec;
  rec.kind = static_cast<std::uint8_t>(kind);
  rec.prekey_id = id;
  rec.not_after = not_after;
  rec.prekey_pk = kp.publicKey();
  rec.signature =
      identity.sign(prekeySignedData(k.suite, k.node_id, rec.kind, id, not_after, rec.prekey_pk), signMode());
  return Prekey{std::move(kp), std::move(rec), std::nullopt, opts_.clock()};
}

void Node::rotateSignedPrekey(const NodeId& key) {
  expirePrekeys();
  KeyState& k = ks(key);
  const std::uint64_t now = opts_.clock();
  Prekey pk = makePrekey(k, PrekeyKind::kSigned, now + opts_.signed_prekey_lifetime);
  if (auto cur = k.signed_pks.find(k.current_signed); cur != k.signed_pks.end()) cur->second.replaced_at = now;
  k.current_signed = pk.record.prekey_id;
  k.signed_pks.emplace(pk.record.prekey_id, std::move(pk));
}

std::vector<std::uint32_t> Node::addOneTimePrekeys(const NodeId& key, std::size_t count) {
  expirePrekeys();
  KeyState& k = ks(key);
  const std::uint64_t now = opts_.clock();
  std::vector<std::uint32_t> ids;
  for (std::size_t i = 0; i < count; ++i) {
    Prekey pk = makePrekey(k, PrekeyKind::kOneTime, now + opts_.one_time_prekey_lifetime);
    ids.push_back(pk.record.prekey_id);
    k.one_time.emplace(pk.record.prekey_id, std::move(pk));
  }
  return ids;
}

bool Node::expirePrekeys() {
  const std::uint64_t now = opts_.clock();
  std::size_t erased = 0;
  for (auto& [s, ss] : state_) {
    for (auto& [id, k] : ss.keys) {
      if (keyDeletionDue(k) && (k.identity.hasPrivateKey() || !k.signed_pks.empty() || !k.one_time.empty())) {
        // 30 days after the first Retirement message: the identity private
        // key and every prekey private key.
        k.identity.deletePrivateKey();
        k.signed_pks.clear();
        k.one_time.clear();
        ++erased;
      }
      // A one-time prekey private key no later than two days after its
      // not_after (a message sent just before it can still be retrieved).
      erased += std::erase_if(k.one_time, [&](const auto& kv) {
        return now >= addSat(kv.second.record.not_after, kOneTimePrekeyGrace);
      });
      // A signed prekey private key no later than 30 days after it was
      // replaced and no later than 30 days after its not_after.
      erased += std::erase_if(k.signed_pks, [&](const auto& kv) {
        const Prekey& p = kv.second;
        return (p.replaced_at && now >= addSat(*p.replaced_at, kThirtyDays)) ||
               now >= addSat(p.record.not_after, kThirtyDays);
      });
    }
    // MAY forget a used one-time prekey after its not_after.
    erased += std::erase_if(ss.used_one_time, [&](const auto& kv) { return kv.second <= now; });
    // A held Bundle whose signed prekey expired can no longer be used.
    erased += std::erase_if(ss.held, [&](const HeldBundle& h) { return h.bundle.signed_prekey.not_after <= now; });
    if (opts_.fetch_timeout) {
      for (auto it = ss.fetches.begin(); it != ss.fetches.end();) {
        auto& q = it->second;
        while (!q.empty() && now >= addSat(q.front(), opts_.fetch_timeout)) {
          q.pop_front();
          ++erased;
        }
        it = q.empty() ? ss.fetches.erase(it) : std::next(it);
      }
    }
  }
  return erased != 0;
}

std::optional<std::uint64_t> Node::nextDeadline() const {
  std::optional<std::uint64_t> d;
  auto at = [&](std::uint64_t t) {
    if (!d || t < *d) d = t;
  };
  for (const auto& [s, ss] : state_) {
    for (const auto& [id, k] : ss.keys) {
      if (k.own.since && (k.identity.hasPrivateKey() || !k.signed_pks.empty() || !k.one_time.empty()))
        at(addSat(*k.own.since, kThirtyDays));
      for (const auto& [pid, p] : k.one_time) at(addSat(p.record.not_after, kOneTimePrekeyGrace));
      for (const auto& [pid, p] : k.signed_pks) {
        if (p.replaced_at) at(addSat(*p.replaced_at, kThirtyDays));
        at(addSat(p.record.not_after, kThirtyDays));
      }
    }
    for (const auto& [n, t] : ss.used_one_time) at(t);
    for (const HeldBundle& h : ss.held) at(h.bundle.signed_prekey.not_after);
    if (opts_.fetch_timeout)
      for (const auto& [n, q] : ss.fetches)
        if (!q.empty()) at(addSat(q.front(), opts_.fetch_timeout));
  }
  return d;
}

bool Node::holdsPrekey(const NodeId& key, PrekeyKind kind, std::uint32_t id) const {
  const KeyState& k = ks(key);
  return kind == PrekeyKind::kSigned ? k.signed_pks.count(id) != 0 : k.one_time.count(id) != 0;
}
std::size_t Node::oneTimePrekeyCount(const NodeId& key) const { return ks(key).one_time.size(); }
std::size_t Node::signedPrekeyCount(const NodeId& key) const { return ks(key).signed_pks.size(); }
std::size_t Node::peerCount(const NodeId& key) const { return ks(key).peers.size(); }
std::vector<std::uint32_t> Node::oneTimePrekeyIds(const NodeId& key) const {
  std::vector<std::uint32_t> out;
  for (const auto& [id, p] : ks(key).one_time) out.push_back(id);
  return out;
}
std::uint32_t Node::nextPrekeyId(const NodeId& key) const { return ks(key).next_prekey_id; }
std::uint64_t Node::signedPrekeyCreatedAt(const NodeId& key) const {
  const KeyState& k = ks(key);
  auto it = k.signed_pks.find(k.current_signed);
  return it == k.signed_pks.end() ? 0 : it->second.created_at;
}
std::uint64_t Node::keyCreatedAt(const NodeId& key) const { return ks(key).created_at; }
bool Node::keyUsable(const NodeId& key) const {
  const KeyState& k = ks(key);
  return !k.own.retired && !k.forgotten && k.identity.hasPrivateKey() && !keyDeletionDue(k);
}
bool Node::canSign(const NodeId& key) const {
  const KeyState& k = ks(key);
  return !k.forgotten && k.identity.hasPrivateKey() && !keyDeletionDue(k);
}
std::vector<Node::PeerInfo> Node::peers(const NodeId& key) const {
  std::vector<PeerInfo> out;
  for (const auto& [id, p] : ks(key).peers) out.push_back({id, p.ik, p.last_sequence});
  return out;
}
std::vector<std::pair<NodeId, RetirementStatus>> Node::retirementTable(Suite s) const {
  const SuiteState& ss = st(s);
  return {ss.retired.begin(), ss.retired.end()};
}
std::vector<std::pair<NodeId, Bytes>> Node::presignedRevocations() const {
  std::vector<std::pair<NodeId, Bytes>> out;
  for (const auto& [s, ss] : state_)
    for (const NodeId& id : ss.order)
      if (const auto& p = ss.keys.at(id).presigned) out.emplace_back(id, *p);
  return out;
}
std::optional<Bytes> Node::presignedRevocation(const NodeId& key) const { return ks(key).presigned; }

Bytes Node::makeRetrieve(const NodeId& key, const ChallengeValue& challenge, const RelayAddress& relay) const {
  const KeyState& k = ks(key);
  if (relay.host.size() > 255) throw std::invalid_argument("relay host longer than 255 bytes");
  RetrieveBody b;
  b.ik = k.identity.publicKey();
  b.relay = relay;
  b.signature = signingIdentity(k).sign(retrieveSignedData(k.suite, key, challenge, relay), signMode());
  return encodeRetrieve(k.suite, b);
}

std::vector<std::uint32_t> Node::unexpiredOneTimePrekeyIds(const NodeId& key) const {
  const std::uint64_t now = opts_.clock();
  std::vector<std::uint32_t> out;
  for (const auto& [id, p] : ks(key).one_time)
    if (p.record.not_after > now) out.push_back(id);
  return out;
}

const PrekeyRecord& Node::prekeyRecord(const NodeId& key, PrekeyKind kind, std::uint32_t id) const {
  const KeyState& k = ks(key);
  return (kind == PrekeyKind::kSigned ? k.signed_pks : k.one_time).at(id).record;
}
SecretBytes Node::prekeyPrivate(const NodeId& key, PrekeyKind kind, std::uint32_t id) const {
  const KeyState& k = ks(key);
  return (kind == PrekeyKind::kSigned ? k.signed_pks : k.one_time).at(id).key.privateKey();
}
std::uint32_t Node::currentSignedPrekeyId(const NodeId& key) const { return ks(key).current_signed; }
std::uint64_t Node::sequence(const NodeId& key) const { return ks(key).sequence; }
void Node::setSequence(const NodeId& key, std::uint64_t v) { ks(key).sequence = v; }
std::optional<std::uint64_t> Node::lastSequence(const NodeId& key, const NodeId& peer) const {
  const KeyState& k = ks(key);
  auto it = k.peers.find(peer);
  if (it == k.peers.end()) return std::nullopt;
  return it->second.last_sequence;
}

std::vector<Bytes> Node::makePublish(const NodeId& key) {
  expirePrekeys();
  return makePublish(key, unexpiredOneTimePrekeyIds(key));
}

std::vector<Bytes> Node::makePublish(const NodeId& key, const std::vector<std::uint32_t>& ids) {
  expirePrekeys();
  const KeyState& k = ks(key);
  for (std::uint32_t id : ids)
    if (!k.one_time.count(id) || k.one_time.at(id).record.not_after <= opts_.clock())
      throw std::invalid_argument("not a held, unexpired one-time prekey: " + std::to_string(id));
  // A node publishes no prekeys of a retired identity.
  if (k.own.retired) throw std::logic_error("identity key is retired: its prekeys are not published");
  auto cur = k.signed_pks.find(k.current_signed);
  if (cur == k.signed_pks.end() || cur->second.record.not_after <= opts_.clock())
    throw std::logic_error("no unexpired signed prekey: rotate the signed prekey first");
  const SuiteParams& p = params(k.suite);
  // body_length = Nik + 2 + (count + 1) * record <= 65535
  const std::size_t per = (kMaxPublishBody - p.Nik - 2) / prekeyRecordSize(p) - 1;
  std::vector<Bytes> out;
  auto it = ids.begin();
  do {
    PublishBody b;
    b.ik = k.identity.publicKey();
    b.signed_prekey = cur->second.record;
    for (std::size_t i = 0; i < per && it != ids.end(); ++i, ++it) b.one_time_prekeys.push_back(k.one_time.at(*it).record);
    out.push_back(encodePublish(k.suite, b));
  } while (it != ids.end());
  return out;
}

// --------------------------------------------------------------- Bundles

Bytes Node::makeFetch(Suite s, const NodeId& target) {
  expirePrekeys();
  SuiteState& ss = st(s);
  // MUST NOT send a Fetch for a revoked Node Identifier.
  if (auto it = ss.retired.find(target); it != ss.retired.end() && it->second.state == RetirementState::kRevoked)
    throw std::logic_error("Node Identifier is revoked: no Fetch is sent for it");
  ss.fetches[target].push_back(opts_.clock());
  return encodeFetch(s, target);
}

std::size_t Node::outstandingFetches(Suite s, const NodeId& target) const {
  const SuiteState& ss = st(s);
  auto it = ss.fetches.find(target);
  return it == ss.fetches.end() ? 0 : it->second.size();
}

void Node::dropFetch(Suite s, const NodeId& target) {
  SuiteState& ss = st(s);
  auto it = ss.fetches.find(target);
  if (it == ss.fetches.end()) return;
  it->second.pop_front();
  if (it->second.empty()) ss.fetches.erase(it);
}

std::size_t Node::heldBundles(Suite s, const NodeId& n) const {
  const SuiteState& ss = st(s);
  return static_cast<std::size_t>(
      std::count_if(ss.held.begin(), ss.held.end(), [&](const HeldBundle& h) { return h.bundle.node_id == n; }));
}

std::vector<ValidBundle> Node::heldBundleList(Suite s, const NodeId& n) const {
  std::vector<ValidBundle> out;
  for (const HeldBundle& h : st(s).held)
    if (h.bundle.node_id == n) out.push_back(h.bundle);
  return out;
}

void Node::releaseBundle(const ValidBundle& b) {
  SuiteState& ss = st(b.suite);
  auto it = std::find_if(ss.held.begin(), ss.held.end(), [&](const HeldBundle& h) { return h.bundle == b; });
  if (it != ss.held.end()) ss.held.erase(it);
}

void Node::dropAllFetches() {
  for (auto& [s, ss] : state_) ss.fetches.clear();
}

BundleResult Node::validateBundle(ByteView msg, const NodeId& requested, Suite suite) const {
  OuterHeader h;
  BundleBody b;
  try {
    h = decodeHeader(msg, supportedSuites());
    if (h.type != MsgType::kBundle) return BundleRejected{"not a Bundle"};
    if (h.suite != suite) return BundleRejected{"suite differs from the Fetch"};
    b = decodeBundleBody(params(h.suite), msg.subspan(8));
  } catch (const DecodeError& e) {
    return BundleRejected{std::string("malformed Bundle: ") + e.what()};
  }
  const NodeId n = computeNodeId(suite, b.ik);
  if (n != requested) return BundleRejected{"NodeID of ik differs from the requested NodeID"};
  if (st(suite).retired.count(n)) return BundleRejected{"the Node Identifier of the Bundle is retired"};
  const std::uint64_t now = opts_.clock();
  if (b.signed_prekey.kind != 0x01) return BundleRejected{"signed prekey kind is not 0x01"};
  if (auto e = prekeyRecordError(suite, b.ik, n, b.signed_prekey, now)) return BundleRejected{"signed prekey: " + *e};
  if (b.one_time_prekey) {
    if (b.one_time_prekey->kind != 0x02) return BundleRejected{"one-time prekey kind is not 0x02"};
    if (auto e = prekeyRecordError(suite, b.ik, n, *b.one_time_prekey, now))
      return BundleRejected{"one-time prekey: " + *e};
  }
  return ValidBundle{suite, n, std::move(b.ik), std::move(b.signed_prekey), std::move(b.one_time_prekey)};
}

BundleResult Node::processBundle(ByteView msg) {
  expirePrekeys();
  OuterHeader h;
  NodeId n{};
  try {
    h = decodeHeader(msg, supportedSuites());
    if (h.type != MsgType::kBundle) return BundleRejected{"not a Bundle"};
    // A Bundle answers the Fetch for N = NodeID(suite, ik) with the Bundle's suite.
    n = computeNodeId(h.suite, decodeBundleBody(params(h.suite), msg.subspan(8)).ik);
  } catch (const DecodeError& e) {
    return BundleRejected{std::string("malformed Bundle: ") + e.what()};
  }
  SuiteState& ss = st(h.suite);
  auto f = ss.fetches.find(n);
  if (f == ss.fetches.end()) return BundleRejected{"Bundle does not answer an outstanding Fetch"};
  BundleResult res = validateBundle(msg, n, h.suite);
  if (auto* vb = std::get_if<ValidBundle>(&res)) {
    // Accepted: it ends exactly one outstanding Fetch for N, and is held.
    f->second.pop_front();
    if (f->second.empty()) ss.fetches.erase(f);
    ss.held.push_back(HeldBundle{*vb});
  }
  return res;
}

// --------------------------------------------------------------- sending

Bytes Node::send(const NodeId& key, ContentType type, ByteView content, const ValidBundle& bundle) {
  expirePrekeys();
  KeyState& k = ks(key);
  if (k.forgotten) throw std::logic_error("the state of this identity key has been deleted");
  const Suite s = k.suite;
  if (bundle.suite != s) throw std::invalid_argument("the Bundle is of another suite than the identity key");
  SuiteState& ss = st(s);
  const SuiteParams& p = params(s);
  const std::uint8_t ct = static_cast<std::uint8_t>(type);
  if (!contentOk(ct, content)) throw std::invalid_argument("content violates the constraint of its content type");
  if (type == ContentType::kAck && content[40] > 0x02) throw std::invalid_argument("invalid Ack status");
  if (bundle.node_id == key) throw std::invalid_argument("an identity key does not send to itself");
  // Step 1: a Bundle that the node accepted, still holds, and whose signed
  // prekey has not expired (held Bundles with an expired one are discarded).
  // No Sealed Message is sent to a retired Node Identifier.
  if (ss.retired.count(bundle.node_id)) throw std::runtime_error("recipient is retired");
  // The caller may leave out the one-time prekey of a held Bundle.
  auto held = [&](const HeldBundle& h) {
    const ValidBundle& v = h.bundle;
    return v.suite == bundle.suite && v.node_id == bundle.node_id && v.ik == bundle.ik &&
           v.signed_prekey == bundle.signed_prekey && (!bundle.one_time_prekey || v.one_time_prekey == bundle.one_time_prekey);
  };
  if (std::none_of(ss.held.begin(), ss.held.end(), held))
    throw std::runtime_error("the Bundle was not accepted by this node, or has been discarded");
  const std::uint64_t now = opts_.clock();

  // A Retirement Notice carries a complete, valid Revocation or Rotation
  // message of the suite of the Sealed Message.
  std::optional<RetirementMessage> notice;
  if (type == ContentType::kRetirementNotice) {
    try {
      notice = decodeRetirementNotice(content, s, supportedSuites());
    } catch (const DecodeError& e) {
      throw std::invalid_argument(std::string("Retirement Notice: ") + e.what());
    }
    if (auto e = retirementError(*notice)) throw std::invalid_argument("Retirement Notice: " + *e);
  }
  // A retired identity key signs no Inner Message other than a Retirement
  // Notice that carries a Retirement message for that key.
  const bool for_this_key = notice && notice->nodeId() == key;
  if (k.own.retired && !for_this_key)
    throw std::logic_error("identity key is retired: it sends only Retirement Notices for itself");
  const Identity& identity = signingIdentity(k);
  // Never send a sequence above 2^64 - 1.
  if (k.sequence == std::numeric_limits<std::uint64_t>::max())
    throw std::runtime_error("sequence counter exhausted: replace the identity key with a Rotation");

  // Step 2: the one-time prekey if it has not expired and no key of this
  // suite has encrypted to it, otherwise the signed prekey.
  const PrekeyRecord* pk = &bundle.signed_prekey;
  if (bundle.one_time_prekey && bundle.one_time_prekey->not_after > now &&
      !ss.used_one_time.count({bundle.node_id, bundle.one_time_prekey->prekey_id}))
    pk = &*bundle.one_time_prekey;
  if (!(pk->not_after > now)) throw std::runtime_error("prekey of the Bundle has expired");

  // A Retirement message for one of the node's own keys is applied (and
  // checked against the rules of "Retiring One's Own Identity Key") before
  // it is sent to any party, here in a Retirement Notice.
  if (notice && findOwn(s, notice->nodeId())) retire(content);

  const std::size_t inner_len = innerSize(p, content.size());
  const std::uint64_t body_len = 37 + p.Nenc + inner_len + p.Nt;
  if (body_len > std::numeric_limits<std::uint32_t>::max()) throw std::invalid_argument("content too large");
  Bytes header = envelopeHeader(s, static_cast<std::uint32_t>(body_len), bundle.node_id, pk->kind, pk->prekey_id);
  Bytes info = sealedInfo(s, bundle.node_id, pk->kind, pk->prekey_id);

  const std::uint64_t seq = k.sequence + 1;
  Bytes seed;
  if (opts_.test_seed) seed = opts_.test_seed(k.seed_prefix + "ikmE/" + std::to_string(seq), 64);
  auto sender = HpkeSender::setup(pk->prekey_pk, info,
                                  opts_.test_seed ? std::optional<ByteView>(ByteView(seed)) : std::nullopt);
  cleanse(seed.data(), seed.size());
  if (!sender) throw std::runtime_error("HPKE SetupBaseS failed (invalid prekey_pk)");
  k.sequence = seq;

  InnerMessage m;
  m.content_type = ct;
  m.sender = key;
  m.sender_ik = k.identity.publicKey();
  m.sequence = seq;
  m.content.assign(content.begin(), content.end());
  m.signature =
      identity.sign(messageSignedData(header, sender->enc(), ct, m.sender, m.sender_ik, seq, content), signMode());
  Bytes inner = encodeInner(p, m);
  Bytes ciphertext = sender->seal(header, inner);
  cleanse(inner.data(), inner.size());
  if (ciphertext.size() != inner_len + p.Nt) throw std::logic_error("unexpected ciphertext length");

  if (pk->kind == 0x02) ss.used_one_time[{bundle.node_id, pk->prekey_id}] = pk->not_after;
  Bytes out = std::move(header);
  out.insert(out.end(), sender->enc().begin(), sender->enc().end());
  out.insert(out.end(), ciphertext.begin(), ciphertext.end());
  return out;
}

Bytes Node::answer(const Accepted& to, ContentType type, ByteView content, const ValidBundle& bundle) {
  // Nodes MUST NOT acknowledge an Acknowledgment, a Retirement Notice or a
  // Relay List.
  if (to.content_type == ContentType::kAck || to.content_type == ContentType::kRetirementNotice ||
      to.content_type == ContentType::kRelayList)
    throw std::logic_error("an Acknowledgment, a Retirement Notice or a Relay List is never answered");
  if (bundle.suite != to.suite || bundle.node_id != to.sender)
    throw std::invalid_argument("the answer goes to the sender of the accepted Inner Message");
  if (to.content_type == ContentType::kData) {
    if (type != ContentType::kAck) throw std::invalid_argument("a Data message is answered with an Acknowledgment");
  } else if (to.content_type == ContentType::kRequest) {
    if (type == ContentType::kData) {
      if (content.size() < 32 || !std::equal(content.begin(), content.begin() + 32, to.content.begin()))
        throw std::invalid_argument("the data_id of the answer is the requested identifier");
    } else if (type != ContentType::kAck || content.size() != 41 || content[40] != static_cast<std::uint8_t>(AckStatus::kNotFound)) {
      throw std::invalid_argument("a Data Request is answered with Data or an Acknowledgment Not Found");
    }
  }
  if (type == ContentType::kAck) {
    const AckContent a = decodeAck(content);
    if (a.acked_sequence != to.sequence) throw std::invalid_argument("acked_sequence is not the answered sequence");
  }
  // Answered with the identity key that accepted the message; a retired
  // identity sends no answer.
  if (ks(to.receiver).own.retired) throw std::logic_error("a retired identity sends no answer");
  return send(to.receiver, type, content, bundle);
}

// ------------------------------------------------------------- receiving

ReceiveResult Node::receive(ByteView msg) {
  expirePrekeys();
  // Step 1: Outer Header.
  const SuiteSet supported = supportedSuites();
  OuterHeader h;
  try {
    h = decodeHeader(msg, supported);
  } catch (const DecodeError& e) {
    return Rejected{1, e.what()};
  }
  // Step 2: a Bundle and a Retirement message are processed as such; any
  // other non-Sealed type is rejected.
  if (h.type == MsgType::kBundle) {
    BundleResult br = processBundle(msg);
    if (auto* e = std::get_if<BundleRejected>(&br)) return Rejected{2, "Bundle rejected: " + e->reason};
    return std::get<ValidBundle>(std::move(br));
  }
  if (h.type == MsgType::kRevocation || h.type == MsgType::kRotation) {
    RetirementResult rr = processRetirement(msg);
    if (auto* e = std::get_if<RetirementRejected>(&rr)) return Rejected{2, "Retirement message rejected: " + e->reason};
    return std::get<RetirementAccepted>(rr);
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
  // Step 4: the identity key of suite `suite` whose Node Identifier is receiver.
  KeyState* k = findOwn(s, sb.receiver);
  if (!k) return Rejected{4, "receiver is not one of this node's identity keys of the suite"};
  // Step 5: prekey lookup by kind and identifier, for that identity key.
  const Prekey* prekey = nullptr;
  if (sb.prekey_kind == 0x01) {
    auto it = k->signed_pks.find(sb.prekey_id);
    if (it != k->signed_pks.end()) prekey = &it->second;
  } else if (sb.prekey_kind == 0x02) {
    auto it = k->one_time.find(sb.prekey_id);
    if (it != k->one_time.end()) prekey = &it->second;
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
  // Step 8: sender NodeID; not ZERO_ID and not the receiver.
  if (m.sender != computeNodeId(s, m.sender_ik)) return Rejected{8, "sender is not the NodeID of sender_ik"};
  if (m.sender == kZeroId || m.sender == sb.receiver) return Rejected{8, "sender is ZERO_ID or the receiver"};
  // Step 9: signature.
  Bytes signed_data = messageSignedData(aad, sb.enc, m.content_type, m.sender, m.sender_ik, m.sequence, m.content);
  if (!verify(s, m.sender_ik, signed_data, m.signature)) return Rejected{9, "signature does not verify"};
  // Step 10: a retired sender, unless the message is a Retirement Notice
  // whose content is a Retirement message for the sender; then the sequence.
  std::optional<RetirementMessage> notice;
  std::string notice_error;
  if (m.content_type == 0x04) {
    try {
      notice = decodeRetirementNotice(m.content, s, supported);
    } catch (const DecodeError& e) {
      notice_error = e.what();  // rejected at step 11 (or at step 10 for a retired sender)
    }
  }
  if (ss.retired.count(m.sender) && !(notice && notice->nodeId() == m.sender))
    return Rejected{10, "sender is retired"};
  auto peer = k->peers.find(m.sender);
  if (peer != k->peers.end() && !(m.sequence > peer->second.last_sequence))
    return Rejected{10, "sequence not greater than last_sequence"};
  // Step 11: Acknowledgment status.
  if (m.content_type == 0x02 && m.content[40] > 0x02) return Rejected{11, "invalid Acknowledgment status"};
  // Step 11: a Retirement Notice carries a Revocation or Rotation message of
  // the same suite that the node accepts in its current state.
  std::optional<RetirementAccepted> retirement;
  if (m.content_type == 0x04) {
    if (!notice) return Rejected{11, "Retirement Notice: " + notice_error};
    RetirementResult rr = checkRetirement(*notice, m.sender);
    if (auto* e = std::get_if<RetirementRejected>(&rr)) return Rejected{11, "Retirement Notice: " + e->reason};
    retirement = std::get<RetirementAccepted>(rr);
  }
  // Step 11: rate limit on creating new peer records (read-only check).
  const std::uint64_t now = opts_.clock();
  auto inWindow = [&](std::uint64_t t) { return t + opts_.new_peer_window > now; };
  if (peer == k->peers.end() && opts_.max_new_peers != 0 &&
      static_cast<std::size_t>(std::count_if(peer_creations_.begin(), peer_creations_.end(), inWindow)) >=
          opts_.max_new_peers)
    return Rejected{11, "new peer record rate limit exceeded", true};

  // Step 12: accept. The only place where state changes. Peer records are
  // never deleted and last_sequence only increases (step 10).
  if (sb.prekey_kind == 0x02) k->one_time.erase(sb.prekey_id);  // the KemKeyPair destructor wipes the key
  if (peer == k->peers.end()) {
    k->peers.emplace(m.sender, Peer{m.sender_ik, m.sequence});
    if (opts_.max_new_peers != 0) {
      while (!peer_creations_.empty() && !inWindow(peer_creations_.front())) peer_creations_.pop_front();
      peer_creations_.push_back(now);
    }
  } else {
    peer->second.last_sequence = m.sequence;
  }
  if (retirement) applyRetirement(*retirement, m.content);  // as checked in step 11
  // A Relay List from N, with any identity key of the suite, is recorded if
  // none from N is recorded or if its sequence is greater.
  if (m.content_type == static_cast<std::uint8_t>(ContentType::kRelayList)) {
    PeerRelays& pr = ss.relay_table[m.sender];
    if (!pr.sequence || m.sequence > *pr.sequence) pr = PeerRelays{decodeRelayList(m.content), m.sequence};
  }
  return Accepted{m.sender, static_cast<ContentType>(m.content_type), std::move(m.content), s, sb.receiver,
                  m.sequence, retirement};
}

// ------------------------------------------------------------ retirement

RetirementStatus Node::retirementStatus(Suite s, const NodeId& n) const {
  const SuiteState& ss = st(s);
  auto it = ss.retired.find(n);
  return it == ss.retired.end() ? RetirementStatus{} : it->second;
}

RetirementResult Node::checkRetirement(const RetirementMessage& m, const std::optional<NodeId>& notice_sender) const {
  const SuiteState& ss = st(m.suite);
  const NodeId n = m.nodeId();
  auto it = ss.retired.find(n);
  const bool own = ss.keys.count(n) != 0;
  // Rule 2: the message concerns the node.
  const bool concerned =
      std::any_of(ss.keys.begin(), ss.keys.end(), [&](const auto& kv) { return kv.second.peers.count(n) != 0; }) ||
      it != ss.retired.end() || ss.fetches.count(n) != 0 ||
      std::any_of(ss.held.begin(), ss.held.end(), [&](const HeldBundle& h) { return h.bundle.node_id == n; }) ||
      own || (notice_sender && *notice_sender == n);
  if (!concerned) return RetirementRejected{2, "the message does not concern this node"};
  // Rule 3: the message changes the status of N.
  auto next = nextRetirementStatus(it == ss.retired.end() ? RetirementStatus{} : it->second, m);
  if (!next) return RetirementRejected{3, "the message does not change the status of its Node Identifier"};
  // Rule 1: the message is valid.
  if (auto e = retirementError(m)) return RetirementRejected{1, *e};
  RetirementAccepted a{m.suite, n, *next, own, false};
  if (const RotationBody* r = m.rotation()) a.successor_verified = successorVerified(m.suite, *r, supportedSuites());
  return a;
}

void Node::applyStatus(Suite s, const NodeId& n, const RetirementStatus& next) {
  SuiteState& ss = st(s);
  ss.retired[n] = next;
  // Every Fetch for N is no longer outstanding; every Bundle of N is discarded.
  ss.fetches.erase(n);
  std::erase_if(ss.held, [&](const HeldBundle& h) { return h.bundle.node_id == n; });
}

void Node::inheritRelays(Suite s, const NodeId& n, const RotationBody& r) {
  if (!successorVerified(s, r, supportedSuites())) return;
  const Suite ns = static_cast<Suite>(r.new_suite);  // supported: verified
  const SuiteState& from = st(s);
  auto it = from.relay_table.find(n);
  if (it == from.relay_table.end()) return;
  SuiteState& to = st(ns);
  if (to.keys.count(r.new_node_id)) return;  // an own key needs no relay list
  if (!to.relay_table.count(r.new_node_id)) to.relay_table[r.new_node_id] = PeerRelays{it->second.relays, std::nullopt};
}

void Node::applyRetirement(const RetirementAccepted& a, ByteView msg) {
  applyStatus(a.suite, a.node_id, a.status);
  if (a.successor_verified) {
    try {
      const RetirementMessage m = decodeRetirement(msg, supportedSuites());
      if (const RotationBody* r = m.rotation()) inheritRelays(a.suite, a.node_id, *r);
    } catch (const DecodeError&) {
    }
  }
  if (KeyState* k = findOwn(a.suite, a.node_id)) {
    // Accepted for an own Node Identifier, so not sent by the node: the key
    // is treated as exposed, also if its state was already deleted.
    k->own.retired = true;
    k->own.exposed = true;
    if (!k->own.since) k->own.since = opts_.clock();
    k->own.accepted.emplace_back(msg.begin(), msg.end());
    if (msg.size() > 1 && msg[1] == static_cast<std::uint8_t>(MsgType::kRevocation)) k->own.revoked = true;
  }
}

RetirementResult Node::processRetirement(ByteView msg) {
  expirePrekeys();
  RetirementMessage m;
  try {
    m = decodeRetirement(msg, supportedSuites());
  } catch (const DecodeError& e) {
    return RetirementRejected{0, std::string("malformed Retirement message: ") + e.what()};
  }
  RetirementResult res = checkRetirement(m, std::nullopt);
  if (auto* a = std::get_if<RetirementAccepted>(&res)) applyRetirement(*a, msg);
  return res;
}

std::optional<bool> Node::verifySuccessorLater(ByteView rotation_msg) {
  RetirementMessage m;
  try {
    m = decodeRetirement(rotation_msg, supportedSuites());
  } catch (const DecodeError&) {
    return std::nullopt;
  }
  const RotationBody* r = m.rotation();
  if (!r || retirementError(m)) return std::nullopt;
  if (retirementStatus(m.suite, m.nodeId()) != rotatedStatus(*r)) return std::nullopt;
  const bool verified = successorVerified(m.suite, *r, supportedSuites());
  if (verified) inheritRelays(m.suite, m.nodeId(), *r);
  return verified;
}

// ----------------------------------------------------------- relay table

void Node::addContact(const Contact& c) {
  if (!supports(c.suite)) throw std::invalid_argument("Contact of a suite that this node does not support");
  if (auto e = relayListError(c.relays)) throw std::invalid_argument("Contact with an invalid relay list: " + *e);
  if (c.node_id == kZeroId) throw std::invalid_argument("Contact with ZERO_ID");
  SuiteState& ss = st(c.suite);
  if (ss.keys.count(c.node_id)) throw std::invalid_argument("the Contact names one of this node's own identity keys");
  // Replaces the relay list; the recorded sequence is kept.
  ss.relay_table[c.node_id].relays = c.relays;
}

std::optional<PeerRelays> Node::peerRelays(Suite s, const NodeId& n) const {
  const SuiteState& ss = st(s);
  auto it = ss.relay_table.find(n);
  if (it == ss.relay_table.end()) return std::nullopt;
  return it->second;
}

std::vector<std::pair<NodeId, PeerRelays>> Node::relayTable(Suite s) const {
  const SuiteState& ss = st(s);
  return {ss.relay_table.begin(), ss.relay_table.end()};
}

// ---------------------------------------------- own relays of each key

void Node::setRelayList(const NodeId& key, const RelayList& relays) {
  KeyState& k = ks(key);
  if (k.own.retired || k.forgotten) throw std::logic_error("the key is retired: its relay list does not change");
  if (auto e = relayListError(relays)) throw std::invalid_argument("invalid relay list: " + *e);
  k.relays = relays;
}

const RelayList& Node::relayList(const NodeId& key) const { return ks(key).relays; }

void Node::notePublished(const NodeId& key, const RelayAddress& relay) {
  if (auto e = relayAddressError(relay)) throw std::invalid_argument("relay address: " + *e);
  ks(key).published[relay] = opts_.clock();
}

std::map<RelayAddress, std::uint64_t> Node::publishedRelays(const NodeId& key) const { return ks(key).published; }

std::vector<RelayAddress> Node::retrievalRelays(const NodeId& key) const {
  const KeyState& k = ks(key);
  std::vector<RelayAddress> out;
  for (const RelayAddress& a : k.relays)
    if (a.transport == kRelayTransportTcp) out.push_back(a);
  for (const auto& [a, t] : k.published)
    if (std::find(out.begin(), out.end(), a) == out.end()) out.push_back(a);
  return out;
}

bool Node::noteRetrieved(const NodeId& key, const RelayAddress& relay) {
  KeyState& k = ks(key);
  auto it = k.published.find(relay);
  if (it == k.published.end()) return false;
  if (std::find(k.relays.begin(), k.relays.end(), relay) != k.relays.end()) return false;
  // A removed relay: retrieved at least once 30 days or more after the last
  // Publish there.
  if (opts_.clock() < addSat(it->second, kThirtyDays)) return false;
  k.published.erase(it);
  return true;
}

// ------------------------------------------------- retiring one's own key

Bytes Node::signRevocation(const NodeId& key) const {
  const KeyState& k = ks(key);
  RevocationBody b;
  b.ik = k.identity.publicKey();
  b.signature = signingIdentity(k).sign(revocationSignedData(k.suite, k.node_id), signMode());
  return encodeRevocation(k.suite, b);
}

Bytes Node::presignRevocation(const NodeId& key) {
  Bytes r = signRevocation(key);
  ks(key).presigned = r;
  return r;
}

void Node::holdPresignedRevocation(const NodeId& key, ByteView revocation) {
  KeyState& k = ks(key);
  RetirementMessage m;
  try {
    m = decodeRetirement(revocation, supportedSuites());
  } catch (const DecodeError& e) {
    throw std::invalid_argument(std::string("malformed Revocation: ") + e.what());
  }
  if (m.rotation() || m.suite != k.suite || m.nodeId() != key || retirementError(m))
    throw std::invalid_argument("not a valid Revocation of this identity key");
  k.presigned = Bytes(revocation.begin(), revocation.end());
}

Bytes Node::signSuccessorConsent(const NodeId& key, Suite old_suite, const NodeId& old_node_id) const {
  const KeyState& k = ks(key);
  // A retired key signs no successor_signed_data.
  if (k.own.retired) throw std::logic_error("identity key is retired: it signs no successor_signed_data");
  if (old_suite == k.suite && old_node_id == key) throw std::invalid_argument("an identity cannot succeed itself");
  return signingIdentity(k).sign(successorSignedData(u8(k.suite), key, old_suite, old_node_id), signMode());
}

Bytes Node::makeRotation(const NodeId& key, Suite new_suite, ByteView successor_ik, ByteView new_signature) {
  expirePrekeys();
  KeyState& k = ks(key);
  // Once a Retirement message for the key was sent or accepted, and when the
  // key is believed exposed, the key signs no Rotation.
  if (k.own.retired) throw std::logic_error("identity key is retired or exposed: it signs no Rotation");
  const auto np = suiteParams(u8(new_suite));
  if (!np) throw std::invalid_argument("suite of the successor is not a suite of the specification");
  if (successor_ik.size() != np->Nik || new_signature.size() != np->Nsig)
    throw std::invalid_argument("size of the successor's key or signature");
  const NodeId new_id = computeNodeId(new_suite, successor_ik);
  if (new_suite == k.suite && new_id == key) throw std::invalid_argument("the successor is the retired identity itself");
  // The successor must have agreed (the check every receiver can make).
  if (!verify(new_suite, successor_ik, successorSignedData(u8(new_suite), new_id, k.suite, key), new_signature))
    throw std::invalid_argument("successor signature does not verify");
  RotationBody b;
  b.ik = k.identity.publicKey();
  b.new_suite = u8(new_suite);
  b.new_node_id = new_id;
  b.successor = encodeSuccessor(SuccessorBody{Bytes(successor_ik.begin(), successor_ik.end()),
                                              Bytes(new_signature.begin(), new_signature.end())});
  b.signature = signingIdentity(k).sign(rotationSignedData(k.suite, key, b.new_suite, new_id, b.successor), signMode());
  Bytes msg = encodeRotation(k.suite, b);
  k.signed_rotations.push_back(msg);
  return msg;
}

void Node::retire(ByteView retirement_msg) {
  expirePrekeys();
  RetirementMessage m;
  try {
    m = decodeRetirement(retirement_msg, supportedSuites());
  } catch (const DecodeError& e) {
    throw std::invalid_argument(std::string("malformed Retirement message: ") + e.what());
  }
  KeyState* k = findOwn(m.suite, m.nodeId());
  if (!k) throw std::invalid_argument("not a Retirement message for one of this node's identity keys");
  if (auto e = retirementError(m)) throw std::invalid_argument(*e);
  const Bytes msg(retirement_msg.begin(), retirement_msg.end());
  OwnRetirement& own = k->own;
  if (m.rotation()) {
    // Only the first Rotation that the node signed and sent, never after a
    // Revocation was sent or accepted, never one it did not sign.
    if (own.revoked) throw std::logic_error("a Revocation was sent or accepted for this key: no Rotation is sent");
    if (own.first_rotation) {
      if (*own.first_rotation != msg)
        throw std::logic_error("only the copy of the first Rotation sent for this key can be sent again");
    } else {
      if (own.retired)
        throw std::logic_error("the key is retired by another Retirement message: no Rotation is sent");
      if (std::find(k->signed_rotations.begin(), k->signed_rotations.end(), msg) == k->signed_rotations.end())
        throw std::logic_error("a Rotation that this node did not sign is never sent");
    }
  }
  // Apply the message to the state of the suite before sending it.
  const RetirementStatus cur = retirementStatus(m.suite, m.nodeId());
  if (auto next = nextRetirementStatus(cur, m)) applyStatus(m.suite, m.nodeId(), *next);
  own.retired = true;
  if (!own.since) own.since = opts_.clock();
  if (std::find(own.sent.begin(), own.sent.end(), msg) == own.sent.end()) own.sent.push_back(msg);
  if (m.rotation()) {
    if (!own.first_rotation) own.first_rotation = msg;
  } else {
    own.revoked = true;
  }
}

const OwnRetirement& Node::ownRetirement(const NodeId& key) const { return ks(key).own; }

std::optional<Bytes> Node::exposureResponse(const NodeId& key) {
  expirePrekeys();
  KeyState& k = ks(key);
  if (!k.own.exposed) throw std::logic_error("the node has accepted no Retirement message for this key");
  // A Revocation (accepted or sent): the identity is revoked, nothing more.
  if (k.own.revoked) return std::nullopt;
  // A Revocation, signed now or in advance.
  if (!k.forgotten && k.identity.hasPrivateKey() && !keyDeletionDue(k)) {
    Bytes r = signRevocation(key);
    retire(r);
    return r;
  }
  if (k.presigned) {
    Bytes r = *k.presigned;
    retire(r);
    return r;
  }
  // Otherwise the copy of its own first Rotation, which conflicts with the
  // one that another party signed.
  if (k.own.first_rotation) {
    Bytes r = *k.own.first_rotation;
    retire(r);
    return r;
  }
  return std::nullopt;  // no means to cancel that succession
}

void Node::deletePrivateKeys(const NodeId& key) {
  KeyState& k = ks(key);
  if (!k.own.retired) throw std::logic_error("identity key is not retired");
  k.identity.deletePrivateKey();
  // After a Revocation: every private key of the identity, including its
  // prekey private keys (the KemKeyPair destructor wipes them).
  if (k.own.revoked) {
    k.signed_pks.clear();
    k.one_time.clear();
  }
}

void Node::deletePrekeyPrivateKeys(const NodeId& key) {
  KeyState& k = ks(key);
  if (!k.own.retired) throw std::logic_error("identity key is not retired");
  k.signed_pks.clear();
  k.one_time.clear();
}

bool Node::holdsIdentityPrivateKey(const NodeId& key) const {
  const KeyState& k = ks(key);
  return !k.forgotten && k.identity.hasPrivateKey();
}

void Node::forgetKey(const NodeId& key) {
  expirePrekeys();
  KeyState& k = ks(key);
  if (!k.own.retired || k.identity.hasPrivateKey() || !k.signed_pks.empty() || !k.one_time.empty())
    throw std::logic_error("only a retired key whose private keys are all deleted can be forgotten");
  // Its Node Identifier stays one of the node's own, with its Retirement messages.
  k.peers.clear();
  k.signed_rotations.clear();
  k.relays.clear();
  k.published.clear();
  k.forgotten = true;
}

bool Node::keyForgotten(const NodeId& key) const { return ks(key).forgotten; }

}  // namespace pqsm
