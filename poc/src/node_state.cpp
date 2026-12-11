// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Node::exportState / Node::importState: the versioned, canonical encoding of
// "Node State" (README "On-disk format"). Import is strict: every count is
// bounded by the remaining input, every map is in strictly increasing order,
// and every derived value (Node Identifiers, public keys, signatures of own
// Prekey Records) is recomputed and compared.
#include <algorithm>
#include <limits>

#include "pqsm/node.hpp"

namespace pqsm {

namespace {

constexpr std::uint16_t kNodeStateVersion = 1;

void putBytes(Writer& w, ByteView b) {
  if (b.size() > std::numeric_limits<std::uint32_t>::max()) throw std::length_error("field too large");
  w.u32(static_cast<std::uint32_t>(b.size())).raw(b);
}
Bytes getBytes(Reader& r, const char* what, std::size_t max = 1u << 20) {
  const std::uint32_t n = r.u32(what);
  if (n > max) throw DecodeError(std::string("length of ") + what + " out of range");
  return r.bytes(n, what);
}
// A count of elements of at least `min_size` bytes each.
std::size_t getCount(Reader& r, std::size_t min_size, const char* what) {
  const std::uint32_t n = r.u32(what);
  if (min_size && n > r.remaining() / min_size) throw DecodeError(std::string("count of ") + what + " exceeds the input");
  return n;
}
void putStatus(Writer& w, const RetirementStatus& st) {
  w.u8(static_cast<std::uint8_t>(st.state)).u8(st.new_suite).raw(view(st.new_node_id)).raw(st.successor_hash);
}
RetirementStatus getStatus(Reader& r) {
  RetirementStatus st;
  const std::uint8_t state = r.u8("status");
  if (state != 1 && state != 2) throw DecodeError("retirement status must be rotated or revoked");
  st.state = static_cast<RetirementState>(state);
  st.new_suite = r.u8("new_suite");
  st.new_node_id = r.id("new_node_id");
  st.successor_hash = r.id("successor hash");
  if (st.state == RetirementState::kRevoked && !(st == revokedStatus())) throw DecodeError("revoked status with a successor");
  return st;
}
// A Retirement message for (suite, n), complete with its Outer Header.
void checkOwnRetirement(ByteView msg, Suite s, const NodeId& n, bool rotation_only) {
  RetirementMessage m = decodeRetirement(msg, SuiteSet::of(s));
  if (m.suite != s || m.nodeId() != n) throw DecodeError("Retirement message of another identity key");
  if (rotation_only && !m.rotation()) throw DecodeError("expected a Rotation");
}

}  // namespace

SecretBytes Node::exportState() const {
  Writer w;
  // Reserve generously, so that the buffer holding private keys is not
  // reallocated (which would leave copies behind).
  std::size_t estimate = 4096;
  for (const auto& [s, ss] : state_) {
    const SuiteParams& p = params(s);
    for (const auto& [id, k] : ss.keys) {
      estimate += 512 + (k.signed_pks.size() + k.one_time.size()) * (p.Nsig + 64) + k.peers.size() * (p.Nik + 48);
      for (const Bytes& b : k.own.sent) estimate += b.size() + 8;
      for (const Bytes& b : k.own.accepted) estimate += b.size() + 8;
      for (const Bytes& b : k.signed_rotations) estimate += b.size() + 8;
      if (k.own.first_rotation) estimate += k.own.first_rotation->size() + 8;
    }
    estimate += ss.retired.size() * 100 + ss.fetches.size() * 64 + ss.used_one_time.size() * 48;
    estimate += ss.held.size() * (p.Nik + 2 * (prekeyRecordSize(p)) + 40);
  }
  w.out.reserve(estimate + peer_creations_.size() * 8);

  w.u16(kNodeStateVersion);
  w.u8(static_cast<std::uint8_t>(state_.size()));
  for (const auto& [s, ss] : state_) w.u8(u8(s));
  for (const auto& [s, ss] : state_) {
    const SuiteParams& p = params(s);
    w.u32(static_cast<std::uint32_t>(ss.order.size()));
    for (const NodeId& id : ss.order) {
      const KeyState& k = ss.keys.at(id);
      w.raw(view(id)).u64(k.created_at);
      const bool priv = k.identity.hasPrivateKey();
      w.u8(static_cast<std::uint8_t>((k.forgotten ? 1 : 0) | (priv ? 2 : 0)));
      w.raw(k.identity.publicKey());
      if (priv) {
        SecretBytes seeds = k.identity.exportSeeds();
        w.raw(seeds.view());
      }
      if (k.seed_prefix.size() > 0xFFFF) throw std::length_error("seed prefix");
      w.u16(static_cast<std::uint16_t>(k.seed_prefix.size())).str(k.seed_prefix);
      w.u32(k.current_signed).u32(k.next_prekey_id).u64(k.sequence);
      for (const auto* pks : {&k.signed_pks, &k.one_time}) {
        w.u32(static_cast<std::uint32_t>(pks->size()));
        for (const auto& [pid, pk] : *pks) {
          w.u8(pk.record.kind).u32(pk.record.prekey_id).u64(pk.record.not_after);
          SecretBytes sk = pk.key.privateKey();
          w.raw(sk.view()).raw(pk.record.signature).u64(pk.created_at);
          w.u8(pk.replaced_at ? 1 : 0);
          if (pk.replaced_at) w.u64(*pk.replaced_at);
        }
      }
      w.u32(static_cast<std::uint32_t>(k.peers.size()));
      for (const auto& [pid, peer] : k.peers) w.raw(view(pid)).raw(peer.ik).u64(peer.last_sequence);
      const OwnRetirement& o = k.own;
      w.u8(static_cast<std::uint8_t>((o.retired ? 1 : 0) | (o.exposed ? 2 : 0) | (o.revoked ? 4 : 0) |
                                     (o.since ? 8 : 0) | (o.first_rotation ? 16 : 0)));
      if (o.since) w.u64(*o.since);
      if (o.first_rotation) putBytes(w, *o.first_rotation);
      for (const auto* list : {&o.sent, &o.accepted, &k.signed_rotations}) {
        w.u32(static_cast<std::uint32_t>(list->size()));
        for (const Bytes& b : *list) putBytes(w, b);
      }
      // Relay list (count 0: none) and the last Publish per relay.
      if (k.relays.empty()) w.u8(0);
      else encodeRelayList(w, k.relays);
      w.u32(static_cast<std::uint32_t>(k.published.size()));
      for (const auto& [a, t] : k.published) {
        encodeRelayAddress(w, a);
        w.u64(t);
      }
    }
    w.u32(static_cast<std::uint32_t>(ss.retired.size()));
    for (const auto& [n, st] : ss.retired) {
      w.raw(view(n));
      putStatus(w, st);
    }
    w.u32(static_cast<std::uint32_t>(ss.fetches.size()));
    for (const auto& [n, q] : ss.fetches) {
      w.raw(view(n)).u32(static_cast<std::uint32_t>(q.size()));
      for (std::uint64_t t : q) w.u64(t);
    }
    w.u32(static_cast<std::uint32_t>(ss.held.size()));
    for (const HeldBundle& h : ss.held) {
      w.raw(view(h.bundle.node_id)).raw(h.bundle.ik);
      encodePrekeyRecord(w, p, h.bundle.signed_prekey);
      w.u8(h.bundle.one_time_prekey ? 1 : 0);
      if (h.bundle.one_time_prekey) encodePrekeyRecord(w, p, *h.bundle.one_time_prekey);
    }
    w.u32(static_cast<std::uint32_t>(ss.used_one_time.size()));
    for (const auto& [key, t] : ss.used_one_time) w.raw(view(key.first)).u32(key.second).u64(t);
    w.u32(static_cast<std::uint32_t>(ss.relay_table.size()));
    for (const auto& [n, pr] : ss.relay_table) {
      w.raw(view(n));
      encodeRelayList(w, pr.relays);
      w.u8(pr.sequence ? 1 : 0);
      if (pr.sequence) w.u64(*pr.sequence);
    }
  }
  w.u32(static_cast<std::uint32_t>(peer_creations_.size()));
  for (std::uint64_t t : peer_creations_) w.u64(t);
  SecretBytes out(w.out);
  cleanse(w.out.data(), w.out.size());
  return out;
}

std::unique_ptr<Node> Node::importState(ByteView state, Options opts) {
  std::unique_ptr<Node> node(new Node(ImportTag{}, std::move(opts)));
  node->checkOptions();
  Reader r(state);
  const std::uint16_t version = r.u16("state version");
  if (version != kNodeStateVersion)
    throw DecodeError("node state version " + std::to_string(version) + " is not supported (this build reads version " +
                      std::to_string(kNodeStateVersion) + ")");
  const std::uint8_t n_suites = r.u8("suite count");
  if (n_suites == 0) throw DecodeError("node state without suites");
  std::vector<Suite> suites;
  for (std::uint8_t i = 0; i < n_suites; ++i) {
    const std::uint8_t v = r.u8("suite");
    if (!suiteParams(v)) throw DecodeError("unknown suite in node state");
    if (!suites.empty() && v <= u8(suites.back())) throw DecodeError("suites not in increasing order");
    suites.push_back(static_cast<Suite>(v));
  }
  node->opts_.suites = suites;
  for (Suite s : suites) {
    node->suites_.insert(s);
    node->state_[s];
  }
  const std::uint64_t now = node->opts_.clock();
  (void)now;
  for (Suite s : suites) {
    const SuiteParams& p = params(s);
    SuiteState& ss = node->state_.at(s);
    const std::size_t n_keys = getCount(r, 32 + p.Nik, "keys");
    for (std::size_t i = 0; i < n_keys; ++i) {
      const NodeId id = r.id("key id");
      const std::uint64_t created_at = r.u64("key created_at");
      const std::uint8_t flags = r.u8("key flags");
      if (flags & ~3u) throw DecodeError("unknown key flags");
      const bool forgotten = flags & 1, priv = flags & 2;
      const Bytes pk = r.bytes(p.Nik, "identity public key");
      if (id == kZeroId || computeNodeId(s, pk) != id) throw DecodeError("Node Identifier is not the hash of its identity key");
      if (ss.keys.count(id)) throw DecodeError("duplicate identity key");
      Identity identity = [&] {
        if (!priv) return Identity::publicOnly(s, pk);
        ByteView ed = r.take(32, "Ed25519 seed");
        ByteView ml = p.hybrid_signature ? r.take(32, "ML-DSA seed") : ByteView{};
        Identity idn = Identity::fromSeeds(s, ed, ml);
        if (idn.publicKey() != pk) throw DecodeError("identity private key does not match its public key");
        return idn;
      }();
      const std::uint16_t plen = r.u16("seed prefix length");
      ByteView pv = r.take(plen, "seed prefix");
      KeyState k{s, std::move(identity), id, std::string(pv.begin(), pv.end()), {}, {}, 0, 1, 0, {}, {}, std::nullopt, {},
                 forgotten, created_at, {}, {}};
      k.current_signed = r.u32("current signed prekey");
      k.next_prekey_id = r.u32("next prekey_id");
      k.sequence = r.u64("sequence");
      if (k.next_prekey_id == 0 || k.current_signed >= k.next_prekey_id) throw DecodeError("prekey_id counters inconsistent");
      for (auto* pks : {&k.signed_pks, &k.one_time}) {
        const std::uint8_t want_kind = pks == &k.signed_pks ? 0x01 : 0x02;
        const std::size_t n = getCount(r, 13 + 32 + p.Nsig + 9, "prekeys");
        std::optional<std::uint32_t> last;
        for (std::size_t j = 0; j < n; ++j) {
          PrekeyRecord rec;
          rec.kind = r.u8("prekey kind");
          rec.prekey_id = r.u32("prekey_id");
          rec.not_after = r.u64("not_after");
          if (rec.kind != want_kind) throw DecodeError("prekey of the wrong kind");
          if (rec.prekey_id == 0 || rec.prekey_id >= k.next_prekey_id || (last && rec.prekey_id <= *last))
            throw DecodeError("prekey_id out of order or not below next prekey_id");
          last = rec.prekey_id;
          ByteView sk = r.take(32, "prekey private key");
          rec.signature = r.bytes(p.Nsig, "prekey signature");
          const std::uint64_t pcreated = r.u64("prekey created_at");
          const std::uint8_t has_replaced = r.u8("replaced flag");
          if (has_replaced > 1 || (has_replaced && want_kind != 0x01)) throw DecodeError("replaced_at on a one-time prekey");
          std::optional<std::uint64_t> replaced;
          if (has_replaced) replaced = r.u64("replaced_at");
          KemKeyPair kp = [&] {
            try {
              return KemKeyPair::fromPrivate(sk);
            } catch (const std::runtime_error&) {
              throw DecodeError("invalid prekey private key");
            }
          }();
          rec.prekey_pk = kp.publicKey();
          if (!verify(s, pk, prekeySignedData(s, id, rec.kind, rec.prekey_id, rec.not_after, rec.prekey_pk), rec.signature))
            throw DecodeError("signature of an own Prekey Record does not verify");
          pks->emplace(rec.prekey_id, Prekey{std::move(kp), std::move(rec), replaced, pcreated});
        }
      }
      const std::size_t n_peers = getCount(r, 40 + p.Nik, "peers");
      std::optional<NodeId> lastp;
      for (std::size_t j = 0; j < n_peers; ++j) {
        const NodeId pid = r.id("peer");
        Bytes ik = r.bytes(p.Nik, "peer identity key");
        const std::uint64_t last_seq = r.u64("last_sequence");
        if ((lastp && pid <= *lastp) || pid == kZeroId || computeNodeId(s, ik) != pid)
          throw DecodeError("peer record out of order or not matching its key");
        lastp = pid;
        k.peers.emplace(pid, Peer{std::move(ik), last_seq});
      }
      OwnRetirement& o = k.own;
      const std::uint8_t of = r.u8("retirement flags");
      if (of & ~31u) throw DecodeError("unknown retirement flags");
      o.retired = of & 1;
      o.exposed = of & 2;
      o.revoked = of & 4;
      if (of & 8) o.since = r.u64("retired since");
      if (of & 16) o.first_rotation = getBytes(r, "first rotation");
      if (o.retired != o.since.has_value() || ((o.exposed || o.revoked || o.first_rotation) && !o.retired))
        throw DecodeError("retirement flags inconsistent");
      for (auto* list : {&o.sent, &o.accepted, &k.signed_rotations}) {
        const std::size_t n = getCount(r, 4 + 8, "retirement messages");
        for (std::size_t j = 0; j < n; ++j) {
          Bytes m = getBytes(r, "retirement message");
          checkOwnRetirement(m, s, id, list == &k.signed_rotations);
          list->push_back(std::move(m));
        }
      }
      {
        Reader peek = r;
        if (peek.u8("relay count") == 0) {
          (void)r.u8("relay count");
        } else {
          k.relays = decodeRelayList(r);
        }
        const std::size_t n_pub = getCount(r, 13, "published relays");
        for (std::size_t j = 0; j < n_pub; ++j) {
          RelayAddress a = decodeRelayAddress(r);
          if (relayAddressError(a) || a.transport != kRelayTransportTcp)
            throw DecodeError("published relay is not a valid stream address");
          if (!k.published.empty() && a <= k.published.rbegin()->first) throw DecodeError("published relays out of order");
          k.published.emplace(std::move(a), r.u64("published at"));
        }
      }
      if (o.first_rotation) {
        checkOwnRetirement(*o.first_rotation, s, id, true);
        if (std::find(o.sent.begin(), o.sent.end(), *o.first_rotation) == o.sent.end())
          throw DecodeError("first Rotation not among the sent Retirement messages");
      }
      if (forgotten && (priv || !k.signed_pks.empty() || !k.one_time.empty() || !k.peers.empty() ||
                        !k.signed_rotations.empty() || !o.retired || !k.relays.empty() || !k.published.empty()))
        throw DecodeError("forgotten key with state");
      ss.order.push_back(id);
      ss.keys.emplace(id, std::move(k));
    }
    const std::size_t n_retired = getCount(r, 98, "retirement table");
    std::optional<NodeId> lastr;
    for (std::size_t j = 0; j < n_retired; ++j) {
      const NodeId n = r.id("retired id");
      if (lastr && n <= *lastr) throw DecodeError("retirement table out of order");
      lastr = n;
      ss.retired.emplace(n, getStatus(r));
    }
    const std::size_t n_fetch = getCount(r, 36, "fetches");
    std::optional<NodeId> lastf;
    for (std::size_t j = 0; j < n_fetch; ++j) {
      const NodeId n = r.id("fetch target");
      if (lastf && n <= *lastf) throw DecodeError("fetches out of order");
      lastf = n;
      const std::size_t q = getCount(r, 8, "fetch times");
      if (q == 0) throw DecodeError("empty fetch entry");
      auto& dq = ss.fetches[n];
      for (std::size_t t = 0; t < q; ++t) {
        const std::uint64_t v = r.u64("fetch time");
        if (!dq.empty() && v < dq.back()) throw DecodeError("fetch times out of order");
        dq.push_back(v);
      }
    }
    const std::size_t n_held = getCount(r, 33 + p.Nik + prekeyRecordSize(p), "held bundles");
    for (std::size_t j = 0; j < n_held; ++j) {
      ValidBundle b;
      b.suite = s;
      b.node_id = r.id("bundle node");
      b.ik = r.bytes(p.Nik, "bundle ik");
      if (computeNodeId(s, b.ik) != b.node_id) throw DecodeError("held Bundle does not match its Node Identifier");
      b.signed_prekey = decodePrekeyRecord(r, p);
      const std::uint8_t has = r.u8("has one-time prekey");
      if (has > 1) throw DecodeError("has_one_time_prekey must be 0 or 1");
      if (has) b.one_time_prekey = decodePrekeyRecord(r, p);
      if (b.signed_prekey.kind != 0x01 || (b.one_time_prekey && b.one_time_prekey->kind != 0x02))
        throw DecodeError("held Bundle with wrong prekey kinds");
      ss.held.push_back(HeldBundle{std::move(b)});
    }
    const std::size_t n_used = getCount(r, 44, "used one-time prekeys");
    std::optional<std::pair<NodeId, std::uint32_t>> lastu;
    for (std::size_t j = 0; j < n_used; ++j) {
      std::pair<NodeId, std::uint32_t> key{r.id("used node"), r.u32("used prekey_id")};
      if (lastu && key <= *lastu) throw DecodeError("used one-time prekeys out of order");
      lastu = key;
      ss.used_one_time.emplace(key, r.u64("used not_after"));
    }
    const std::size_t n_table = getCount(r, 32 + 7, "relay table");
    for (std::size_t j = 0; j < n_table; ++j) {
      const NodeId n = r.id("relay table node");
      if (!ss.relay_table.empty() && n <= ss.relay_table.rbegin()->first) throw DecodeError("relay table out of order");
      PeerRelays pr;
      pr.relays = decodeRelayList(r);
      const std::uint8_t has = r.u8("has sequence");
      if (has > 1) throw DecodeError("has sequence must be 0 or 1");
      if (has) pr.sequence = r.u64("relay list sequence");
      ss.relay_table.emplace(n, std::move(pr));
    }
  }
  const std::size_t n_pc = getCount(r, 8, "peer creations");
  for (std::size_t j = 0; j < n_pc; ++j) {
    const std::uint64_t t = r.u64("peer creation time");
    if (!node->peer_creations_.empty() && t < node->peer_creations_.back()) throw DecodeError("peer creations out of order");
    node->peer_creations_.push_back(t);
  }
  r.expectEnd("node state");
  return node;
}

}  // namespace pqsm
