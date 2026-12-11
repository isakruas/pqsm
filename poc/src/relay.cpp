// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/relay.hpp"

#include <algorithm>
#include <limits>

#include "pqsm/crypto.hpp"

namespace pqsm {

namespace {
Relay::Result reject(std::string reason) {
  Relay::Result r;
  r.rejected = true;
  r.reason = std::move(reason);
  return r;
}
Relay::Result info(std::string reason) {
  Relay::Result r;
  r.reason = std::move(reason);
  return r;
}
std::string nodeKey(Suite s, const NodeId& n) {
  std::string k(1, static_cast<char>(u8(s)));
  k.append(reinterpret_cast<const char*>(n.data()), n.size());
  return k;
}
std::uint64_t addSat(std::uint64_t a, std::uint64_t b) {
  return a > std::numeric_limits<std::uint64_t>::max() - b ? std::numeric_limits<std::uint64_t>::max() : a + b;
}
}  // namespace

bool Relay::take(std::map<std::string, Bucket>& buckets, const std::string& key, std::uint64_t per_minute, double cost) {
  if (per_minute == 0) return true;
  const std::uint64_t now = clock_();
  const double cap = static_cast<double>(per_minute);
  auto [it, fresh] = buckets.try_emplace(key, Bucket{cap, now});
  Bucket& b = it->second;
  if (!fresh && now > b.last) b.tokens = std::min(cap, b.tokens + cap * static_cast<double>(now - b.last) / 60.0);
  b.last = std::max(b.last, now);
  // A cost larger than the capacity can never pass; let it pass on a full
  // bucket, so that one large message per minute is still possible.
  const double need = std::min(cost, cap);
  if (b.tokens < need) return false;
  b.tokens -= need;
  return true;
}

Relay::Result Relay::handle(ByteView msg, Transport transport, const std::string& source) {
  const RelayLimits& L = opts_.limits;
  if (!take(src_msgs_, source, L.source_messages_per_minute, 1.0) ||
      !take(src_bytes_, source, L.source_bytes_per_minute, static_cast<double>(msg.size())))
    return reject("rate limit of the network source exceeded");
  OuterHeader h;
  try {
    h = decodeHeader(msg, suites_);
  } catch (const DecodeError& e) {
    return reject(std::string("outer header: ") + e.what());
  }
  ByteView body = msg.subspan(8);
  // A relay MUST reject a Fetch, a Retrieve Request or a Retrieve received
  // over a datagram transport that does not verify source addresses
  // (amplification towards a third party).
  if (transport == Transport::kDatagram &&
      (h.type == MsgType::kFetch || h.type == MsgType::kRetrieveRequest || h.type == MsgType::kRetrieve))
    return reject(std::string(h.type == MsgType::kFetch ? "Fetch" : h.type == MsgType::kRetrieve ? "Retrieve" : "Retrieve Request") +
                  " over a datagram transport that does not verify source addresses");
  switch (h.type) {
    case MsgType::kPublish: return onPublish(h.suite, body, source);
    case MsgType::kFetch: return onFetch(h.suite, body);
    case MsgType::kSealed: return onSealed(h.suite, msg, source);
    case MsgType::kRevocation:
    case MsgType::kRotation: return onRetirement(msg);
    case MsgType::kRetrieveRequest:
    case MsgType::kRetrieve:
    case MsgType::kRetrievalAck: return reject("retrieval uses a stream connection (handleRetrieval)");
    case MsgType::kBundle:
    case MsgType::kChallenge:
    case MsgType::kRetrievalEnd: break;
  }
  return reject("message type sent only by relays");
}

Relay::Result Relay::onPublish(Suite s, ByteView body, const std::string& source) {
  PublishBody b;
  try {
    b = decodePublishBody(params(s), body);
  } catch (const DecodeError& e) {
    return reject(e.what());
  }
  const NodeId nid = computeNodeId(s, b.ik);
  // A Publish for a retired Node Identifier is rejected, also when its
  // Prekey Records are valid.
  if (retired_.count({s, nid})) return reject("Node Identifier is retired");
  const RelayLimits& L = opts_.limits;
  if (!take(node_publish_, nodeKey(s, nid), L.node_publish_per_minute, 1.0))
    return reject("rate limit of Publish messages for this Node Identifier exceeded");
  auto existing = store_.find({s, nid});
  const bool fresh = existing == store_.end();
  if (fresh && L.source_max_nodes && source_nodes_[source] >= L.source_max_nodes)
    return reject("storage limit: Node Identifiers stored for this network source");
  const std::uint64_t now = clock_();
  Entry e = fresh ? Entry{} : existing->second;
  if (fresh) e.source = source;
  e.ik = b.ik;  // same NodeID implies the same ik
  std::size_t kept = 0, over = 0;
  bool head_changed = fresh;
  // Invalid Prekey Records are discarded individually.
  const bool valid_signed = !prekeyRecordError(s, b.ik, nid, b.signed_prekey, now);
  if (valid_signed) {
    if (!e.signed_prekey || b.signed_prekey.not_after > e.signed_prekey->not_after) {
      e.signed_prekey = b.signed_prekey;
      head_changed = true;
      ++kept;
    }
  }
  // In order; a prekey_id stored before (also earlier in this Publish) is skipped.
  std::vector<const PrekeyRecord*> added;
  for (const auto& r : b.one_time_prekeys) {
    if (prekeyRecordError(s, b.ik, nid, r, now)) continue;
    if (e.seen.count(r.prekey_id)) continue;
    if (L.node_max_one_time_prekeys && e.one_time.size() >= L.node_max_one_time_prekeys) {
      ++over;
      continue;
    }
    e.seen.emplace(r.prekey_id, r.not_after);
    e.one_time.emplace(r.prekey_id, r);
    added.push_back(&r);
    ++kept;
  }
  // Durable before it takes effect: first the prekey_ids (so that none can
  // be stored twice), then the records, then the entry.
  if (storage_) {
    if (!added.empty()) storage_->putSeen(s, nid, e.seen);
    for (const PrekeyRecord* r : added) storage_->putOneTime(s, nid, *r);
    if (head_changed) storage_->putEntry(s, nid, e.ik, e.signed_prekey, e.source);
    if (valid_signed) storage_->putPublished(s, nid, now);
  }
  // A Publish with a valid signed prekey lets the relay store Sealed
  // Messages for N for 30 days.
  if (valid_signed) published_[{s, nid}] = now;
  if (fresh) ++source_nodes_[source];
  store_[{s, nid}] = std::move(e);
  Result res;
  res.reason = "stored " + std::to_string(kept) + " record(s)";
  if (over) res.reason += ", " + std::to_string(over) + " one-time prekey(s) over the storage limit";
  res.published = std::make_pair(s, nid);
  return res;
}

Relay::Result Relay::onFetch(Suite s, ByteView body) {
  FetchBody f;
  try {
    f = decodeFetchBody(body);
  } catch (const DecodeError& e) {
    return reject(e.what());
  }
  if (!take(node_fetch_, nodeKey(s, f.node_id), opts_.limits.node_fetch_per_minute, 1.0))
    return reject("rate limit of Fetches for this Node Identifier exceeded");
  // A Fetch for a retired Node Identifier is answered with the stored
  // Retirement messages, never with a Bundle.
  if (auto rt = retired_.find({s, f.node_id}); rt != retired_.end()) {
    Result res;
    res.retirement = rt->second.evidence;
    res.reason = "answered with " + std::to_string(res.retirement.size()) + " Retirement message(s)";
    return res;
  }
  auto it = store_.find({s, f.node_id});
  if (it == store_.end()) return info("unknown node: no answer");
  Entry& e = it->second;
  // Records whose not_after is not greater than now are never put in a
  // Bundle; they are deleted (SHOULD).
  const std::uint64_t now = clock_();
  if (e.signed_prekey && e.signed_prekey->not_after <= now) {
    e.signed_prekey.reset();
    if (storage_) storage_->putEntry(s, f.node_id, e.ik, e.signed_prekey, e.source);
  }
  for (auto ot = e.one_time.begin(); ot != e.one_time.end();) {
    if (ot->second.not_after > now) {
      ++ot;
      continue;
    }
    if (storage_) storage_->eraseOneTime(s, f.node_id, ot->first);
    ot = e.one_time.erase(ot);
  }
  if (!e.signed_prekey) return info("no unexpired signed prekey: no answer");
  BundleBody b;
  b.ik = e.ik;
  b.signed_prekey = *e.signed_prekey;
  if (!e.one_time.empty()) {
    auto first = e.one_time.begin();
    // Removed (durably) when included; never handed out twice.
    if (storage_) storage_->eraseOneTime(s, f.node_id, first->first);
    b.one_time_prekey = std::move(first->second);
    e.one_time.erase(first);
  }
  Result res;
  res.reply = encodeBundle(s, b);
  res.reason = b.one_time_prekey ? "answered with Bundle (signed + one-time prekey)" : "answered with Bundle (signed prekey only)";
  return res;
}

Relay::Result Relay::onSealed(Suite s, ByteView msg, const std::string& source) {
  ByteView body = msg.subspan(8);
  if (body.size() < minSealedBody(params(s))) return reject("Sealed Message too short");
  NodeId to;
  std::copy_n(body.begin(), 32, to.begin());
  // Sealed Messages addressed to a revoked Node Identifier are neither
  // stored nor handed out (SHOULD NOT); those to a rotated one still are.
  if (retirementStatus(s, to).state == RetirementState::kRevoked) return reject("receiver is revoked");
  // MUST reject unless a Publish with a valid signed prekey for the
  // receiver was accepted in the last 30 days.
  {
    auto pub = published_.find({s, to});
    if (pub == published_.end() || clock_() >= addSat(pub->second, kPublishValidity))
      return reject("no Publish with a valid signed prekey for the receiver in the last 30 days");
  }
  const RelayLimits& L = opts_.limits;
  if (!take(node_sealed_, nodeKey(s, to), L.node_sealed_per_minute, 1.0))
    return reject("rate limit of Sealed Messages to this Node Identifier exceeded");
  auto& box = mailbox_[to];
  std::uint64_t box_bytes = 0;
  for (const Mail& m : box) box_bytes += m.msg.size();
  const std::uint64_t size = msg.size();
  std::string limit;
  if (L.node_max_messages && box.size() >= L.node_max_messages) limit = "messages stored for this Node Identifier";
  else if (L.node_max_message_bytes && box_bytes + size > L.node_max_message_bytes) limit = "bytes stored for this Node Identifier";
  else if (L.source_max_message_bytes && source_mail_bytes_[source] + size > L.source_max_message_bytes)
    limit = "bytes stored for this network source";
  else if (L.total_max_message_bytes && total_mail_bytes_ + size > L.total_max_message_bytes) limit = "bytes stored in total";
  if (!limit.empty()) {
    if (box.empty()) mailbox_.erase(to);
    return reject("storage limit: " + limit);
  }
  Mail m;
  m.id = next_mail_id_++;
  m.stored_at = clock_();
  m.source = source;
  m.msg.assign(msg.begin(), msg.end());  // never modified
  if (storage_) storage_->putMail(to, m.id, m.stored_at, m.source, m.msg);
  total_mail_bytes_ += size;
  source_mail_bytes_[source] += size;
  Result res;
  res.reason = "stored until retrieved";
  res.stored_for = to;
  box.push_back(std::move(m));
  return res;
}

Relay::Result Relay::onRetirement(ByteView msg) {
  RetirementMessage m;
  try {
    m = decodeRetirement(msg, suites_);
  } catch (const DecodeError& e) {
    return reject(e.what());
  }
  const std::pair<Suite, NodeId> key{m.suite, m.nodeId()};
  const RetirementStatus current = retirementStatus(key.first, key.second);
  // Rejected if it does not change the status of N (checked first: it needs
  // no signature verification) or if it is not valid.
  const auto next = nextRetirementStatus(current, m);
  if (!next) return reject("the message does not change the status of its Node Identifier");
  if (auto e = retirementError(m)) return reject(*e);

  Retired r = retired_.count(key) ? retired_.at(key) : Retired{};
  r.status = *next;
  // Stored for N: the Revocation; or the Rotation; or both Rotations that
  // conflict. A Revocation replaces the stored Rotations (MAY). A Revocation
  // after two conflicting Rotations does not change the status: rejected above.
  if (!m.rotation()) r.evidence.clear();
  r.evidence.emplace_back(msg.begin(), msg.end());
  // The status is durable before anything else changes.
  if (storage_) storage_->putRetired(key.first, key.second, r.status, r.evidence);
  retired_[key] = std::move(r);
  // Every Prekey Record stored for N is deleted.
  if (auto it = store_.find(key); it != store_.end()) {
    if (storage_) storage_->eraseEntry(key.first, key.second);
    if (auto sn = source_nodes_.find(it->second.source); sn != source_nodes_.end() && sn->second > 0) --sn->second;
    store_.erase(it);
  }
  // Sealed Messages stored for a revoked Node Identifier are deleted (SHOULD).
  if (next->state == RetirementState::kRevoked) {
    if (auto mb = mailbox_.find(key.second); mb != mailbox_.end()) {
      for (std::size_t i = mb->second.size(); i-- > 0;)
        if (mb->second[i].msg[2] == u8(key.first)) eraseMail(key.second, i);
    }
  }
  Result res;
  res.retired = RetirementAccepted{key.first, key.second, *next, false};
  res.reason = next->state == RetirementState::kRevoked ? "Node Identifier revoked" : "Node Identifier rotated";
  return res;
}

void Relay::eraseMail(const NodeId& to, std::size_t index) {
  auto mb = mailbox_.find(to);
  Mail& m = mb->second.at(index);
  if (storage_) storage_->eraseMail(to, m.id);
  total_mail_bytes_ -= m.msg.size();
  if (auto sb = source_mail_bytes_.find(m.source); sb != source_mail_bytes_.end()) {
    sb->second -= std::min<std::uint64_t>(sb->second, m.msg.size());
    if (sb->second == 0) source_mail_bytes_.erase(sb);
  }
  mb->second.erase(mb->second.begin() + static_cast<std::ptrdiff_t>(index));
  if (mb->second.empty()) mailbox_.erase(mb);
}

bool Relay::eraseMailById(const NodeId& to, std::uint64_t id) {
  auto mb = mailbox_.find(to);
  if (mb == mailbox_.end()) return false;
  for (std::size_t i = 0; i < mb->second.size(); ++i) {
    if (mb->second[i].id == id) {
      eraseMail(to, i);
      return true;
    }
  }
  return false;
}

// ------------------------------------------------------------- retrieval

bool Relay::isRetrievalMessage(ByteView msg) {
  return msg.size() >= 2 && msg[1] >= static_cast<std::uint8_t>(MsgType::kRetrieveRequest) &&
         msg[1] <= static_cast<std::uint8_t>(MsgType::kRetrievalAck);
}

Relay::RetrievalOutput Relay::handleRetrieval(RelaySession& session, ByteView msg) {
  RetrievalOutput out;
  auto closeWith = [&](std::string why) {
    out.close = true;
    out.reason = std::move(why);
    return out;
  };
  const RelayLimits& L = opts_.limits;
  if (!take(src_msgs_, session.source, L.source_messages_per_minute, 1.0) ||
      !take(src_bytes_, session.source, L.source_bytes_per_minute, static_cast<double>(msg.size())))
    return closeWith("rate limit of the network source exceeded");
  OuterHeader h;
  try {
    h = decodeHeader(msg, suites_);
  } catch (const DecodeError& e) {
    return closeWith(std::string("outer header: ") + e.what());
  }
  ByteView body = msg.subspan(8);
  try {
    switch (h.type) {
      case MsgType::kRetrieveRequest: return onRetrieveRequest(session, h.suite, body);
      case MsgType::kRetrieve: return onRetrieve(session, h.suite, body);
      case MsgType::kRetrievalAck: return onRetrievalAck(session, body);
      default: break;
    }
  } catch (const DecodeError& e) {
    return closeWith(std::string("malformed retrieval message: ") + e.what());
  }
  return closeWith("not a retrieval message that relays accept");
}

Relay::RetrievalOutput Relay::onRetrieveRequest(RelaySession& session, Suite s, ByteView body) {
  RetrievalOutput out;
  const NodeId n = decodeRetrieveRequestBody(body);
  // A connection is used for one retrieval: a Retrieve Request after an
  // accepted Retrieve is ignored.
  if (session.retrieving) {
    out.reason = "Retrieve Request ignored: this connection has retrieved already";
    return out;
  }
  if (!take(src_challenges_, session.source, opts_.limits.source_challenges_per_minute, 1.0)) {
    out.close = true;
    out.reason = "rate limit of Challenges for the network source exceeded";
    return out;
  }
  // A new Challenge of 32 random bytes; it replaces the previous one of the
  // connection (only the last Challenge can be answered).
  RelaySession::LastChallenge c;
  randomBytes(c.value.data(), c.value.size());
  c.sent_at = clock_();
  c.suite = s;
  c.node_id = n;
  session.challenge = c;
  out.frames.push_back(encodeChallenge(s, c.value));
  out.reason = "Challenge sent";
  return out;
}

Relay::RetrievalOutput Relay::onRetrieve(RelaySession& session, Suite s, ByteView body) {
  RetrievalOutput out;
  out.close = true;  // unless accepted
  const RetrieveBody b = decodeRetrieveBody(params(s), body);
  if (!session.challenge) {
    out.reason = "Retrieve rejected: no Challenge was sent on this connection";
    return out;
  }
  RelaySession::LastChallenge& c = *session.challenge;
  // The last Challenge, sent less than 60 seconds before, used by no
  // earlier Retrieve.
  const bool fresh = !c.used && clock_() < addSat(c.sent_at, kChallengeLifetime);
  c.used = true;
  if (!fresh) {
    out.reason = "Retrieve rejected: the Challenge was used or is older than 60 seconds";
    return out;
  }
  const NodeId n = computeNodeId(s, b.ik);
  if (s != c.suite || n != c.node_id) {
    out.reason = "Retrieve rejected: the Node Identifier of ik is not that of the Retrieve Request";
    return out;
  }
  if (std::find(opts_.addresses.begin(), opts_.addresses.end(), b.relay) == opts_.addresses.end()) {
    out.reason = "Retrieve rejected: relay " + relayAddressText(b.relay) + " is not one of this relay's addresses";
    return out;
  }
  if (retirementStatus(s, n).state == RetirementState::kRevoked) {
    out.reason = "Retrieve rejected: the Node Identifier is revoked";
    return out;
  }
  if (!verify(s, b.ik, retrieveSignedData(s, n, c.value, b.relay), b.signature)) {
    out.reason = "Retrieve rejected: the signature does not verify";
    return out;
  }
  out.close = false;
  session.retrieving = true;
  session.suite = s;
  session.node_id = n;
  session.challenge.reset();
  // Batch 0: every Sealed Message stored for N, in the order received.
  std::vector<std::uint64_t> ids;
  if (auto mb = mailbox_.find(n); mb != mailbox_.end())
    for (const Mail& m : mb->second) {
      out.frames.push_back(m.msg);
      ids.push_back(m.id);
      session.sent.insert(m.id);
    }
  out.frames.push_back(encodeRetrievalEnd(s, RetrievalEndBody{0, static_cast<std::uint32_t>(ids.size())}));
  session.batches[0] = std::move(ids);
  session.unacked = 0;
  session.next_batch = 1;
  out.reason = "Retrieve accepted: batch 0 of " + std::to_string(out.frames.size() - 1) + " message(s)";
  return out;
}

Relay::RetrievalOutput Relay::onRetrievalAck(RelaySession& session, ByteView body) {
  RetrievalOutput out;
  const std::uint32_t batch = decodeRetrievalAckBody(body);
  auto it = session.batches.find(batch);
  // An Ack that names no batch of the connection, or one already deleted, is ignored.
  if (!session.retrieving || it == session.batches.end()) {
    out.reason = "Retrieval Ack ignored: no such batch on this connection";
    return out;
  }
  std::size_t deleted = 0;
  for (std::uint64_t id : it->second) deleted += eraseMailById(session.node_id, id) ? 1 : 0;
  session.batches.erase(it);
  if (session.unacked && *session.unacked == batch) session.unacked.reset();
  out.reason = "Retrieval Ack of batch " + std::to_string(batch) + ": " + std::to_string(deleted) + " message(s) deleted";
  out.frames = pollRetrieval(session);
  return out;
}

std::vector<Bytes> Relay::pollRetrieval(RelaySession& session) {
  std::vector<Bytes> out;
  // A batch only after the Ack of the previous one; only messages not yet
  // sent on this connection; nothing for a revoked Node Identifier.
  if (!session.retrieving || session.unacked) return out;
  if (retirementStatus(session.suite, session.node_id).state == RetirementState::kRevoked) return out;
  auto mb = mailbox_.find(session.node_id);
  if (mb == mailbox_.end()) return out;
  std::vector<std::uint64_t> ids;
  for (const Mail& m : mb->second) {
    if (session.sent.count(m.id)) continue;
    out.push_back(m.msg);
    ids.push_back(m.id);
    session.sent.insert(m.id);
  }
  if (ids.empty()) return out;
  const std::uint32_t batch = session.next_batch++;
  out.push_back(encodeRetrievalEnd(session.suite, RetrievalEndBody{batch, static_cast<std::uint32_t>(ids.size())}));
  session.batches[batch] = std::move(ids);
  session.unacked = batch;
  return out;
}

// ---------------------------------------------------------------- timers

bool Relay::tick() {
  const std::uint64_t now = clock_();
  bool changed = false;
  for (auto it = store_.begin(); it != store_.end();) {
    const auto& [s, n] = it->first;
    Entry& e = it->second;
    if (e.signed_prekey && e.signed_prekey->not_after <= now) {
      e.signed_prekey.reset();
      if (storage_) storage_->putEntry(s, n, e.ik, e.signed_prekey, e.source);
      changed = true;
    }
    for (auto ot = e.one_time.begin(); ot != e.one_time.end();) {
      if (ot->second.not_after > now) {
        ++ot;
        continue;
      }
      if (storage_) storage_->eraseOneTime(s, n, ot->first);
      ot = e.one_time.erase(ot);
      changed = true;
    }
    // MAY forget the prekey_id of a one-time prekey after its not_after.
    if (std::erase_if(e.seen, [&](const auto& kv) { return kv.second <= now; })) {
      if (storage_) storage_->putSeen(s, n, e.seen);
      changed = true;
    }
    if (!e.signed_prekey && e.one_time.empty() && e.seen.empty()) {
      if (storage_) storage_->eraseEntry(s, n);
      if (auto sn = source_nodes_.find(e.source); sn != source_nodes_.end() && sn->second > 0) --sn->second;
      it = store_.erase(it);
      changed = true;
    } else {
      ++it;
    }
  }
  if (opts_.mail_max_age) {
    std::vector<std::pair<NodeId, std::size_t>> old;
    for (const auto& [to, box] : mailbox_)
      for (std::size_t i = box.size(); i-- > 0;)
        if (now >= addSat(box[i].stored_at, opts_.mail_max_age)) old.emplace_back(to, i);
    for (const auto& [to, i] : old) eraseMail(to, i);
    changed = changed || !old.empty();
  }
  for (auto it = published_.begin(); it != published_.end();) {
    if (now >= addSat(it->second, kPublishValidity)) {
      if (storage_) storage_->erasePublished(it->first.first, it->first.second);
      it = published_.erase(it);
      changed = true;
    } else {
      ++it;
    }
  }
  for (auto* b : {&src_msgs_, &src_bytes_, &src_challenges_, &node_publish_, &node_fetch_, &node_sealed_})
    std::erase_if(*b, [&](const auto& kv) { return now >= addSat(kv.second.last, 60); });
  return changed;
}

std::optional<std::uint64_t> Relay::nextDeadline() const {
  std::optional<std::uint64_t> d;
  auto at = [&](std::uint64_t t) {
    if (!d || t < *d) d = t;
  };
  for (const auto& [k, e] : store_) {
    if (e.signed_prekey) at(e.signed_prekey->not_after);
    for (const auto& [id, r] : e.one_time) at(r.not_after);
    for (const auto& [id, t] : e.seen) at(t);
  }
  if (opts_.mail_max_age)
    for (const auto& [to, box] : mailbox_)
      for (const Mail& m : box) at(addSat(m.stored_at, opts_.mail_max_age));
  for (const auto& [k, t] : published_) at(addSat(t, kPublishValidity));
  return d;
}

// ------------------------------------------------------------ inspection

RetirementStatus Relay::retirementStatus(Suite s, const NodeId& id) const {
  auto it = retired_.find({s, id});
  return it == retired_.end() ? RetirementStatus{} : it->second.status;
}

std::size_t Relay::storedPrekeyRecords(Suite s, const NodeId& id) const {
  auto it = store_.find({s, id});
  return it == store_.end() ? 0 : it->second.one_time.size() + (it->second.signed_prekey ? 1 : 0);
}

std::size_t Relay::storedOneTimePrekeys(Suite s, const NodeId& id) const {
  auto it = store_.find({s, id});
  return it == store_.end() ? 0 : it->second.one_time.size();
}
std::size_t Relay::storedMessages(const NodeId& id) const {
  auto it = mailbox_.find(id);
  return it == mailbox_.end() ? 0 : it->second.size();
}
std::vector<Bytes> Relay::storedMessageList(const NodeId& id) const {
  std::vector<Bytes> out;
  if (auto it = mailbox_.find(id); it != mailbox_.end())
    for (const Mail& m : it->second) out.push_back(m.msg);
  return out;
}
std::optional<std::uint64_t> Relay::lastPublish(Suite s, const NodeId& id) const {
  auto it = published_.find({s, id});
  if (it == published_.end()) return std::nullopt;
  return it->second;
}

// --------------------------------------------------------------- restore

void Relay::restoreEntry(Suite s, const NodeId& n, Bytes ik, std::optional<PrekeyRecord> signed_prekey,
                         std::map<std::uint32_t, PrekeyRecord> one_time, std::map<std::uint32_t, std::uint64_t> seen,
                         std::string source) {
  if (!suites_.contains(u8(s))) throw DecodeError("stored entry of an unsupported suite");
  if (ik.size() != params(s).Nik || computeNodeId(s, ik) != n) throw DecodeError("stored entry does not match its Node Identifier");
  if (retired_.count({s, n})) throw DecodeError("stored prekeys of a retired Node Identifier");
  if (signed_prekey && signed_prekey->kind != 0x01) throw DecodeError("stored signed prekey of the wrong kind");
  for (const auto& [id, r] : one_time)
    if (r.kind != 0x02 || r.prekey_id != id || !seen.count(id)) throw DecodeError("stored one-time prekey inconsistent");
  if (store_.count({s, n})) throw DecodeError("duplicate stored entry");
  ++source_nodes_[source];
  store_[{s, n}] = Entry{std::move(ik), std::move(signed_prekey), std::move(one_time), std::move(seen), std::move(source)};
}

void Relay::restoreRetired(Suite s, const NodeId& n, const RetirementStatus& st, std::vector<Bytes> evidence) {
  if (!suites_.contains(u8(s)) || !st.retired()) throw DecodeError("stored status invalid");
  // The status must be the one its evidence produces.
  RetirementStatus cur;
  for (const Bytes& m : evidence) {
    RetirementMessage rm = decodeRetirement(m, suites_);
    if (rm.suite != s || rm.nodeId() != n || retirementError(rm)) throw DecodeError("stored Retirement message invalid");
    auto next = nextRetirementStatus(cur, rm);
    if (!next) throw DecodeError("stored Retirement messages do not change the status in turn");
    cur = *next;
  }
  if (evidence.empty() || evidence.size() > 2 || cur != st) throw DecodeError("stored status does not match its evidence");
  if (store_.count({s, n})) throw DecodeError("stored prekeys of a retired Node Identifier");
  retired_[{s, n}] = Retired{st, std::move(evidence)};
}

bool Relay::restoreMail(const NodeId& to, std::uint64_t id, std::uint64_t stored_at, std::string source, Bytes msg) {
  if (msg.size() < 8 + 32 || msg[0] != kVersion || msg[1] != static_cast<std::uint8_t>(MsgType::kSealed) ||
      !suites_.contains(msg[2]) || !std::equal(to.begin(), to.end(), msg.begin() + 8))
    throw DecodeError("stored message is not a Sealed Message to its receiver");
  if (retirementStatus(static_cast<Suite>(msg[2]), to).state == RetirementState::kRevoked) return false;
  auto& box = mailbox_[to];
  if (!box.empty() && box.back().id >= id) throw DecodeError("stored messages out of order");
  Mail m;
  m.id = id;
  m.stored_at = stored_at;
  m.source = std::move(source);
  m.msg = std::move(msg);
  total_mail_bytes_ += m.msg.size();
  source_mail_bytes_[m.source] += m.msg.size();
  next_mail_id_ = std::max(next_mail_id_, id + 1);
  box.push_back(std::move(m));
  return true;
}

void Relay::restorePublished(Suite s, const NodeId& n, std::uint64_t at) {
  if (!suites_.contains(u8(s))) throw DecodeError("stored Publish time of an unsupported suite");
  if (published_.count({s, n})) throw DecodeError("duplicate stored Publish time");
  published_[{s, n}] = at;
}

}  // namespace pqsm
