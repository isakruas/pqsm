#include "ecdp/relay.hpp"

namespace ecdp {

Relay::Result Relay::handle(ByteView msg) {
  OuterHeader h;
  try {
    h = decodeHeader(msg, suites_);
  } catch (const DecodeError& e) {
    return Result{true, std::string("outer header: ") + e.what(), {}, {}, {}};
  }
  ByteView body = msg.subspan(8);
  switch (h.type) {
    case MsgType::kPublish: return onPublish(h.suite, body);
    case MsgType::kFetch: return onFetch(h.suite, body);
    case MsgType::kSealed: return onSealed(h.suite, msg);
    case MsgType::kBundle: break;
  }
  return Result{true, "relays do not accept Bundles", {}, {}, {}};
}

Relay::Result Relay::onPublish(Suite s, ByteView body) {
  PublishBody b;
  try {
    b = decodePublishBody(params(s), body);
  } catch (const DecodeError& e) {
    return Result{true, e.what(), {}, {}, {}};
  }
  const NodeId nid = computeNodeId(s, b.ik);
  const std::uint64_t now = clock_();
  Entry& e = store_[{s, nid}];
  e.ik = b.ik;  // same NodeID implies the same ik
  std::size_t kept = 0;
  // Invalid Prekey Records are discarded individually.
  if (!prekeyRecordError(s, b.ik, nid, b.signed_prekey, now)) {
    if (!e.signed_prekey || b.signed_prekey.not_after > e.signed_prekey->not_after) {
      e.signed_prekey = b.signed_prekey;
      ++kept;
    }
  }
  // In order; a prekey_id stored before (also earlier in this Publish) is skipped.
  for (auto& r : b.one_time_prekeys) {
    if (prekeyRecordError(s, b.ik, nid, r, now)) continue;
    if (e.ever_stored.count(r.prekey_id)) continue;
    e.ever_stored.insert(r.prekey_id);
    e.one_time.emplace(r.prekey_id, std::move(r));
    ++kept;
  }
  Result res;
  res.reason = "stored " + std::to_string(kept) + " record(s)";
  res.published = std::make_pair(s, nid);
  return res;
}

Relay::Result Relay::onFetch(Suite s, ByteView body) {
  FetchBody f;
  try {
    f = decodeFetchBody(body);
  } catch (const DecodeError& e) {
    return Result{true, e.what(), {}, {}, {}};
  }
  auto it = store_.find({s, f.node_id});
  if (it == store_.end()) return Result{false, "unknown node: no answer", {}, {}, {}};
  Entry& e = it->second;
  // Records whose not_after is not greater than now are never put in a
  // Bundle; they are deleted (SHOULD).
  const std::uint64_t now = clock_();
  if (e.signed_prekey && e.signed_prekey->not_after <= now) e.signed_prekey.reset();
  std::erase_if(e.one_time, [&](const auto& kv) { return kv.second.not_after <= now; });
  if (!e.signed_prekey) return Result{false, "no unexpired signed prekey: no answer", {}, {}, {}};
  BundleBody b;
  b.ik = e.ik;
  b.signed_prekey = *e.signed_prekey;
  if (!e.one_time.empty()) {
    auto first = e.one_time.begin();
    b.one_time_prekey = std::move(first->second);
    e.one_time.erase(first);  // removed when included; never handed out twice
  }
  Result res;
  res.reply = encodeBundle(s, b);
  res.reason = b.one_time_prekey ? "answered with Bundle (signed + one-time prekey)" : "answered with Bundle (signed prekey only)";
  return res;
}

Relay::Result Relay::onSealed(Suite s, ByteView msg) {
  ByteView body = msg.subspan(8);
  if (body.size() < minSealedBody(params(s))) return Result{true, "Sealed Message too short", {}, {}, {}};
  NodeId to;
  std::copy_n(body.begin(), 32, to.begin());
  Bytes copy(msg.begin(), msg.end());  // never modified
  Result res;
  if (online_.count(to)) {
    res.deliveries.push_back({to, std::move(copy)});
    res.reason = "forwarded";
  } else {
    mailbox_[to].push_back(std::move(copy));
    res.reason = "stored for offline node";
  }
  return res;
}

std::vector<Bytes> Relay::setOnline(const NodeId& id) {
  online_.insert(id);
  std::vector<Bytes> out;
  auto it = mailbox_.find(id);
  if (it != mailbox_.end()) {
    for (auto& m : it->second) out.push_back(std::move(m));
    mailbox_.erase(it);
  }
  return out;
}

std::size_t Relay::storedOneTimePrekeys(Suite s, const NodeId& id) const {
  auto it = store_.find({s, id});
  return it == store_.end() ? 0 : it->second.one_time.size();
}
std::size_t Relay::storedMessages(const NodeId& id) const {
  auto it = mailbox_.find(id);
  return it == mailbox_.end() ? 0 : it->second.size();
}

}  // namespace ecdp
