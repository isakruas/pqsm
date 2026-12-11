// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/agent.hpp"

#include <algorithm>
#include <ctime>
#include <limits>
#include <sstream>

#include "pqsm/crypto.hpp"
#include "pqsm/os.hpp"
#include "pqsm/relay.hpp"

namespace pqsm {

namespace {

constexpr std::uint16_t kAgentStateVersion = 1;
constexpr std::uint16_t kPresignedVersion = 1;
constexpr std::uint64_t kThirtyDays = 30ull * 86400;
constexpr std::uint64_t kDay = 86400;
constexpr std::size_t kKeptFinishedJobs = 200;

std::uint64_t addSat(std::uint64_t a, std::uint64_t b) {
  return a > std::numeric_limits<std::uint64_t>::max() - b ? std::numeric_limits<std::uint64_t>::max() : a + b;
}
std::string hex(const NodeId& id) { return toHex(view(id)); }
std::string shortHex(const NodeId& id) { return toHex(ByteView(id).first(8)); }
std::string suiteText(Suite s) { return std::string("0x0") + std::to_string(u8(s)); }
const char* typeText(ContentType t) {
  switch (t) {
    case ContentType::kData: return "Data";
    case ContentType::kAck: return "Acknowledgment";
    case ContentType::kRequest: return "Data Request";
    case ContentType::kRetirementNotice: return "Retirement Notice";
    case ContentType::kRelayList: return "Relay List";
  }
  return "?";
}
Hash hashOf(ByteView b) {
  Hash h{};
  Bytes d = sha256(b);
  std::copy(d.begin(), d.end(), h.begin());
  return h;
}
std::string timeText(std::uint64_t t) {
  std::time_t tt = static_cast<std::time_t>(t);
  const std::tm tm = os::utcTime(tt);
  char buf[32];
  std::strftime(buf, sizeof buf, "%Y-%m-%dT%H:%M:%SZ", &tm);
  return buf;
}
std::string listText(const RelayList& l) {
  std::string out;
  for (const RelayAddress& a : l) out += (out.empty() ? "" : " ") + relayAddressText(a);
  return out.empty() ? "(none)" : out;
}

void putStr(Writer& w, const std::string& s) {
  if (s.size() > 0xFFFF) throw std::length_error("string too long");
  w.u16(static_cast<std::uint16_t>(s.size())).str(s);
}
std::string getStr(Reader& r, const char* what) {
  const std::uint16_t n = r.u16(what);
  ByteView v = r.take(n, what);
  return std::string(v.begin(), v.end());
}
void putBytes(Writer& w, ByteView b) {
  if (b.size() > std::numeric_limits<std::uint32_t>::max()) throw std::length_error("field too large");
  w.u32(static_cast<std::uint32_t>(b.size())).raw(b);
}
Bytes getBytes(Reader& r, const char* what, std::size_t max) {
  const std::uint32_t n = r.u32(what);
  if (n > max) throw DecodeError(std::string("length of ") + what + " out of range");
  return r.bytes(n, what);
}
std::size_t getCount(Reader& r, std::size_t min_size, const char* what) {
  const std::uint32_t n = r.u32(what);
  if (n > r.remaining() / min_size) throw DecodeError(std::string("count of ") + what + " exceeds the input");
  return n;
}
Suite getSuite(Reader& r, const char* what) {
  const std::uint8_t v = r.u8(what);
  if (!suiteParams(v)) throw DecodeError(std::string("unknown suite in ") + what);
  return static_cast<Suite>(v);
}
bool getFlag(Reader& r, const char* what) {
  const std::uint8_t v = r.u8(what);
  if (v > 1) throw DecodeError(std::string("flag ") + what + " is not 0 or 1");
  return v == 1;
}
RelayAddress getAddr(Reader& r) {
  RelayAddress a = decodeRelayAddress(r);
  if (auto e = relayAddressError(a)) throw DecodeError("stored relay address: " + *e);
  return a;
}
void putLink(Writer& w, const LinkId& l) {
  encodeRelayAddress(w, l.addr);
  w.u8(l.retrieval_key ? 1 : 0);
  if (l.retrieval_key) w.raw(view(*l.retrieval_key));
}
LinkId getLink(Reader& r) {
  LinkId l;
  l.addr = getAddr(r);
  if (getFlag(r, "retrieval link")) l.retrieval_key = r.id("retrieval key");
  return l;
}
// Largest PQSM overhead of a Sealed Message for a suite: the message size
// for `content_length` bytes of content.
std::size_t sealedSize(Suite s, std::size_t content_length) {
  const SuiteParams& p = params(s);
  return 8 + 37 + p.Nenc + innerSize(p, content_length) + p.Nt;
}
std::vector<RelayAddress> tcpOf(const RelayList& l) {
  std::vector<RelayAddress> out;
  for (const RelayAddress& a : l)
    if (a.transport == kRelayTransportTcp) out.push_back(a);
  return out;
}
// An own relay list: valid, and every udp address has a tcp address of the
// same host (Publish, Fetch and retrieval use the stream).
void checkOwnList(const RelayList& l) {
  if (auto e = relayListError(l)) throw std::invalid_argument("invalid relay list: " + *e);
  for (const RelayAddress& a : l) {
    if (a.transport != kRelayTransportUdp) continue;
    const bool has_tcp = std::any_of(l.begin(), l.end(), [&](const RelayAddress& b) {
      return b.transport == kRelayTransportTcp && b.host == a.host;
    });
    if (!has_tcp)
      throw std::invalid_argument("relay list: " + relayAddressText(a) +
                                  " needs a tcp address of the same host (Publish and retrieval use the stream)");
  }
}

}  // namespace

std::string linkText(const LinkId& l) {
  return relayAddressText(l.addr) + (l.retrieval_key ? " (retrieval for " + shortHex(*l.retrieval_key) + ")" : "");
}

// ---------------------------------------------------------------- options

void AgentOptions::validate() const {
  auto fail = [](const std::string& m) { throw std::invalid_argument(m); };
  if (suites.empty()) fail("at least one suite is needed");
  for (Suite s : suites)
    if (!suiteParams(u8(s))) fail("unknown suite");
  if (!default_relays.empty()) checkOwnList(default_relays);
  if (signed_prekey_lifetime == 0 || signed_prekey_lifetime > kMaxOwnPrekeyLifetime)
    fail("signed_prekey_lifetime must be 1 second to 29 days (a not_after MUST be at most 29 days ahead)");
  if (one_time_prekey_lifetime == 0 || one_time_prekey_lifetime > kMaxOwnPrekeyLifetime)
    fail("one_time_prekey_lifetime must be 1 second to 29 days");
  if (signed_prekey_interval == 0 || signed_prekey_interval >= signed_prekey_lifetime)
    fail("signed_prekey_interval must be positive and shorter than signed_prekey_lifetime");
  if (one_time_prekeys_low > one_time_prekeys) fail("one_time_prekeys_low must not exceed one_time_prekeys");
  if (retired_key_grace > kThirtyDays - kDay)
    fail("retired_key_grace must be at most 29 days (the key MUST be deleted within 30 days)");
  if (max_send_attempts == 0) fail("max_send_attempts must be at least 1");
  if (resend_interval == 0 || fetch_timeout == 0) fail("resend_interval and fetch_timeout must be positive");
  if (retrieval_interval == 0 || retrieval_interval > kDay)
    fail("retrieval_interval must be 1 second to 1 day (SHOULD retrieve at least once a day)");
  if (max_message_size < 65535 + 8) fail("max_message_size must be at least 65543 (body_length up to 65535)");
  if (max_message_size > (1u << 30)) fail("max_message_size too large");
  if (max_datagram == 0 || max_datagram > 65507) fail("max_datagram must be 1..65507");
}

Node::Options Agent::nodeOptions() const {
  Node::Options o;
  o.suites = opts_.suites;
  o.clock = opts_.clock;
  o.test_seed = opts_.test_seed;
  o.signed_prekey_lifetime = opts_.signed_prekey_lifetime;
  o.one_time_prekey_lifetime = opts_.one_time_prekey_lifetime;
  o.max_new_peers = opts_.max_new_peers;
  o.new_peer_window = opts_.new_peer_window;
  o.fetch_timeout = 2 * opts_.fetch_timeout;
  return o;
}

// ---------------------------------------------------------- construction

std::unique_ptr<Agent> Agent::create(AgentOptions opts) {
  opts.validate();
  std::unique_ptr<Agent> a(new Agent(std::move(opts)));
  a->node_ = std::make_unique<Node>(a->nodeOptions());
  a->applied_default_ = a->opts_.default_relays;
  for (Suite s : a->opts_.suites)
    for (const NodeId& k : a->node_->ownNodeIds(s)) {
      a->presign(k);
      a->default_list_keys_.insert(k);
      a->event(AgentEvent::kInfo, "identity key " + hex(k) + " (suite " + suiteText(s) + ") created");
      if (!a->opts_.default_relays.empty()) a->stageRelayList(k, a->opts_.default_relays, "configured");
    }
  a->dirty_ = a->presigned_dirty_ = true;
  return a;
}

SecretBytes Agent::exportPresigned() const {
  Writer w;
  w.u16(kPresignedVersion);
  auto list = node_->presignedRevocations();
  w.u32(static_cast<std::uint32_t>(list.size()));
  for (const auto& [id, rev] : list) {
    w.u8(u8(node_->suiteOf(id))).raw(view(id));
    putBytes(w, rev);
  }
  SecretBytes out(w.out);
  cleanse(w.out.data(), w.out.size());
  return out;
}

namespace {
std::vector<std::tuple<Suite, NodeId, Bytes>> parsePresigned(ByteView in) {
  Reader r(in);
  if (r.u16("presigned version") != kPresignedVersion) throw DecodeError("unsupported pre-signed Revocations version");
  const std::size_t n = getCount(r, 37, "pre-signed Revocations");
  std::vector<std::tuple<Suite, NodeId, Bytes>> out;
  for (std::size_t i = 0; i < n; ++i) {
    const Suite s = getSuite(r, "suite");
    const NodeId id = r.id("key");
    Bytes rev = getBytes(r, "revocation", 1u << 16);
    RetirementMessage m = decodeRetirement(rev, SuiteSet::of(s));
    if (m.rotation() || m.suite != s || m.nodeId() != id || retirementError(m))
      throw DecodeError("not a valid Revocation of its key");
    out.emplace_back(s, id, std::move(rev));
  }
  r.expectEnd("pre-signed Revocations");
  return out;
}
}  // namespace

void Agent::validatePresigned(ByteView presigned) { (void)parsePresigned(presigned); }

SecretBytes Agent::exportState() const {
  Writer w;
  SecretBytes node_state = node_->exportState();
  w.out.reserve(node_state.size() + 65536);
  w.u16(kAgentStateVersion);
  putBytes(w, node_state.view());
  std::uint32_t durable = 0;
  for (const Outgoing& o : queue_) durable += o.durable ? 1 : 0;
  w.u32(durable);
  for (const Outgoing& o : queue_) {
    if (!o.durable) continue;
    w.u64(o.id);
    putLink(w, o.link);
    w.u8(o.datagram ? 1 : 0);
    putBytes(w, o.frame);
    putStr(w, o.what);
    w.u8(o.publish_of ? 1 : 0);
    if (o.publish_of) w.raw(view(*o.publish_of));
  }
  w.u32(static_cast<std::uint32_t>(jobs_.size()));
  for (const auto& [id, j] : jobs_) {
    w.u64(j.id).u8(static_cast<std::uint8_t>(j.kind)).u8(static_cast<std::uint8_t>(j.state));
    w.u8(j.suite_known ? 1 : 0).u8(u8(j.suite)).raw(view(j.key)).u8(j.key_fixed ? 1 : 0);
    w.raw(view(j.recipient)).raw(view(j.original)).raw(view(j.about)).u8(static_cast<std::uint8_t>(j.type));
    putBytes(w, j.content);
    w.u32(j.followed).u32(j.attempts).u32(j.fetch_tries).u64(j.created_at).u64(j.next_at);
    w.u32(static_cast<std::uint32_t>(j.sent.size()));
    for (const SentAttempt& s : j.sent) w.raw(view(s.recipient)).u64(s.sequence).raw(s.hash);
    putStr(w, j.result);
  }
  w.u32(static_cast<std::uint32_t>(inbox_.size()));
  for (const InboxItem& i : inbox_) {
    w.u64(i.id).u64(i.received_at).u8(u8(i.suite)).raw(view(i.sender)).raw(view(i.receiver)).u64(i.sequence);
    w.raw(view(i.data_id));
    putBytes(w, i.payload);
  }
  w.u32(static_cast<std::uint32_t>(successors_.size()));
  for (const auto& [k, v] : successors_)
    w.u8(u8(k.first)).raw(view(k.second)).u8(v.new_suite).raw(view(v.new_node_id)).u8(v.verified ? 1 : 0);
  w.u32(static_cast<std::uint32_t>(datagram_to_.size()));
  for (const auto& [k, v] : datagram_to_) w.raw(view(k)).u8(v ? 1 : 0);
  w.u32(static_cast<std::uint32_t>(seen_data_.size()));
  for (const auto& [k, v] : seen_data_) w.raw(view(k)).u64(v);
  w.u32(static_cast<std::uint32_t>(staged_lists_.size()));
  for (const auto& [k, pl] : staged_lists_) {
    w.raw(view(k));
    encodeRelayList(w, pl.relays);
    w.u64(pl.staged_at);
  }
  w.u32(static_cast<std::uint32_t>(default_list_keys_.size()));
  for (const NodeId& k : default_list_keys_) w.raw(view(k));
  if (applied_default_.empty()) w.u8(0);
  else encodeRelayList(w, applied_default_);
  w.u32(static_cast<std::uint32_t>(otp_at_.size()));
  for (const auto& [k, ids] : otp_at_) {
    w.raw(view(k.first));
    encodeRelayAddress(w, k.second);
    w.u32(static_cast<std::uint32_t>(ids.size()));
    for (std::uint32_t id : ids) w.u32(id);
  }
  w.u32(static_cast<std::uint32_t>(relay_of_.size()));
  for (const auto& [k, a] : relay_of_) {
    w.u8(u8(k.first)).raw(view(k.second));
    encodeRelayAddress(w, a);
  }
  w.u32(static_cast<std::uint32_t>(list_sent_.size()));
  for (const auto& [k, p] : list_sent_) w.raw(view(k)).raw(view(p));
  w.u64(next_id_).u64(last_self_check_);
  SecretBytes out(w.out);
  cleanse(w.out.data(), w.out.size());
  return out;
}

std::unique_ptr<Agent> Agent::load(ByteView state, ByteView presigned, AgentOptions opts) {
  opts.validate();
  std::unique_ptr<Agent> a(new Agent(std::move(opts)));
  Reader r(state);
  const std::uint16_t v = r.u16("agent state version");
  if (v != kAgentStateVersion)
    throw DecodeError("agent state version " + std::to_string(v) + " is not supported (this build reads version " +
                      std::to_string(kAgentStateVersion) + ")");
  {
    const std::uint32_t n = r.u32("node state length");
    ByteView ns = r.take(n, "node state");
    a->node_ = Node::importState(ns, a->nodeOptions());
  }
  Node& node = *a->node_;
  for (Suite s : a->opts_.suites)
    if (!node.supports(s)) throw DecodeError("the configuration names a suite that the stored node does not support");
  auto ownKey = [&](const NodeId& k) {
    for (Suite s : a->opts_.suites)
      if (node.isOwnNodeId(s, k)) return true;
    return false;
  };
  for (auto& [s, id, rev] : parsePresigned(presigned)) {
    if (!node.supports(s) || !node.isOwnNodeId(s, id)) throw DecodeError("pre-signed Revocation of an unknown key");
    node.holdPresignedRevocation(id, rev);
  }
  const std::size_t n_q = getCount(r, 25, "outgoing");
  for (std::size_t i = 0; i < n_q; ++i) {
    Outgoing o;
    o.id = r.u64("outgoing id");
    o.link = getLink(r);
    o.datagram = getFlag(r, "datagram");
    if (o.datagram != (o.link.addr.transport == kRelayTransportUdp) || (o.datagram && o.link.retrieval_key))
      throw DecodeError("outgoing transport inconsistent");
    o.frame = getBytes(r, "outgoing frame", 1u << 30);
    o.what = getStr(r, "outgoing description");
    if (getFlag(r, "publish flag")) o.publish_of = r.id("publish key");
    if (!a->queue_.empty() && o.id <= a->queue_.back().id) throw DecodeError("outgoing out of order");
    a->queue_.push_back(std::move(o));
  }
  const std::size_t n_jobs = getCount(r, 150, "jobs");
  for (std::size_t i = 0; i < n_jobs; ++i) {
    Job j;
    j.id = r.u64("job id");
    const std::uint8_t kind = r.u8("job kind"), st = r.u8("job state");
    if (kind < 1 || kind > 5 || st < 1 || st > 5) throw DecodeError("unknown job kind or state");
    j.kind = static_cast<JobKind>(kind);
    j.state = static_cast<JobState>(st);
    j.suite_known = getFlag(r, "suite known");
    j.suite = getSuite(r, "job suite");
    j.key = r.id("job key");
    j.key_fixed = getFlag(r, "key fixed");
    j.recipient = r.id("recipient");
    j.original = r.id("original");
    j.about = r.id("about");
    const std::uint8_t t = r.u8("content type");
    if (t < 1 || t > 5) throw DecodeError("unknown content type");
    j.type = static_cast<ContentType>(t);
    j.content = getBytes(r, "job content", 1u << 30);
    if (j.kind != JobKind::kRelayList && !contentOk(t, j.content)) throw DecodeError("job content violates its content type");
    j.followed = r.u32("followed");
    j.attempts = r.u32("attempts");
    j.fetch_tries = r.u32("fetch tries");
    j.created_at = r.u64("created");
    j.next_at = r.u64("next");
    const std::size_t n_sent = getCount(r, 72, "attempts");
    for (std::size_t k = 0; k < n_sent; ++k) j.sent.push_back({r.id("attempt recipient"), r.u64("attempt sequence"), r.id("attempt hash")});
    j.result = getStr(r, "job result");
    if (j.key_fixed && !node.isOwnNodeId(j.suite, j.key)) throw DecodeError("job with an unknown sending key");
    if (!a->jobs_.empty() && j.id <= a->jobs_.rbegin()->first) throw DecodeError("jobs out of order");
    // Fetches did not survive the restart.
    if (j.state == JobState::kFetching) j.state = JobState::kNeedBundle;
    a->jobs_.emplace(j.id, std::move(j));
  }
  const std::size_t n_inbox = getCount(r, 125, "inbox");
  for (std::size_t i = 0; i < n_inbox; ++i) {
    InboxItem it;
    it.id = r.u64("inbox id");
    it.received_at = r.u64("received");
    it.suite = getSuite(r, "inbox suite");
    it.sender = r.id("sender");
    it.receiver = r.id("receiver");
    it.sequence = r.u64("sequence");
    it.data_id = r.id("data id");
    it.payload = getBytes(r, "payload", 1u << 30);
    if (!a->inbox_.empty() && it.id <= a->inbox_.back().id) throw DecodeError("inbox out of order");
    a->inbox_.push_back(std::move(it));
  }
  const std::size_t n_succ = getCount(r, 67, "successors");
  for (std::size_t i = 0; i < n_succ; ++i) {
    const Suite s = getSuite(r, "suite");
    const NodeId n = r.id("rotated");
    Successor sc;
    sc.new_suite = r.u8("new suite");
    sc.new_node_id = r.id("successor");
    sc.verified = getFlag(r, "verified");
    if (!a->successors_.empty() && std::make_pair(s, n) <= a->successors_.rbegin()->first)
      throw DecodeError("successors out of order");
    a->successors_.emplace(std::make_pair(s, n), sc);
  }
  const std::size_t n_tr = getCount(r, 33, "transports");
  for (std::size_t i = 0; i < n_tr; ++i) {
    const NodeId n = r.id("recipient");
    const bool dg = getFlag(r, "datagram");
    if (!a->datagram_to_.empty() && n <= a->datagram_to_.rbegin()->first) throw DecodeError("transports out of order");
    a->datagram_to_.emplace(n, dg);
  }
  const std::size_t n_seen = getCount(r, 40, "seen data");
  for (std::size_t i = 0; i < n_seen; ++i) {
    const NodeId n = r.id("data id");
    if (!a->seen_data_.empty() && n <= a->seen_data_.rbegin()->first) throw DecodeError("seen data out of order");
    a->seen_data_.emplace(n, r.u64("seen time"));
  }
  const std::size_t n_pend = getCount(r, 32 + 6 + 8, "staged relay lists");
  for (std::size_t i = 0; i < n_pend; ++i) {
    const NodeId k = r.id("staged key");
    StagedList pl;
    pl.relays = decodeRelayList(r);
    pl.staged_at = r.u64("staged at");
    try {
      checkOwnList(pl.relays);
    } catch (const std::invalid_argument& e) {
      throw DecodeError(e.what());
    }
    if (!ownKey(k)) throw DecodeError("staged relay list of an unknown key");
    if (!a->staged_lists_.empty() && k <= a->staged_lists_.rbegin()->first) throw DecodeError("staged lists out of order");
    a->staged_lists_.emplace(k, std::move(pl));
  }
  const std::size_t n_def = getCount(r, 32, "default-list keys");
  for (std::size_t i = 0; i < n_def; ++i) {
    const NodeId k = r.id("default-list key");
    if (!ownKey(k)) throw DecodeError("default-list key unknown");
    if (!a->default_list_keys_.empty() && k <= *a->default_list_keys_.rbegin()) throw DecodeError("default-list keys out of order");
    a->default_list_keys_.insert(k);
  }
  {
    Reader peek = r;
    if (peek.u8("applied default count") == 0) (void)r.u8("applied default count");
    else a->applied_default_ = decodeRelayList(r);
  }
  const std::size_t n_otp = getCount(r, 32 + 5 + 4, "published one-time prekeys");
  for (std::size_t i = 0; i < n_otp; ++i) {
    const NodeId k = r.id("otp key");
    RelayAddress addr = getAddr(r);
    std::set<std::uint32_t> ids;
    const std::size_t n = getCount(r, 4, "otp ids");
    for (std::size_t j = 0; j < n; ++j) {
      const std::uint32_t id = r.u32("otp id");
      if (!ids.empty() && id <= *ids.rbegin()) throw DecodeError("otp ids out of order");
      ids.insert(id);
    }
    if (!ownKey(k)) throw DecodeError("published one-time prekeys of an unknown key");
    auto key = std::make_pair(k, std::move(addr));
    if (!a->otp_at_.empty() && key <= a->otp_at_.rbegin()->first) throw DecodeError("published prekeys out of order");
    a->otp_at_.emplace(std::move(key), std::move(ids));
  }
  const std::size_t n_rel = getCount(r, 33 + 5, "recipient relays");
  for (std::size_t i = 0; i < n_rel; ++i) {
    const Suite s = getSuite(r, "recipient suite");
    const NodeId n = r.id("recipient");
    RelayAddress addr = getAddr(r);
    auto key = std::make_pair(s, n);
    if (!a->relay_of_.empty() && key <= a->relay_of_.rbegin()->first) throw DecodeError("recipient relays out of order");
    a->relay_of_.emplace(key, std::move(addr));
  }
  const std::size_t n_ls = getCount(r, 64, "relay lists sent");
  for (std::size_t i = 0; i < n_ls; ++i) {
    std::pair<NodeId, NodeId> kp{r.id("list key"), r.id("list peer")};
    if (!a->list_sent_.empty() && kp <= *a->list_sent_.rbegin()) throw DecodeError("relay lists sent out of order");
    a->list_sent_.insert(kp);
  }
  a->next_id_ = r.u64("next id");
  a->last_self_check_ = r.u64("last self check");
  r.expectEnd("agent state");
  std::uint64_t max_id = 0;
  for (const Outgoing& o : a->queue_) max_id = std::max(max_id, o.id);
  if (!a->jobs_.empty()) max_id = std::max(max_id, a->jobs_.rbegin()->first);
  if (!a->inbox_.empty()) max_id = std::max(max_id, a->inbox_.back().id);
  if (a->next_id_ <= max_id) throw DecodeError("id counter below a used id");
  // Answers to Fetches sent before the restart can no longer arrive.
  node.dropAllFetches();
  a->dirty_ = a->presigned_dirty_ = false;
  return a;
}

// ----------------------------------------------------------- the effects

void Agent::enqueue(const LinkId& link, bool datagram, Bytes frame, bool durable, std::string what,
                    std::optional<NodeId> publish_of) {
  Outgoing o;
  o.id = newId();
  o.link = link;
  o.datagram = datagram;
  o.frame = std::move(frame);
  o.durable = durable;
  o.what = std::move(what);
  o.publish_of = publish_of;
  queue_.push_back(std::move(o));
  dirty_ = true;
}

void Agent::sent(std::uint64_t id) {
  auto it = std::find_if(queue_.begin(), queue_.end(), [&](const Outgoing& o) { return o.id == id; });
  if (it == queue_.end()) return;
  if (it->durable) dirty_ = true;
  if (it->publish_of) {
    // Prekeys of the key are now published at that relay.
    const NodeId key = *it->publish_of;
    const RelayAddress addr = it->link.addr;
    queue_.erase(it);
    if (!node_->keyForgotten(key) && !node_->isRetiredKey(key)) {
      node_->notePublished(key, addr);
      dirty_ = true;
    }
    commitStagedLists();
    return;
  }
  queue_.erase(it);
}

void Agent::delivered(std::uint64_t id) {
  if (std::erase_if(inbox_, [&](const InboxItem& i) { return i.id == id; })) dirty_ = true;
}

std::vector<AgentEvent> Agent::takeEvents() {
  std::vector<AgentEvent> out;
  out.swap(events_);
  return out;
}

std::vector<LinkId> Agent::takeCloseRequests() {
  std::vector<LinkId> out;
  out.swap(close_requests_);
  return out;
}

bool Agent::linkConnected(const LinkId& link) const {
  auto it = links_.find(link);
  return it != links_.end() && it->second.connected;
}

std::optional<std::uint64_t> Agent::lastRetrieval(const NodeId& key, const RelayAddress& relay) const {
  auto it = last_retrieved_.find({key, relay});
  if (it == last_retrieved_.end()) return std::nullopt;
  return it->second;
}

// ---------------------------------------------------------------- relays

std::vector<RelayAddress> Agent::ownPublishRelays(const NodeId& key) const {
  std::vector<RelayAddress> out = tcpOf(node_->relayList(key));
  if (auto it = staged_lists_.find(key); it != staged_lists_.end())
    for (const RelayAddress& a : tcpOf(it->second.relays))
      if (std::find(out.begin(), out.end(), a) == out.end()) out.push_back(a);
  return out;
}

void Agent::setRelayList(const NodeId& key, const RelayList& relays) {
  bool own = false;
  for (Suite s : opts_.suites) own = own || node_->isOwnNodeId(s, key);
  if (!own) throw std::invalid_argument("not an identity key of this node");
  if (!node_->keyUsable(key)) throw std::logic_error("the key is retired: its relay list does not change");
  checkOwnList(relays);
  default_list_keys_.erase(key);
  dirty_ = true;
  stageRelayList(key, relays, "set");
}

void Agent::useDefaultRelays(const NodeId& key) {
  if (!node_->keyUsable(key)) throw std::logic_error("the key is retired");
  default_list_keys_.insert(key);
  dirty_ = true;
  if (!opts_.default_relays.empty()) stageRelayList(key, opts_.default_relays, "configured");
}

void Agent::applyDefaultRelays() {
  if (opts_.default_relays == applied_default_) return;
  applied_default_ = opts_.default_relays;
  dirty_ = true;
  if (opts_.default_relays.empty()) return;
  for (const NodeId& k : std::vector<NodeId>(default_list_keys_.begin(), default_list_keys_.end()))
    if (node_->keyUsable(k)) stageRelayList(k, opts_.default_relays, "configured");
}

void Agent::stageRelayList(const NodeId& key, const RelayList& relays, const char* why) {
  checkOwnList(relays);
  auto pend = staged_lists_.find(key);
  if (pend != staged_lists_.end() && pend->second.relays == relays) return;
  if (pend == staged_lists_.end() && node_->relayList(key) == relays) return;
  if (pend != staged_lists_.end() && node_->relayList(key) == relays) {
    staged_lists_.erase(pend);  // back to the list in effect
    dirty_ = true;
    return;
  }
  staged_lists_[key] = StagedList{relays, now()};
  dirty_ = true;
  event(AgentEvent::kInfo, std::string("relay list of ") + hex(key) + " (" + why + "): " + listText(relays) +
                               "; publishing at its new relays before it takes effect");
  // Prekeys are published at a relay before the relay is in a list that the
  // node gives to other nodes.
  const RelayList& current = node_->relayList(key);
  for (const RelayAddress& a : tcpOf(relays))
    if (std::find(current.begin(), current.end(), a) == current.end()) publishKey(key, a, opts_.one_time_prekeys);
  commitStagedLists();
}

void Agent::commitStagedLists() {
  for (auto it = staged_lists_.begin(); it != staged_lists_.end();) {
    const NodeId key = it->first;
    if (!node_->keyUsable(key)) {
      it = staged_lists_.erase(it);
      dirty_ = true;
      continue;
    }
    const RelayList& current = node_->relayList(key);
    const auto published = node_->publishedRelays(key);
    bool ready = true;
    for (const RelayAddress& a : tcpOf(it->second.relays)) {
      if (std::find(current.begin(), current.end(), a) != current.end()) continue;
      auto p = published.find(a);
      if (p == published.end() || p->second < it->second.staged_at) ready = false;
    }
    if (!ready) {
      ++it;
      continue;
    }
    const RelayList list = it->second.relays;
    it = staged_lists_.erase(it);
    node_->setRelayList(key, list);
    dirty_ = true;
    event(AgentEvent::kInfo, "relay list of " + hex(key) + " in effect: " + listText(list));
    listChanged(key);
  }
}

void Agent::listChanged(const NodeId& key) {
  // The new list goes to every peer of the key in a Relay List content.
  std::erase_if(list_sent_, [&](const auto& kp) { return kp.first == key; });
  const Suite s = node_->suiteOf(key);
  for (const Node::PeerInfo& p : node_->peers(key)) {
    if (node_->retirementStatus(s, p.node_id).retired()) continue;
    addRelayListJob(key, p.node_id);
  }
  dirty_ = true;
}

void Agent::addRelayListJob(const NodeId& key, const NodeId& peer) {
  for (auto& [id, j] : jobs_)
    if (j.kind == JobKind::kRelayList && j.key == key && j.recipient == peer && j.state != JobState::kDone &&
        j.state != JobState::kFailed)
      return;  // one unsent Relay List per peer: it sends the list current at that time
  Job j;
  j.kind = JobKind::kRelayList;
  j.suite_known = true;
  j.suite = node_->suiteOf(key);
  j.key = key;
  j.key_fixed = true;
  j.recipient = j.original = peer;
  j.type = ContentType::kRelayList;
  addJob(std::move(j));
}

std::optional<RelayList> Agent::stagedRelayList(const NodeId& key) const {
  auto it = staged_lists_.find(key);
  if (it == staged_lists_.end()) return std::nullopt;
  return it->second.relays;
}

std::optional<Contact> Agent::contact(const NodeId& key) const {
  bool own = false;
  for (Suite s : opts_.suites) own = own || node_->isOwnNodeId(s, key);
  if (!own || !node_->keyUsable(key) || node_->relayList(key).empty()) return std::nullopt;
  return Contact{node_->suiteOf(key), key, node_->relayList(key)};
}

void Agent::addContact(const Contact& c) {
  node_->addContact(c);
  dirty_ = true;
  event(AgentEvent::kInfo, "Contact of " + hex(c.node_id) + " (suite " + suiteText(c.suite) + "): " + listText(c.relays));
  runJobs();
}

std::optional<RelayAddress> Agent::relayFor(Suite s, const NodeId& n) const {
  auto pr = node_->peerRelays(s, n);
  if (!pr) return std::nullopt;
  const std::vector<RelayAddress> tcp = tcpOf(pr->relays);
  if (tcp.empty()) return std::nullopt;
  if (auto it = relay_of_.find({s, n}); it != relay_of_.end())
    if (std::find(tcp.begin(), tcp.end(), it->second) != tcp.end()) return it->second;
  return tcp.front();
}

void Agent::switchRelay(Suite s, const NodeId& n, const RelayAddress& failed) {
  auto pr = node_->peerRelays(s, n);
  if (!pr) return;
  const std::vector<RelayAddress> tcp = tcpOf(pr->relays);
  if (tcp.size() < 2) return;
  auto it = std::find(tcp.begin(), tcp.end(), failed);
  const RelayAddress next = it == tcp.end() ? tcp.front() : tcp[(static_cast<std::size_t>(it - tcp.begin()) + 1) % tcp.size()];
  if (relay_of_[{s, n}] == next) return;
  relay_of_[{s, n}] = next;
  dirty_ = true;
  event(AgentEvent::kInfo, "relay " + relayAddressText(failed) + " does not answer for " + hex(n) + ": using " +
                               relayAddressText(next));
}

std::size_t Agent::heldAt(const NodeId& key, const RelayAddress& relay) {
  auto it = otp_at_.find({key, relay});
  if (it == otp_at_.end()) return 0;
  const std::uint64_t t = now();
  const std::size_t before = it->second.size();
  std::erase_if(it->second, [&](std::uint32_t id) {
    return !node_->holdsPrekey(key, PrekeyKind::kOneTime, id) ||
           node_->prekeyRecord(key, PrekeyKind::kOneTime, id).not_after <= t;
  });
  if (it->second.size() != before) dirty_ = true;
  const std::size_t n = it->second.size();
  if (n == 0) otp_at_.erase(it);
  return n;
}

void Agent::restock(const NodeId& key, const RelayAddress& relay, bool force) {
  if (!node_->keyUsable(key)) return;
  const std::size_t held = heldAt(key, relay);
  const std::uint32_t add = held < opts_.one_time_prekeys_low ? opts_.one_time_prekeys - static_cast<std::uint32_t>(held) : 0;
  if (force || add) publishKey(key, relay, add);
}

void Agent::publishKey(const NodeId& key, const RelayAddress& relay, std::uint32_t one_time) {
  if (!node_->keyUsable(key)) return;
  std::vector<std::uint32_t> ids;
  if (one_time) ids = node_->addOneTimePrekeys(key, one_time);
  if (!ids.empty()) otp_at_[{key, relay}].insert(ids.begin(), ids.end());
  for (Bytes& m : node_->makePublish(key, ids))
    enqueue(general(relay), false, std::move(m), true,
            "Publish of " + shortHex(key) + " (" + std::to_string(ids.size()) + " one-time prekeys)", key);
  dirty_ = true;
}

void Agent::republish(const NodeId& key, const RelayAddress& relay, const std::string& why) {
  if (!node_->keyUsable(key)) return;
  const std::vector<RelayAddress> where = ownPublishRelays(key);
  if (std::find(where.begin(), where.end(), relay) == where.end()) return;
  event(AgentEvent::kInfo, "relay " + relayAddressText(relay) + " " + why + " for " + hex(key) + ": publishing again");
  // The signed prekey and the one-time prekeys published there that are
  // still held and unexpired (the relay ignores those it handed out).
  const std::vector<std::uint32_t> unexpired = node_->unexpiredOneTimePrekeyIds(key);
  std::vector<std::uint32_t> ids;
  if (auto it = otp_at_.find({key, relay}); it != otp_at_.end())
    for (std::uint32_t id : it->second)
      if (std::find(unexpired.begin(), unexpired.end(), id) != unexpired.end()) ids.push_back(id);
  for (Bytes& m : node_->makePublish(key, ids))
    enqueue(general(relay), false, std::move(m), true,
            "Publish of " + shortHex(key) + " (" + std::to_string(ids.size()) + " one-time prekeys, again)", key);
  dirty_ = true;
  restock(key, relay, false);
}

void Agent::purgePublishes(const NodeId& key) {
  // A retired identity's prekeys are never published, also not those queued
  // before it was retired.
  if (std::erase_if(queue_, [&](const Outgoing& o) { return o.publish_of && *o.publish_of == key; })) dirty_ = true;
  if (staged_lists_.erase(key)) dirty_ = true;
}

void Agent::publishAll() {
  for (Suite s : opts_.suites)
    for (const NodeId& k : node_->ownNodeIds(s))
      if (node_->keyUsable(k))
        for (const RelayAddress& a : ownPublishRelays(k)) publishKey(k, a, opts_.one_time_prekeys);
}

// ------------------------------------------------------------ connections

bool Agent::retrieves(const NodeId& key) const {
  const Suite s = node_->suiteOf(key);
  return !node_->keyForgotten(key) && node_->canSign(key) && !node_->ownRetirement(key).revoked &&
         node_->retirementStatus(s, key).state != RetirementState::kRevoked;
}

std::set<LinkId> Agent::wantedLinks() const {
  std::set<LinkId> out;
  const std::uint64_t t = now();
  for (Suite s : opts_.suites)
    for (const NodeId& k : node_->ownNodeIds(s)) {
      if (!retrieves(k)) continue;
      for (const RelayAddress& a : node_->retrievalRelays(k)) {
        auto r = retry_.find({k, a});
        if (r != retry_.end() && r->second.retry_at > t) continue;
        out.insert(LinkId{a, k});
      }
    }
  for (const Outgoing& o : queue_)
    if (!o.datagram) out.insert(o.link);
  for (const auto& [id, j] : jobs_) {
    if (j.state == JobState::kFetching && j.fetch_relay) out.insert(general(*j.fetch_relay));
    if (j.state == JobState::kNeedBundle && j.suite_known && t >= j.next_at)
      if (auto r = relayFor(j.suite, j.recipient)) out.insert(general(*r));
  }
  return out;
}

void Agent::onConnected(const LinkId& link) {
  LinkState& l = links_[link];
  l = LinkState{};
  l.connected = true;
  l.connected_at = now();
  event(AgentEvent::kDebug, "connected: " + linkText(link));
  if (link.retrieval_key) {
    const NodeId key = *link.retrieval_key;
    if (!retrieves(key)) {
      close_requests_.push_back(link);
      return;
    }
    // "Retrieving Stored Messages", step 1.
    enqueue(link, false, encodeRetrieveRequest(node_->suiteOf(key), key), false, "Retrieve Request for " + shortHex(key));
    l.phase = Phase::kRequested;
    return;
  }
  runJobs();
}

void Agent::retrievalFailed(const LinkId& link) {
  RetrievalRetry& r = retry_[{*link.retrieval_key, link.addr}];
  r.failures = std::min<std::uint32_t>(r.failures + 1, 20);
  const std::uint64_t delay = std::min<std::uint64_t>(5ull << std::min<std::uint32_t>(r.failures, 10), 3600);
  r.retry_at = addSat(now(), delay);
  event(AgentEvent::kWarn, "retrieval at " + linkText(link) + " failed; retrying in " + std::to_string(delay) + " s");
}

void Agent::onConnectFailed(const LinkId& link) {
  links_.erase(link);
  if (link.retrieval_key) {
    retrievalFailed(link);
    return;
  }
  // The relay does not answer: messages for its recipients go to another
  // relay of their lists.
  std::erase_if(queue_, [&](const Outgoing& o) { return o.link == link && !o.durable; });
  std::set<std::pair<Suite, NodeId>> moved;
  for (auto& [id, j] : jobs_) {
    if (j.state != JobState::kNeedBundle && j.state != JobState::kFetching) continue;
    if (!j.suite_known) continue;
    auto r = relayFor(j.suite, j.recipient);
    const bool via = (j.state == JobState::kFetching && j.fetch_relay == link.addr) || (r && *r == link.addr);
    if (!via) continue;
    if (j.state == JobState::kFetching) {
      node_->dropFetch(j.suite, j.recipient);
      j.state = JobState::kNeedBundle;
      j.fetch_tries++;
    }
    if (moved.insert({j.suite, j.recipient}).second) switchRelay(j.suite, j.recipient, link.addr);
    j.next_at = now();
  }
  dirty_ = true;
}

void Agent::onDisconnected(const LinkId& link) {
  auto it = links_.find(link);
  if (it == links_.end() || !it->second.connected) return;
  const bool completed = it->second.completed_at.has_value();
  links_.erase(it);
  // Messages bound to that connection are void.
  std::erase_if(queue_, [&](const Outgoing& o) { return o.link == link && !o.durable; });
  if (link.retrieval_key) {
    if (!completed) retrievalFailed(link);
  } else {
    for (auto& [id, j] : jobs_) {
      if (j.state != JobState::kFetching || j.fetch_relay != link.addr) continue;
      node_->dropFetch(j.suite, j.recipient);
      j.state = JobState::kNeedBundle;
      j.next_at = now();
    }
  }
  dirty_ = true;
  event(AgentEvent::kDebug, "disconnected: " + linkText(link));
}

bool Agent::onFrame(const LinkId& link, ByteView msg) {
  auto it = links_.find(link);
  if (it == links_.end() || !it->second.connected) return false;
  if (link.retrieval_key) return onRetrievalFrame(link, it->second, msg);
  if (Relay::isRetrievalMessage(msg)) {
    event(AgentEvent::kError, "relay " + relayAddressText(link.addr) + " sent a retrieval message on a connection without retrieval");
    return false;
  }
  processMessage(link, msg);
  return true;
}

// ------------------------------------------------------------- retrieval

bool Agent::onRetrievalFrame(const LinkId& link, LinkState& l, ByteView msg) {
  const NodeId key = *link.retrieval_key;
  const std::string where = relayAddressText(link.addr);
  auto protocolError = [&](const std::string& why) {
    event(AgentEvent::kError, "retrieval of " + shortHex(key) + " at " + where + ": " + why + "; closing");
    return false;
  };
  OuterHeader h;
  try {
    h = decodeHeader(msg, node_->supportedSuites());
  } catch (const DecodeError& e) {
    return protocolError(std::string("malformed message: ") + e.what());
  }
  const Suite s = node_->suiteOf(key);
  switch (h.type) {
    case MsgType::kChallenge: {
      if (l.phase != Phase::kRequested || h.suite != s) return protocolError("unexpected Challenge");
      ChallengeValue c;
      try {
        c = decodeChallengeBody(msg.subspan(8));
      } catch (const DecodeError& e) {
        return protocolError(e.what());
      }
      Bytes retrieve;
      try {
        // Step 3: signed over the challenge and the address at which the
        // node reached the relay.
        retrieve = node_->makeRetrieve(key, c, link.addr);
      } catch (const std::exception& e) {
        return protocolError(std::string("cannot sign the Retrieve: ") + e.what());
      }
      enqueue(link, false, std::move(retrieve), false, "Retrieve for " + shortHex(key));
      l.phase = Phase::kRetrieveSent;
      return true;
    }
    case MsgType::kSealed: {
      if (l.phase != Phase::kRetrieveSent && l.phase != Phase::kRetrieving) return protocolError("Sealed Message before the Retrieve");
      l.phase = Phase::kRetrieving;
      ++l.received;
      if (processMessage(link, msg)) l.peer_limited = true;
      return true;
    }
    case MsgType::kRetrievalEnd: {
      if (l.phase != Phase::kRetrieveSent && l.phase != Phase::kRetrieving) return protocolError("unexpected Retrieval End");
      RetrievalEndBody b;
      try {
        b = decodeRetrievalEndBody(msg.subspan(8));
      } catch (const DecodeError& e) {
        return protocolError(e.what());
      }
      if (h.suite != s || b.batch != l.expected_batch || b.count != l.received)
        return protocolError("Retrieval End of batch " + std::to_string(b.batch) + " with count " + std::to_string(b.count) +
                             " does not match the " + std::to_string(l.received) + " message(s) of batch " +
                             std::to_string(l.expected_batch));
      if (l.peer_limited) {
        // SHOULD NOT acknowledge a batch with a message rejected only by the
        // limit on new peer records: retrieve it again on a new connection.
        event(AgentEvent::kWarn, "retrieval of " + shortHex(key) + " at " + where + ": batch " + std::to_string(b.batch) +
                                     " had a message rejected only by the limit on new peer records; not acknowledged, "
                                     "retrieving again on a new connection");
        return false;
      }
      enqueue(link, false, encodeRetrievalAck(s, b.batch), false, "Retrieval Ack of batch " + std::to_string(b.batch));
      l.phase = Phase::kRetrieving;
      l.expected_batch++;
      l.received = 0;
      if (b.batch == 0) {
        l.completed_at = now();
        last_retrieved_[{key, link.addr}] = now();
        retry_.erase({key, link.addr});
        event(AgentEvent::kDebug, "retrieved " + std::to_string(b.count) + " message(s) of " + shortHex(key) + " at " + where);
        if (node_->noteRetrieved(key, link.addr)) {
          dirty_ = true;
          event(AgentEvent::kInfo, "relay " + where + " removed from the list of " + hex(key) +
                                       ": retrieved once 30 days after the last Publish there; no longer retrieved");
          close_requests_.push_back(link);
        }
        const RelayList& list = node_->relayList(key);
        if (std::find(list.begin(), list.end(), link.addr) != list.end()) restock(key, link.addr, false);
        retiredKeyHousekeeping();
      }
      return true;
    }
    case MsgType::kBundle:
    case MsgType::kRevocation:
    case MsgType::kRotation:
      processMessage(link, msg);
      return true;
    default:
      return protocolError("unexpected message type");
  }
}

std::uint64_t Agent::renewAt(const LinkId& link, const LinkState& l) const {
  std::uint64_t at = addSat(l.connected_at, opts_.retrieval_interval);
  const NodeId key = *link.retrieval_key;
  const OwnRetirement& own = node_->ownRetirement(key);
  // A rotated key retrieves once more after its grace period, before its
  // identity private key is deleted.
  if (own.retired && own.since && !own.revoked && !own.exposed) {
    const std::uint64_t g = addSat(*own.since, opts_.retired_key_grace);
    if (l.completed_at && *l.completed_at < g) at = std::min(at, g);
  }
  return at;
}

// ------------------------------------------------------------- receiving

bool Agent::processMessage(const LinkId& link, ByteView msg) {
  ReceiveResult res = node_->receive(msg);
  dirty_ = true;
  if (const auto* a = std::get_if<Accepted>(&res)) {
    onAccepted(*a, msg);
  } else if (const auto* b = std::get_if<ValidBundle>(&res)) {
    onBundle(link, *b);
  } else if (const auto* r = std::get_if<RetirementAccepted>(&res)) {
    onRetirement(*r);
  } else {
    const auto& rj = std::get<Rejected>(res);
    event(AgentEvent::kDebug, "message from " + relayAddressText(link.addr) + " rejected at step " +
                                  std::to_string(rj.step) + ": " + rj.reason);
    if (rj.peer_limit) return true;
    // A Retirement message that changes nothing (the status is known
    // already) still answers the Fetches for its Node Identifier, and can
    // verify a successor later.
    if (msg.size() > 2 && (msg[1] == static_cast<std::uint8_t>(MsgType::kRevocation) ||
                           msg[1] == static_cast<std::uint8_t>(MsgType::kRotation))) {
      try {
        const RetirementMessage m = decodeRetirement(msg, node_->supportedSuites());
        const NodeId n = m.nodeId();
        if (const RotationBody* rot = m.rotation()) {
          auto sc = successors_.find({m.suite, n});
          if (sc != successors_.end() && !sc->second.verified && node_->verifySuccessorLater(msg).value_or(false)) {
            sc->second.verified = true;
            event(AgentEvent::kInfo, "successor " + hex(rot->new_node_id) + " of " + hex(n) + " verified later");
          }
        }
        for (auto& [id, j] : jobs_) {
          if (j.state != JobState::kFetching || j.recipient != n) continue;
          if (!node_->retirementStatus(m.suite, n).retired()) continue;
          j.state = JobState::kNeedBundle;
          j.next_at = now();
          followOrFail(j);
        }
        runJobs();
      } catch (const DecodeError&) {
      }
    }
  }
  return false;
}

void Agent::onAccepted(const Accepted& a, ByteView msg) {
  const Hash h = hashOf(msg);
  event(AgentEvent::kInfo, std::string("accepted ") + typeText(a.content_type) + " from " + hex(a.sender) +
                               " (sequence " + std::to_string(a.sequence) + ") at " + hex(a.receiver));
  switch (a.content_type) {
    case ContentType::kData: {
      DataContent d = decodeData(a.content);
      for (auto& [id, j] : jobs_) {
        if (j.kind != JobKind::kRequest || j.state != JobState::kAwaitAck) continue;
        if (!std::equal(j.content.begin(), j.content.end(), d.data_id.begin())) continue;
        if (std::any_of(j.sent.begin(), j.sent.end(), [&](const SentAttempt& s) { return s.recipient == a.sender; }))
          finish(j, JobState::kDone, "requested data received");
      }
      if (seen_data_.count(d.data_id)) {
        event(AgentEvent::kInfo, "data " + hex(d.data_id) + " was delivered before: not delivered again");
      } else {
        seen_data_[d.data_id] = now();
        InboxItem it;
        it.id = newId();
        it.received_at = now();
        it.suite = a.suite;
        it.sender = a.sender;
        it.receiver = a.receiver;
        it.sequence = a.sequence;
        it.data_id = d.data_id;
        it.payload = std::move(d.payload);
        inbox_.push_back(std::move(it));
      }
      if (opts_.acknowledge_data && node_->keyUsable(a.receiver)) {
        Job j;
        j.kind = JobKind::kAnswer;
        j.suite_known = true;
        j.suite = a.suite;
        j.key = a.receiver;
        j.key_fixed = true;
        j.recipient = j.original = a.sender;
        j.type = ContentType::kAck;
        j.content = encodeAck(AckContent{a.sequence, h, static_cast<std::uint8_t>(AckStatus::kSuccess)});
        addJob(std::move(j));
      }
      break;
    }
    case ContentType::kAck: {
      const AckContent ack = decodeAck(a.content);
      for (auto& [id, j] : jobs_) {
        if (j.state != JobState::kAwaitAck) continue;
        const bool match = std::any_of(j.sent.begin(), j.sent.end(), [&](const SentAttempt& s) {
          return s.recipient == a.sender && s.sequence == ack.acked_sequence && s.hash == ack.message_hash;
        });
        if (!match) continue;
        if (ack.status == static_cast<std::uint8_t>(AckStatus::kSuccess))
          finish(j, JobState::kDone, "acknowledged by " + hex(a.sender));
        else if (ack.status == static_cast<std::uint8_t>(AckStatus::kNotFound))
          finish(j, JobState::kFailed, "the recipient answered Not Found");
        else
          finish(j, JobState::kFailed, "the recipient reported a processing error");
      }
      break;
    }
    case ContentType::kRequest: {
      if (!opts_.answer_data_requests || !node_->keyUsable(a.receiver)) break;
      const RequestContent rq = decodeRequest(a.content);
      std::optional<Bytes> data = lookupOffer ? lookupOffer(rq.data_id) : std::nullopt;
      Job j;
      j.kind = JobKind::kAnswer;
      j.suite_known = true;
      j.suite = a.suite;
      j.key = a.receiver;
      j.key_fixed = true;
      j.recipient = j.original = a.sender;
      if (data && sealedSize(a.suite, 32 + data->size()) <= opts_.max_message_size) {
        j.type = ContentType::kData;
        j.content = encodeData(DataContent{rq.data_id, std::move(*data)});
      } else {
        j.type = ContentType::kAck;
        j.content = encodeAck(AckContent{a.sequence, h,
                                         static_cast<std::uint8_t>(data ? AckStatus::kProcessingError : AckStatus::kNotFound)});
      }
      addJob(std::move(j));
      break;
    }
    case ContentType::kRetirementNotice:
      if (a.retirement) onRetirement(*a.retirement);
      break;
    case ContentType::kRelayList: {
      // Recorded by the node in step 12 if it is the most recent; never
      // acknowledged.
      auto pr = node_->peerRelays(a.suite, a.sender);
      if (pr && pr->sequence == a.sequence)
        event(AgentEvent::kInfo, "relay list of " + hex(a.sender) + ": " + listText(pr->relays));
      else
        event(AgentEvent::kInfo, "Relay List of " + hex(a.sender) + " older than the recorded one: ignored");
      break;
    }
  }
  runJobs();
}

void Agent::onRetirement(const RetirementAccepted& r) {
  const NodeId& n = r.node_id;
  if (r.own_key_exposed) {
    event(AgentEvent::kWarn, "a Retirement message for own key " + hex(n) +
                                 " that this node did not send was accepted: the key is treated as exposed");
    purgePublishes(n);
    std::optional<Bytes> resp;
    try {
      resp = node_->exposureResponse(n);
    } catch (const std::exception& e) {
      event(AgentEvent::kError, std::string("exposure response failed: ") + e.what());
    }
    if (resp) {
      const bool revocation = (*resp)[1] == static_cast<std::uint8_t>(MsgType::kRevocation);
      event(AgentEvent::kWarn, std::string("exposure response: sending ") +
                                   (revocation ? "a Revocation" : "the copy of the node's own first Rotation") +
                                   " of " + hex(n) + " to its relays and peers");
      distribute(*resp, n, true);
    } else if (node_->ownRetirement(n).revoked) {
      event(AgentEvent::kWarn, "own key " + hex(n) + " is revoked; nothing more to send");
    } else {
      event(AgentEvent::kError, "no means to cancel the succession of " + hex(n) +
                                    " (no private key, no pre-signed Revocation, no own Rotation)");
    }
    if (node_->ownRetirement(n).revoked) node_->deletePrekeyPrivateKeys(n);
    replaceIfNeeded(r.suite, n);
  } else if (r.status.state == RetirementState::kRotated) {
    successors_[{r.suite, n}] = Successor{r.status.new_suite, r.status.new_node_id, r.successor_verified};
    event(AgentEvent::kInfo, "peer " + hex(n) + " rotated to " + hex(r.status.new_node_id) + " (suite 0x0" +
                                 std::to_string(r.status.new_suite) + ", successor " +
                                 (r.successor_verified ? "verified" : "NOT verified") + ")");
  } else {
    event(AgentEvent::kWarn, "peer " + hex(n) + " is revoked");
  }
  for (auto& [id, j] : jobs_) {
    if (j.recipient != n || (j.suite_known && j.suite != r.suite)) continue;
    if (j.state == JobState::kDone || j.state == JobState::kFailed) continue;
    if (j.state == JobState::kFetching) j.state = JobState::kNeedBundle;
    if (j.state == JobState::kAwaitAck) j.state = JobState::kNeedBundle;  // resend to the successor
    j.next_at = now();
    followOrFail(j);
  }
  dirty_ = true;
  runJobs();
}

void Agent::onBundle(const LinkId& link, const ValidBundle& b) {
  Job* best = nullptr;
  for (auto& [id, j] : jobs_) {
    if (j.state != JobState::kFetching || j.recipient != b.node_id) continue;
    if (j.suite_known && j.suite != b.suite) continue;
    if (!best || (j.fetch_relay == link.addr && best->fetch_relay != link.addr)) best = &j;
  }
  if (!best) {
    node_->releaseBundle(b);  // a self-check, or a late answer
    if (node_->isOwnNodeId(b.suite, b.node_id) && self_checks_.erase({b.node_id, link.addr}) &&
        node_->keyUsable(b.node_id) && b.signed_prekey.prekey_id != node_->currentSignedPrekeyId(b.node_id))
      republish(b.node_id, link.addr, "serves an old signed prekey");
    return;
  }
  best->suite = b.suite;
  best->suite_known = true;
  sendJob(*best, b, link.addr);
}

// ------------------------------------------------------------------ jobs

std::optional<NodeId> Agent::usableKey(Suite s) const {
  if (!node_->supports(s)) return std::nullopt;
  for (const NodeId& k : node_->ownNodeIds(s))
    if (node_->keyUsable(k)) return k;
  return std::nullopt;
}

std::uint64_t Agent::addJob(Job j) {
  j.id = newId();
  j.created_at = j.next_at = now();
  const std::uint64_t id = j.id;
  jobs_.emplace(id, std::move(j));
  dirty_ = true;
  return id;
}

namespace {
const char* jobKindText(int k) {
  switch (k) {
    case 1: return "data";
    case 2: return "request";
    case 3: return "answer";
    case 4: return "notice";
    default: return "relay-list";
  }
}
const char* jobStateText(int s) {
  switch (s) {
    case 1: return "waiting";
    case 2: return "fetching";
    case 3: return "awaiting-ack";
    case 4: return "done";
    default: return "failed";
  }
}
}  // namespace

void Agent::finish(Job& j, JobState st, std::string result) {
  j.state = st;
  j.result = std::move(result);
  dirty_ = true;
  event(st == JobState::kDone ? AgentEvent::kInfo : AgentEvent::kWarn,
        "job " + std::to_string(j.id) + " (" + jobKindText(static_cast<int>(j.kind)) + " to " + hex(j.original) + ") " +
            (st == JobState::kDone ? "done: " : "failed: ") + j.result);
}

bool Agent::followOrFail(Job& j) {
  if (!j.suite_known) return true;
  if ((j.kind == JobKind::kAnswer || j.kind == JobKind::kRelayList) && !node_->keyUsable(j.key)) {
    finish(j, JobState::kFailed, "a retired identity sends no answer and no Relay List");
    return false;
  }
  if (j.kind == JobKind::kNotice && !node_->canSign(j.key)) {
    if (auto k = usableKey(j.suite)) {
      j.key = *k;
    } else {
      finish(j, JobState::kFailed, "no key of the suite can sign the Retirement Notice");
      return false;
    }
  }
  const RetirementStatus st = node_->retirementStatus(j.suite, j.recipient);
  if (!st.retired()) return true;
  if (j.kind == JobKind::kAnswer || j.kind == JobKind::kRelayList) {
    finish(j, JobState::kFailed, "the recipient is retired");
    return false;
  }
  if (st.state == RetirementState::kRevoked) {
    finish(j, JobState::kFailed, "the recipient " + hex(j.recipient) + " is revoked");
    return false;
  }
  auto sc = successorOf(j.suite, j.recipient);
  if (!opts_.follow_successors) {
    finish(j, JobState::kFailed, "the recipient is rotated (following successors is disabled)");
    return false;
  }
  // Only a verified successor is treated as the successor.
  if (!sc || !sc->verified) {
    finish(j, JobState::kFailed, "the recipient is rotated to a successor that is not verified");
    return false;
  }
  if (j.followed >= opts_.max_rotations_followed) {
    finish(j, JobState::kFailed, "more than " + std::to_string(opts_.max_rotations_followed) + " Rotations followed");
    return false;
  }
  if (!suiteParams(sc->new_suite) || !usableKey(static_cast<Suite>(sc->new_suite))) {
    finish(j, JobState::kFailed, "the successor uses a suite in which this node has no usable key");
    return false;
  }
  event(AgentEvent::kInfo, "job " + std::to_string(j.id) + ": following the verified successor " + hex(sc->new_node_id) +
                               " of " + hex(j.recipient));
  j.recipient = sc->new_node_id;
  j.suite = static_cast<Suite>(sc->new_suite);
  j.followed++;
  j.fetch_tries = 0;
  j.state = JobState::kNeedBundle;
  j.next_at = now();
  dirty_ = true;
  // The successor's own status is learned by the Fetch made before sending
  // (a relay answers it with a Retirement message if it holds one); its
  // relay list is the one inherited from the rotated identity, unless the
  // node knows another one.
  return followOrFail(j);
}

void Agent::runJobs() {
  const std::uint64_t t = now();
  for (auto& [id, j] : jobs_) {
    if (j.state == JobState::kAwaitAck && t >= j.next_at) {
      if (j.attempts >= opts_.max_send_attempts) {
        finish(j, JobState::kFailed, "not acknowledged after " + std::to_string(j.attempts) + " attempts");
        continue;
      }
      event(AgentEvent::kInfo, "job " + std::to_string(j.id) + ": no Acknowledgment, resending in a new message");
      j.state = JobState::kNeedBundle;
      j.fetch_tries = 0;
      j.next_at = t;
      dirty_ = true;
    }
    if (j.state == JobState::kFetching && t >= j.next_at) {
      // The relay did not answer the Fetch: another relay of the list next.
      node_->dropFetch(j.suite, j.recipient);
      j.fetch_tries++;
      j.state = JobState::kNeedBundle;
      if (j.fetch_relay) switchRelay(j.suite, j.recipient, *j.fetch_relay);
      std::size_t nrel = 1;
      if (auto pr = node_->peerRelays(j.suite, j.recipient)) nrel = std::max<std::size_t>(1, tcpOf(pr->relays).size());
      j.next_at = j.fetch_tries % (2 * nrel) == 0 ? addSat(t, opts_.resend_interval) : t;
      dirty_ = true;
    }
    if (j.state != JobState::kNeedBundle) continue;
    if (j.attempts == 0 && t >= addSat(j.created_at, opts_.resend_interval * opts_.max_send_attempts)) {
      finish(j, JobState::kFailed, "no Bundle of the recipient could be obtained");
      continue;
    }
    if (t < j.next_at) continue;
    if (!followOrFail(j)) continue;
    if (!j.suite_known) {
      finish(j, JobState::kFailed, "no relay list for the recipient in any suite");
      continue;
    }
    if (j.kind == JobKind::kNotice || j.kind == JobKind::kRelayList || j.kind == JobKind::kAnswer) {
      if (!node_->canSign(j.key)) {
        finish(j, JobState::kFailed, "the sending key can no longer sign");
        continue;
      }
    } else if (!usableKey(j.suite)) {
      finish(j, JobState::kFailed, "no usable identity key of suite " + suiteText(j.suite));
      continue;
    }
    // "To send to N, a node sends its Fetch for N to a relay of the relay
    // list of N"; without a relay list it cannot send to N.
    const std::optional<RelayAddress> relay = relayFor(j.suite, j.recipient);
    if (!relay) {
      finish(j, JobState::kFailed, node_->peerRelays(j.suite, j.recipient)
                                       ? "the relay list of " + hex(j.recipient) + " has no tcp address for the Fetch"
                                       : "no relay list for " + hex(j.recipient) + " (a Contact or a Relay List is needed)");
      continue;
    }
    if (relay_of_[{j.suite, j.recipient}] != *relay) {
      relay_of_[{j.suite, j.recipient}] = *relay;
      dirty_ = true;
    }
    if (!linkConnected(general(*relay))) continue;  // wantedLinks() asks for the connection
    try {
      enqueue(general(*relay), false, node_->makeFetch(j.suite, j.recipient), false, "Fetch for " + shortHex(j.recipient));
    } catch (const std::logic_error& e) {
      finish(j, JobState::kFailed, e.what());
      continue;
    }
    j.state = JobState::kFetching;
    j.fetch_relay = *relay;
    j.next_at = addSat(t, opts_.fetch_timeout);
    dirty_ = true;
  }
  // Keep a bounded history of finished jobs.
  std::size_t finished = 0;
  for (const auto& [id, j] : jobs_) finished += (j.state == JobState::kDone || j.state == JobState::kFailed) ? 1 : 0;
  for (auto it = jobs_.begin(); it != jobs_.end() && finished > kKeptFinishedJobs;) {
    if (it->second.state == JobState::kDone || it->second.state == JobState::kFailed) {
      it = jobs_.erase(it);
      --finished;
      dirty_ = true;
    } else {
      ++it;
    }
  }
}

void Agent::sendJob(Job& j, const ValidBundle& b, const RelayAddress& relay) {
  const bool fixed = j.key_fixed || j.kind == JobKind::kNotice || j.kind == JobKind::kRelayList;
  std::optional<NodeId> key = fixed ? std::optional<NodeId>(j.key) : usableKey(j.suite);
  if (!key) {
    node_->releaseBundle(b);
    finish(j, JobState::kFailed, "no usable identity key of suite " + suiteText(j.suite));
    return;
  }
  Bytes content = j.content;
  if (j.kind == JobKind::kRelayList) {
    // The list in effect when the message is sent.
    if (!node_->keyUsable(*key) || node_->relayList(*key).empty()) {
      node_->releaseBundle(b);
      finish(j, JobState::kFailed, "no relay list to send");
      return;
    }
    content = encodeRelayList(node_->relayList(*key));
  }
  if (sealedSize(j.suite, content.size()) > opts_.max_message_size) {
    node_->releaseBundle(b);
    finish(j, JobState::kFailed, "message larger than max_message_size");
    return;
  }
  std::vector<std::pair<Bytes, std::string>> msgs;
  try {
    // The node's Relay List goes in or before its first message to a peer,
    // so that the peer can answer; through the same relay and transport.
    if (j.kind != JobKind::kRelayList && node_->keyUsable(*key) && !node_->relayList(*key).empty() &&
        !list_sent_.count({*key, j.recipient})) {
      msgs.emplace_back(node_->send(*key, ContentType::kRelayList, encodeRelayList(node_->relayList(*key)), b),
                        "Relay List to " + shortHex(j.recipient));
      list_sent_.insert({*key, j.recipient});
    }
    msgs.emplace_back(node_->send(*key, j.type, content, b), std::string(typeText(j.type)) + " to " + shortHex(j.recipient));
  } catch (const std::exception& e) {
    node_->releaseBundle(b);
    if (msgs.empty()) {
      finish(j, JobState::kFailed, e.what());
      return;
    }
    // The Relay List was built: send it; the content follows with a new Bundle.
    for (auto& [m, what] : msgs) enqueue(general(relay), false, std::move(m), true, what);
    j.next_at = now();
    j.state = JobState::kNeedBundle;
    event(AgentEvent::kWarn, std::string("job ") + std::to_string(j.id) + ": " + e.what());
    return;
  }
  // One message per Bundle: the next one gets a fresh one-time prekey.
  node_->releaseBundle(b);
  const Bytes& last = msgs.back().first;
  // One transport per recipient: datagrams (to the udp address of the same
  // relay host) only while every message to it fits; a stream from the
  // first one that does not.
  std::optional<RelayAddress> udp;
  if (opts_.use_datagrams)
    if (auto pr = node_->peerRelays(j.suite, j.recipient))
      for (const RelayAddress& a : pr->relays)
        if (a.transport == kRelayTransportUdp && a.host == relay.host) udp = a;
  bool datagram = false;
  if (udp) {
    std::size_t biggest = 0;
    for (const auto& m : msgs) biggest = std::max(biggest, m.first.size());
    const bool fits = biggest <= opts_.max_datagram;
    auto t = datagram_to_.find(j.recipient);
    if (t == datagram_to_.end()) {
      datagram = fits;
      datagram_to_[j.recipient] = fits;
    } else if (t->second) {
      if (fits) {
        datagram = true;
      } else {
        t->second = false;
        event(AgentEvent::kInfo, "recipient " + hex(j.recipient) + ": a message does not fit in a datagram; "
                                     "using the stream transport for it from now on");
      }
    }
  }
  const std::uint64_t seq = node_->sequence(*key);
  j.key = *key;
  j.sent.push_back(SentAttempt{j.recipient, seq, hashOf(last)});
  j.attempts++;
  event(AgentEvent::kInfo, std::string("sending ") + typeText(j.type) + " to " + hex(j.recipient) + " via relay " +
                               relayAddressText(relay) + (datagram ? " (datagram)" : " (stream)") + ", attempt " +
                               std::to_string(j.attempts));
  const LinkId to = datagram ? LinkId{*udp, std::nullopt} : general(relay);
  for (auto& [m, what] : msgs) enqueue(to, datagram, std::move(m), true, what);
  if (j.kind == JobKind::kRelayList) list_sent_.insert({*key, j.recipient});
  const bool await = (j.kind == JobKind::kData && opts_.reliable_delivery) || j.kind == JobKind::kRequest;
  if (await) {
    j.state = JobState::kAwaitAck;
    j.next_at = addSat(now(), opts_.resend_interval);
    dirty_ = true;
  } else {
    finish(j, JobState::kDone, "sent");
  }
}

namespace {
// The suite in which the relay table has `to`, if `suite` is not given.
}  // namespace

std::uint64_t Agent::sendData(const NodeId& to, ByteView payload, std::optional<NodeId> data_id,
                              std::optional<Suite> suite) {
  if (to == kZeroId) throw std::invalid_argument("ZERO_ID is not a Node Identifier");
  for (Suite s : opts_.suites)
    if (node_->isOwnNodeId(s, to)) throw std::invalid_argument("the recipient is one of this node's own identity keys");
  if (suite && !node_->supports(*suite)) throw std::invalid_argument("suite not supported");
  if (!suite)
    for (Suite s : opts_.suites)
      if (!suite && node_->peerRelays(s, to)) suite = s;
  if (!suite || !node_->peerRelays(*suite, to))
    throw std::invalid_argument("no relay list for " + hex(to) + ": add its Contact (pqsm1:...) first");
  Job j;
  j.kind = JobKind::kData;
  j.recipient = j.original = to;
  NodeId id{};
  if (data_id) id = *data_id;
  else randomBytes(id.data(), id.size());
  j.type = ContentType::kData;
  j.content = encodeData(DataContent{id, Bytes(payload.begin(), payload.end())});
  if (sealedSize(*suite, j.content.size()) > opts_.max_message_size)
    throw std::invalid_argument("payload too large for max_message_size");
  j.suite = *suite;
  j.suite_known = true;
  const std::uint64_t jid = addJob(std::move(j));
  runJobs();
  return jid;
}

std::uint64_t Agent::requestData(const NodeId& from, const NodeId& data_id, std::optional<Suite> suite) {
  if (from == kZeroId) throw std::invalid_argument("ZERO_ID is not a Node Identifier");
  for (Suite s : opts_.suites)
    if (node_->isOwnNodeId(s, from)) throw std::invalid_argument("the recipient is one of this node's own identity keys");
  if (suite && !node_->supports(*suite)) throw std::invalid_argument("suite not supported");
  if (!suite)
    for (Suite s : opts_.suites)
      if (!suite && node_->peerRelays(s, from)) suite = s;
  if (!suite || !node_->peerRelays(*suite, from))
    throw std::invalid_argument("no relay list for " + hex(from) + ": add its Contact (pqsm1:...) first");
  Job j;
  j.kind = JobKind::kRequest;
  j.recipient = j.original = from;
  j.type = ContentType::kRequest;
  j.content = encodeRequest(RequestContent{data_id});
  j.suite = *suite;
  j.suite_known = true;
  const std::uint64_t jid = addJob(std::move(j));
  runJobs();
  return jid;
}

// ------------------------------------------------ retiring one's own keys

void Agent::presign(const NodeId& key) {
  if (!opts_.presign_revocation || node_->presignedRevocation(key) || !node_->canSign(key)) return;
  node_->presignRevocation(key);
  presigned_dirty_ = dirty_ = true;
}

void Agent::distribute(ByteView msg, const NodeId& key, bool to_relays) {
  const Suite s = node_->suiteOf(key);
  std::size_t relays = 0;
  if (to_relays) {
    // The relays to which the node published prekeys of that identity.
    std::vector<RelayAddress> targets = tcpOf(node_->relayList(key));
    for (const auto& [a, t] : node_->publishedRelays(key))
      if (std::find(targets.begin(), targets.end(), a) == targets.end()) targets.push_back(a);
    for (const RelayAddress& a : targets)
      enqueue(general(a), false, Bytes(msg.begin(), msg.end()), true,
              std::string(msg[1] == 0x05 ? "Revocation" : "Rotation") + " of " + shortHex(key));
    relays = targets.size();
  }
  std::optional<NodeId> signer;
  if (node_->canSign(key)) signer = key;
  else signer = usableKey(s);
  std::size_t notices = 0;
  if (signer) {
    for (const Node::PeerInfo& p : node_->keyForgotten(key) ? std::vector<Node::PeerInfo>{} : node_->peers(key)) {
      if (node_->retirementStatus(s, p.node_id).retired()) continue;
      Job j;
      j.kind = JobKind::kNotice;
      j.suite_known = true;
      j.suite = s;
      j.key = *signer;
      j.key_fixed = true;
      j.recipient = j.original = p.node_id;
      j.about = key;
      j.type = ContentType::kRetirementNotice;
      j.content.assign(msg.begin(), msg.end());
      addJob(std::move(j));
      ++notices;
    }
  } else {
    event(AgentEvent::kWarn, "no identity key of suite " + suiteText(s) + " can sign Retirement Notices");
  }
  event(AgentEvent::kInfo, std::string(msg[1] == 0x05 ? "Revocation" : "Rotation") + " of " + hex(key) + " goes to " +
                               std::to_string(relays) + " relay(s) and " + std::to_string(notices) + " peer(s)");
  dirty_ = true;
  runJobs();
}

void Agent::replaceIfNeeded(Suite s, const NodeId& retired) {
  if (!opts_.replace_retired_keys || !node_->supports(s) || usableKey(s)) return;
  const NodeId k = node_->addIdentityKey(s);
  presign(k);
  dirty_ = true;
  const bool follows = default_list_keys_.count(retired) != 0;
  if (follows) default_list_keys_.insert(k);
  RelayList list = node_->relayList(retired);
  if (list.empty() && follows) list = opts_.default_relays;
  if (!list.empty()) stageRelayList(k, list, "of the retired key");
  event(AgentEvent::kWarn, "new identity key " + hex(k) + " (suite " + suiteText(s) +
                               "): give its Contact to peers through an authenticated channel");
}

NodeId Agent::rotate(const NodeId& key) {
  if (!node_->keyUsable(key)) throw std::logic_error("the key is retired or its private key is deleted: no Rotation");
  const Suite s = node_->suiteOf(key);
  // The successor and its prekeys come first: it gets the relay list of
  // the retired key and publishes there (where peers find the retired
  // key) before the Rotation is sent.
  const NodeId succ = node_->addIdentityKey(s);
  presign(succ);
  if (default_list_keys_.count(key)) default_list_keys_.insert(succ);
  RelayList list = node_->relayList(key);
  if (auto p = staged_lists_.find(key); p != staged_lists_.end()) list = p->second.relays;
  if (!list.empty()) stageRelayList(succ, list, "of the rotated key");
  const Bytes consent = node_->signSuccessorConsent(succ, s, key);
  const Bytes rot = node_->makeRotation(key, s, node_->identityKey(succ), consent);
  node_->retire(rot);
  purgePublishes(key);
  event(AgentEvent::kInfo, "identity key " + hex(key) + " rotated to " + hex(succ));
  distribute(rot, key, opts_.rotation_to_relays);
  dirty_ = true;
  return succ;
}

void Agent::revoke(const NodeId& key) {
  bool own = false;
  for (Suite s : opts_.suites) own = own || node_->isOwnNodeId(s, key);
  if (!own) throw std::invalid_argument("not an identity key of this node");
  if (node_->ownRetirement(key).revoked) throw std::logic_error("the key is already revoked");
  Bytes rev;
  if (node_->canSign(key)) {
    rev = node_->signRevocation(key);
  } else if (auto p = node_->presignedRevocation(key)) {
    rev = *p;
    event(AgentEvent::kInfo, "using the Revocation of " + hex(key) + " signed in advance");
  } else {
    throw std::logic_error("no private key and no pre-signed Revocation: the key cannot be revoked");
  }
  node_->retire(rev);
  purgePublishes(key);
  event(AgentEvent::kWarn, "identity key " + hex(key) + " revoked");
  distribute(rev, key, true);
  // Every prekey private key at once; the identity private key once the
  // Retirement Notices that it signs are sent.
  node_->deletePrekeyPrivateKeys(key);
  replaceIfNeeded(node_->suiteOf(key), key);
  dirty_ = true;
}

bool Agent::noticesUnsent(const NodeId& key) const {
  return std::any_of(jobs_.begin(), jobs_.end(), [&](const auto& kv) {
    const Job& j = kv.second;
    return j.kind == JobKind::kNotice && j.key == key && j.state != JobState::kDone && j.state != JobState::kFailed;
  });
}

void Agent::retiredKeyHousekeeping() {
  const std::uint64_t t = now();
  for (Suite s : opts_.suites) {
    for (const NodeId& k : node_->ownNodeIds(s)) {
      const OwnRetirement& own = node_->ownRetirement(k);
      if (!own.retired || node_->keyForgotten(k)) continue;
      if (node_->holdsIdentityPrivateKey(k)) {
        const std::uint64_t grace = addSat(*own.since, opts_.retired_key_grace);
        const bool late = t >= addSat(*own.since, kThirtyDays - kDay);
        bool del;
        if (own.revoked || own.exposed) {
          // Nothing more to retrieve: deleted once the Notices are sent.
          del = !noticesUnsent(k) || t >= grace;
        } else {
          // Rotated: kept for its grace period and a last retrieval at each
          // of its relays, so that messages in transit are received.
          bool retrieved = true;
          for (const RelayAddress& a : node_->retrievalRelays(k)) {
            auto lr = last_retrieved_.find({k, a});
            if (lr == last_retrieved_.end() || lr->second < grace) retrieved = false;
          }
          del = late || (t >= grace && retrieved && !noticesUnsent(k));
        }
        if (del) {
          node_->deletePrivateKeys(k);
          dirty_ = true;
          event(AgentEvent::kInfo, "identity private key of retired key " + hex(k) + " deleted");
        }
      }
      if (own.revoked && (node_->oneTimePrekeyCount(k) || node_->signedPrekeyCount(k))) {
        node_->deletePrekeyPrivateKeys(k);
        dirty_ = true;
      }
      if (!node_->holdsIdentityPrivateKey(k) && !node_->oneTimePrekeyCount(k) && !node_->signedPrekeyCount(k)) {
        node_->forgetKey(k);
        std::erase_if(otp_at_, [&](const auto& kv) { return kv.first.first == k; });
        dirty_ = true;
        event(AgentEvent::kDebug, "state of retired key " + hex(k) + " deleted (its Node Identifier is kept)");
      }
    }
  }
}

void Agent::checkSelf() {
  last_self_check_ = now();
  dirty_ = true;
  for (Suite s : opts_.suites)
    for (const NodeId& k : node_->ownNodeIds(s)) {
      // Never a Fetch for a revoked Node Identifier.
      if (node_->ownRetirement(k).revoked || node_->retirementStatus(s, k).state == RetirementState::kRevoked) continue;
      std::vector<RelayAddress> relays = ownPublishRelays(k);
      for (const RelayAddress& a : node_->retrievalRelays(k))
        if (std::find(relays.begin(), relays.end(), a) == relays.end()) relays.push_back(a);
      const std::vector<RelayAddress> publish_at = ownPublishRelays(k);
      for (const RelayAddress& a : relays) {
        enqueue(general(a), false, node_->makeFetch(s, k), false, "self-check Fetch for " + shortHex(k));
        if (node_->keyUsable(k) && std::find(publish_at.begin(), publish_at.end(), a) != publish_at.end())
          self_checks_.emplace(std::make_pair(k, a), now());
      }
    }
}

// ----------------------------------------------------------------- timers

std::optional<std::uint64_t> Agent::nextDeadline() const {
  std::optional<std::uint64_t> d = node_->nextDeadline();
  auto at = [&](std::uint64_t t) {
    if (!d || t < *d) d = t;
  };
  // Conditions that a tick cannot end at once (waiting for a connection or
  // a retrieval) count only while they are in the future.
  const std::uint64_t t_now = now();
  auto atFuture = [&](std::uint64_t t) {
    if (t > t_now) at(t);
  };
  for (const auto& [link, l] : links_) {
    if (!l.connected || !link.retrieval_key) continue;
    if (l.completed_at) at(renewAt(link, l));
    else at(addSat(l.connected_at, 2 * opts_.fetch_timeout));
  }
  for (const auto& [k, r] : retry_) atFuture(r.retry_at);
  for (const auto& [kr, t] : self_checks_)
    if (auto l = links_.find(LinkId{kr.second, std::nullopt}); l != links_.end() && l->second.connected)
      atFuture(addSat(std::max(t, l->second.connected_at), opts_.fetch_timeout));
  bool any_relays = false;
  for (Suite s : opts_.suites) {
    for (const NodeId& k : node_->ownNodeIds(s)) {
      if (node_->keyUsable(k)) {
        if (opts_.rotation_interval) at(addSat(node_->keyCreatedAt(k), opts_.rotation_interval));
        at(addSat(node_->signedPrekeyCreatedAt(k), opts_.signed_prekey_interval));
        any_relays = any_relays || !ownPublishRelays(k).empty();
      }
      const OwnRetirement& own = node_->ownRetirement(k);
      if (own.retired && own.since && node_->holdsIdentityPrivateKey(k)) {
        atFuture(addSat(*own.since, opts_.retired_key_grace));
        at(addSat(*own.since, kThirtyDays - kDay));
      }
    }
  }
  if (any_relays && opts_.self_check_interval) at(addSat(last_self_check_, opts_.self_check_interval));
  for (const auto& [id, t] : seen_data_) at(addSat(t, opts_.dedup_window));
  for (const auto& [id, j] : jobs_) {
    if (j.state == JobState::kFetching || j.state == JobState::kAwaitAck) at(j.next_at);
    if (j.state == JobState::kNeedBundle) atFuture(j.next_at);
    if (j.state == JobState::kNeedBundle && j.attempts == 0)
      at(addSat(j.created_at, opts_.resend_interval * opts_.max_send_attempts));
  }
  return d;
}

void Agent::tick() {
  const std::uint64_t t = now();
  if (node_->tick()) dirty_ = true;
  commitStagedLists();
  retiredKeyHousekeeping();
  for (Suite s : opts_.suites) {
    const std::vector<NodeId> keys = node_->ownNodeIds(s);
    for (const NodeId& k : keys) {
      if (!node_->keyUsable(k)) continue;
      if (opts_.rotation_interval && t >= addSat(node_->keyCreatedAt(k), opts_.rotation_interval)) {
        try {
          rotate(k);
          event(AgentEvent::kInfo, "scheduled Rotation (rotation_interval reached)");
        } catch (const std::exception& e) {
          event(AgentEvent::kError, std::string("scheduled Rotation failed: ") + e.what());
        }
        continue;
      }
      const PrekeyRecord* cur = nullptr;
      try {
        cur = &node_->prekeyRecord(k, PrekeyKind::kSigned, node_->currentSignedPrekeyId(k));
      } catch (const std::out_of_range&) {
      }
      if (!cur || cur->not_after <= t || t >= addSat(node_->signedPrekeyCreatedAt(k), opts_.signed_prekey_interval)) {
        node_->rotateSignedPrekey(k);
        dirty_ = true;
        event(AgentEvent::kInfo, "signed prekey of " + hex(k) + " replaced");
        for (const RelayAddress& a : ownPublishRelays(k)) restock(k, a, true);
      }
    }
  }
  // Retrieval connections: a new retrieval at least every
  // retrieval_interval, and one that does not complete is given up.
  for (auto& [link, l] : links_) {
    if (!l.connected || !link.retrieval_key) continue;
    const bool due = l.completed_at ? t >= renewAt(link, l) : t >= addSat(l.connected_at, 2 * opts_.fetch_timeout);
    if (!due) continue;
    if (std::find(close_requests_.begin(), close_requests_.end(), link) == close_requests_.end())
      close_requests_.push_back(link);
  }
  // Self-check Fetches without an answer: the relay has no prekeys of the key.
  for (auto it = self_checks_.begin(); it != self_checks_.end();) {
    const auto [key, relay] = it->first;
    auto l = links_.find(LinkId{relay, std::nullopt});
    if (l == links_.end() || !l->second.connected ||
        t < addSat(std::max(it->second, l->second.connected_at), opts_.fetch_timeout)) {
      ++it;
      continue;
    }
    it = self_checks_.erase(it);
    republish(key, relay, "does not answer a Fetch with a Bundle");
  }
  bool any_relays = false;
  for (Suite s : opts_.suites)
    for (const NodeId& k : node_->ownNodeIds(s))
      if (node_->keyUsable(k)) any_relays = any_relays || !ownPublishRelays(k).empty();
  if (any_relays && opts_.self_check_interval && t >= addSat(last_self_check_, opts_.self_check_interval)) checkSelf();
  if (std::erase_if(seen_data_, [&](const auto& kv) { return t >= addSat(kv.second, opts_.dedup_window); })) dirty_ = true;
  runJobs();
}

// ------------------------------------------------------------ inspection

std::optional<Agent::Successor> Agent::successorOf(Suite s, const NodeId& n) const {
  auto it = successors_.find({s, n});
  if (it == successors_.end()) return std::nullopt;
  return it->second;
}

std::optional<JobInfo> Agent::job(std::uint64_t id) const {
  auto it = jobs_.find(id);
  if (it == jobs_.end()) return std::nullopt;
  const Job& j = it->second;
  JobInfo ji;
  ji.id = j.id;
  ji.kind = jobKindText(static_cast<int>(j.kind));
  ji.state = jobStateText(static_cast<int>(j.state));
  ji.result = j.result;
  ji.original = j.original;
  ji.recipient = j.recipient;
  ji.attempts = j.attempts;
  ji.followed = j.followed;
  if ((j.type == ContentType::kData || j.type == ContentType::kRequest) && j.content.size() >= 32)
    std::copy_n(j.content.begin(), 32, ji.data_id.begin());
  if (j.suite_known) ji.relay = relayFor(j.suite, j.recipient);
  return ji;
}

std::vector<JobInfo> Agent::jobs() const {
  std::vector<JobInfo> out;
  for (const auto& [id, j] : jobs_) out.push_back(*job(id));
  return out;
}

std::string Agent::describeIds() const {
  std::ostringstream o;
  for (Suite s : opts_.suites) {
    for (const NodeId& k : node_->ownNodeIds(s)) {
      const OwnRetirement& own = node_->ownRetirement(k);
      std::string state = !own.retired ? "active" : own.revoked ? "revoked" : "rotated";
      if (own.exposed) state += ",exposed";
      if (node_->keyForgotten(k)) state += ",deleted";
      o << "suite " << suiteText(s) << " " << hex(k) << " " << state;
      if (!node_->keyForgotten(k)) o << " created " << timeText(node_->keyCreatedAt(k));
      o << "\n";
    }
  }
  return o.str();
}

std::string Agent::describePeers() const {
  std::ostringstream o;
  auto statusText = [&](Suite s, const NodeId& p) {
    const RetirementStatus st = node_->retirementStatus(s, p);
    if (st.state == RetirementState::kActive) return std::string("active");
    if (st.state == RetirementState::kRevoked) return std::string("revoked");
    std::string t = "rotated -> " + hex(st.new_node_id);
    if (auto sc = successorOf(s, p)) t += sc->verified ? " (verified)" : " (not verified)";
    return t;
  };
  for (Suite s : opts_.suites) {
    std::set<NodeId> listed;
    for (const NodeId& k : node_->ownNodeIds(s)) {
      if (node_->keyForgotten(k)) continue;
      for (const Node::PeerInfo& p : node_->peers(k)) {
        listed.insert(p.node_id);
        o << "suite " << suiteText(s) << " peer " << hex(p.node_id) << " of " << hex(k) << " last_sequence "
          << p.last_sequence << " status " << statusText(s, p.node_id) << "\n";
      }
    }
    for (const auto& [n, st] : node_->retirementTable(s)) {
      if (listed.count(n) || node_->isOwnNodeId(s, n)) continue;
      o << "suite " << suiteText(s) << " node " << hex(n) << " status " << statusText(s, n) << "\n";
    }
  }
  return o.str();
}

std::string Agent::describeRelays() const {
  std::ostringstream o;
  for (Suite s : opts_.suites) {
    for (const NodeId& k : node_->ownNodeIds(s)) {
      if (node_->keyForgotten(k)) continue;
      o << "key " << hex(k) << " suite " << suiteText(s) << (default_list_keys_.count(k) ? " (configured list)" : "") << "\n";
      o << "  relays " << listText(node_->relayList(k)) << "\n";
      if (auto p = staged_lists_.find(k); p != staged_lists_.end())
        o << "  staged " << listText(p->second.relays) << " (waiting for its Publish messages)\n";
      for (const auto& [a, t] : node_->publishedRelays(k)) o << "  published " << relayAddressText(a) << " " << timeText(t) << "\n";
      if (retrieves(k))
        for (const RelayAddress& a : node_->retrievalRelays(k)) {
          o << "  retrieves " << relayAddressText(a) << (linkConnected(LinkId{a, k}) ? " connected" : " not connected");
          if (auto lr = lastRetrieval(k, a)) o << " last " << timeText(*lr);
          o << "\n";
        }
    }
  }
  for (Suite s : opts_.suites)
    for (const auto& [n, pr] : node_->relayTable(s)) {
      o << "peer " << hex(n) << " suite " << suiteText(s) << " relays " << listText(pr.relays);
      if (pr.sequence) o << " (Relay List sequence " << *pr.sequence << ")";
      else o << " (Contact)";
      if (auto r = relayFor(s, n)) o << " using " << relayAddressText(*r);
      o << "\n";
    }
  return o.str();
}

std::string Agent::describeStatus() const {
  std::ostringstream o;
  o << "time " << timeText(now()) << "\n";
  for (Suite s : opts_.suites)
    for (const NodeId& k : node_->ownNodeIds(s)) {
      if (node_->keyForgotten(k)) continue;
      o << "key " << hex(k) << " suite " << suiteText(s) << (node_->keyUsable(k) ? " usable" : " retired")
        << " sequence " << node_->sequence(k) << " one-time-prekeys " << node_->oneTimePrekeyCount(k)
        << " signed-prekeys " << node_->signedPrekeyCount(k) << " peers " << node_->peerCount(k) << " relays "
        << listText(node_->relayList(k)) << (staged_lists_.count(k) ? " (new list staged)" : "") << "\n";
    }
  std::size_t up = 0;
  for (const auto& [link, l] : links_) up += l.connected ? 1 : 0;
  o << "connections " << up << "\n";
  std::size_t active = 0;
  for (const auto& [id, j] : jobs_) active += (j.state != JobState::kDone && j.state != JobState::kFailed) ? 1 : 0;
  o << "jobs-active " << active << " outgoing " << queue_.size() << " inbox " << inbox_.size() << "\n";
  if (auto d = nextDeadline()) o << "next-deadline " << timeText(*d) << "\n";
  return o.str();
}

}  // namespace pqsm
