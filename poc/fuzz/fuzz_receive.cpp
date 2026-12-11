// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// libFuzzer target: every decoder, Node::receive (the 12 steps),
// Node::processBundle, Node::processRetirement, Relay::handle over both
// kinds of transport, and the stream framing, on arbitrary input. Also
// every parser of the implementation: node and agent state, pre-signed
// Revocations, sealed container headers, relay records, configuration
// files; relay addresses, relay lists, Contacts and their text form; the
// retrieval messages (0x07 to 0x0B) and the relay's retrieval state
// machine driven by the input as a sequence of operations.
// Run with the seed corpus from `pqsm_gen_vectors --corpus <dir>`: its Sealed
// Messages are addressed to the deterministic "bob" built here, and its
// Retirement messages retire the deterministic "alice" and "trent", so
// mutations reach the decryption and post-decryption steps and the
// retirement rules.
#include <cstddef>
#include <cstdint>
#include <map>
#include <set>

#include "pqsm/agent.hpp"
#include "pqsm/config.hpp"
#include "pqsm/relay_store.hpp"
#include "pqsm/storage.hpp"
#include "pqsm/transport.hpp"
#include "vectors.hpp"

using namespace pqsm;

namespace {

const std::vector<Suite> kSuites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};

// The test nodes. Every input sees the same state: the nodes are rebuilt
// after an input that changed it.
//  * bob: both suites, two identity keys per suite; trent is rotated in his
//    retirement tables; Fetches outstanding for alice and trent.
//  * alice: both suites; Fetches for bob and for her own Node Identifiers.
//  * kim: supports both suites, has an identity key of suite 0x01 only;
//    Fetches outstanding for alice in both suites.
struct Nodes {
  std::unique_ptr<Node> bob, alice, kim;
  std::map<Suite, NodeId> bob2;
  std::map<Suite, std::vector<Bytes>> alice_publish;
  bool dirty = true;

  void fresh() {
    if (!dirty) return;
    bob = vectors::vectorBob(kSuites);
    alice = vectors::deterministicNode("alice", kSuites);
    Node::Options o;
    o.suites = kSuites;
    o.identity_suites = std::vector<Suite>{Suite::kEd25519_XWing};
    o.clock = [] { return vectors::kNow; };
    o.test_seed = [](const std::string& l, std::size_t k) { return vectors::testSeed("kim", l, k); };
    kim = std::make_unique<Node>(std::move(o));
    for (Suite s : kSuites) {
      bob2[s] = bob->addIdentityKey(s);
      alice_publish[s] = alice->makePublish(s);
      // Outstanding Fetches: Bundles of the other node are solicited, and a
      // Retirement message for alice concerns bob (rule 2) and alice herself.
      bob->makeFetch(s, alice->nodeId(s));
      alice->makeFetch(s, bob->nodeId(s));
      alice->makeFetch(s, alice->nodeId(s));
      kim->makeFetch(s, alice->nodeId(s));
      // trent: rotated at bob.
      bob->makeFetch(s, computeNodeId(s, vectors::trentIdentity(s).publicKey()));
      if (!std::holds_alternative<RetirementAccepted>(bob->processRetirement(vectors::trentRotation(s, 0))))
        __builtin_trap();
    }
    dirty = false;
  }
};

Nodes& nodes() {
  static Nodes n;
  n.fresh();
  return n;
}

// The identity that signs the fuzzer's Retirement Notices; unknown to bob.
const Identity& mallory(Suite s) {
  static const std::vector<Identity> ids = [] {
    std::vector<Identity> v;
    for (Suite x : kSuites)
      v.push_back(Identity::fromSeeds(x, vectors::testSeed("mallory", "ed25519", 32), vectors::testSeed("mallory", "mldsa", 32)));
    return v;
  }();
  for (const Identity& id : ids)
    if (id.suite() == s) return id;
  __builtin_trap();
}
const Identity& trent(Suite s) {
  static const std::vector<Identity> ids = [] {
    std::vector<Identity> v;
    for (Suite x : kSuites) v.push_back(vectors::trentIdentity(x));
    return v;
  }();
  for (const Identity& id : ids)
    if (id.suite() == s) return id;
  __builtin_trap();
}

// Rules 1-3 of "Processing a Retirement Message", restated from the public
// state of `node`: does it accept `m` (carried by a notice from `via`)?
bool acceptable(const Node& node, const RetirementMessage& m, const std::optional<NodeId>& via = std::nullopt) {
  if (!node.supports(m.suite)) return false;
  const NodeId n = m.nodeId();
  const RetirementStatus cur = node.retirementStatus(m.suite, n);
  bool peer = false;
  for (const NodeId& k : node.ownNodeIds(m.suite)) peer = peer || node.lastSequence(k, n).has_value();
  const bool concerned = peer || cur.retired() || node.fetchOutstanding(m.suite, n) || node.heldBundles(m.suite, n) ||
                         node.isOwnNodeId(m.suite, n) || (via && *via == n);
  return concerned && nextRetirementStatus(cur, m).has_value() && !retirementError(m);
}

void checkStatusRules(const RetirementMessage& m) {
  const RetirementStatus active{}, revoked = revokedStatus();
  const RetirementStatus rotated = rotatedStatus(0x01, NodeId{0x55}, Hash{});
  // A status never goes back.
  if (nextRetirementStatus(revoked, m)) __builtin_trap();
  auto fromActive = nextRetirementStatus(active, m);
  if (!fromActive || !fromActive->retired()) __builtin_trap();
  auto fromRotated = nextRetirementStatus(rotated, m);
  if (fromRotated && *fromRotated != revoked) __builtin_trap();
  if (!m.rotation() && (*fromActive != revoked || !fromRotated)) __builtin_trap();
  // A Rotation agrees with itself: never changes the status it set.
  if (m.rotation() && nextRetirementStatus(*fromActive, m)) __builtin_trap();
}

// A Sealed Message to `receiver`'s signed prekey `spk` carrying an Inner
// Message whose bytes are `inner(header, enc)`, of length `inner_len`.
template <typename F>
Bytes seal(Suite s, const NodeId& receiver, const PrekeyRecord& spk, std::size_t inner_len, F&& inner) {
  const SuiteParams& p = params(s);
  Bytes header = envelopeHeader(s, static_cast<std::uint32_t>(37 + p.Nenc + inner_len + p.Nt), receiver, spk.kind,
                                spk.prekey_id);
  static const Bytes seed(64, 0x5a);
  auto snd = HpkeSender::setup(spk.prekey_pk, sealedInfo(s, receiver, spk.kind, spk.prekey_id), ByteView(seed));
  if (!snd) __builtin_trap();
  Bytes msg = header;
  msg.insert(msg.end(), snd->enc().begin(), snd->enc().end());
  Bytes pt = inner(header, snd->enc());
  Bytes ct = snd->seal(header, pt);
  msg.insert(msg.end(), ct.begin(), ct.end());
  return msg;
}

// A correctly signed Retirement Notice from `id` with arbitrary `content`.
Bytes notice(Suite s, const Identity& id, const NodeId& receiver, const PrekeyRecord& spk, const Bytes& content,
             std::uint64_t seq) {
  const SuiteParams& p = params(s);
  return seal(s, receiver, spk, innerSize(p, content.size()), [&](const Bytes& header, const Bytes& enc) {
    InnerMessage m;
    m.content_type = static_cast<std::uint8_t>(ContentType::kRetirementNotice);
    m.sender = computeNodeId(s, id.publicKey());
    m.sender_ik = id.publicKey();
    m.sequence = seq;
    m.content = content;
    m.signature = id.sign(messageSignedData(header, enc, m.content_type, m.sender, m.sender_ik, m.sequence, content),
                          SignMode::kDeterministic);
    return encodeInner(p, m);
  });
}

// Checks the outcome of a Retirement Notice from `sender` with `content`.
// Returns true if bob's state changed.
bool checkNotice(Node& bob, Suite s, const NodeId& receiver, const NodeId& sender, const Bytes& msg,
                 const Bytes& content) {
  std::optional<RetirementMessage> carried;
  try {
    carried = decodeRetirementNotice(content, s, bob.supportedSuites());
  } catch (const DecodeError&) {
  }
  const bool sender_retired = bob.retirementStatus(s, sender).retired();
  const bool passes10 = !sender_retired || (carried && carried->nodeId() == sender);
  const bool expect = passes10 && carried && acceptable(bob, *carried, sender);
  const std::size_t before = bob.retirementCount(s);
  auto r = bob.receive(msg);
  if (auto* rj = std::get_if<Rejected>(&r)) {
    if (expect) __builtin_trap();
    // content shorter than 8 bytes: step 7; a retired sender without a
    // notice for itself: step 10; everything else: step 11.
    const int want = content.size() < 8 ? 7 : !passes10 ? 10 : 11;
    if (rj->step != want) __builtin_trap();
    if (bob.retirementCount(s) != before || bob.lastSequence(receiver, sender)) __builtin_trap();
    return false;
  }
  auto* a = std::get_if<Accepted>(&r);
  if (!a || !expect || !a->retirement || a->content != content || a->receiver != receiver) __builtin_trap();
  const NodeId n = carried->nodeId();
  if (!a->retirement->status.retired() || a->retirement->node_id != n) __builtin_trap();
  if (bob.retirementStatus(s, n) != a->retirement->status || bob.fetchOutstanding(s, n)) __builtin_trap();
  if (a->retirement->own_key_exposed != bob.isOwnNodeId(s, n)) __builtin_trap();
  if (a->retirement->own_key_exposed && !bob.ownRetirement(n).exposed) __builtin_trap();
  return true;
}

// The parsers of the implementation's own formats. A parser either throws
// its documented exception or returns a value whose encoding is the input
// (the state encodings are canonical).
void implementationParsers(ByteView in) {
  // Node state.
  Node::Options no;
  no.suites = kSuites;
  no.clock = [] { return vectors::kNow; };
  try {
    auto node = Node::importState(in, no);
    SecretBytes again = node->exportState();
    if (!std::equal(again.view().begin(), again.view().end(), in.begin(), in.end())) __builtin_trap();
  } catch (const DecodeError&) {
  } catch (const std::invalid_argument&) {
  }
  // Agent state (with no pre-signed Revocations) and the pre-signed file.
  static const Bytes no_presigned{0, 1, 0, 0, 0, 0};
  AgentOptions ao;
  ao.clock = [] { return vectors::kNow; };
  try {
    auto agent = Agent::load(in, no_presigned, ao);
    (void)agent->exportState();
    (void)agent->nextDeadline();
  } catch (const DecodeError&) {
  } catch (const std::invalid_argument&) {
  }
  try {
    Agent::validatePresigned(in);
  } catch (const DecodeError&) {
  }
  // Sealed container header.
  try {
    (void)storage::parseContainerHeader(in);
  } catch (const storage::StorageError&) {
  }
  // Relay records: the checksummed record, and every payload parser (on
  // the input as a payload: the checksum does not stop the fuzzer there).
  for (std::uint8_t type = 1; type <= 7; ++type) {
    try {
      (void)RelayFileStore::parseRecord(in, type);
    } catch (const DecodeError&) {
    }
  }
  for (Suite s : kSuites) {
    NodeId n{};
    if (in.size() >= 33) std::copy(in.begin() + 1, in.begin() + 33, n.begin());
    try {
      (void)RelayFileStore::parseEntry(in, s, n);
    } catch (const DecodeError&) {
    }
    try {
      (void)RelayFileStore::parseSeen(in, s, n);
    } catch (const DecodeError&) {
    }
    try {
      (void)RelayFileStore::parseOneTime(in, s, n);
    } catch (const DecodeError&) {
    }
    try {
      (void)RelayFileStore::parseRetired(in, s, n);
    } catch (const DecodeError&) {
    }
    try {
      (void)RelayFileStore::parsePublished(in, s, n);
    } catch (const DecodeError&) {
    }
  }
  try {
    (void)RelayFileStore::parseMail(in);
  } catch (const DecodeError&) {
  }
  // Configuration files.
  const std::string text(in.begin(), in.end());
  try {
    (void)config::parseNodeConfig(text);
  } catch (const config::ConfigError&) {
  }
  try {
    (void)config::parseRelayConfig(text);
  } catch (const config::ConfigError&) {
  }
}

// Relay addresses, relay lists, Contacts: decoders are strict and their
// encodings canonical; the text forms round-trip.
void relayListCodecs(ByteView in) {
  try {
    const RelayList l = decodeRelayList(in);
    if (relayListError(l) || l.empty() || l.size() > kMaxRelays) __builtin_trap();
    if (encodeRelayList(l) != Bytes(in.begin(), in.end()) || relayListSize(l) != in.size()) __builtin_trap();
    if (in.size() > kMaxRelayListSize || !contentOk(static_cast<std::uint8_t>(ContentType::kRelayList), in)) __builtin_trap();
  } catch (const DecodeError&) {
    if (contentOk(static_cast<std::uint8_t>(ContentType::kRelayList), in)) __builtin_trap();
  }
  try {
    Reader r(in);
    const RelayAddress a = decodeRelayAddress(r);
    if (encodeRelayAddress(a) != Bytes(in.begin(), in.begin() + static_cast<std::ptrdiff_t>(r.position())))
      __builtin_trap();
  } catch (const DecodeError&) {
  }
  try {
    const Contact c = decodeContact(in);
    if (encodeContact(c) != Bytes(in.begin(), in.end())) __builtin_trap();
    if (parseContactText(contactText(c)) != c) __builtin_trap();
  } catch (const DecodeError&) {
  }
  const std::string text(in.begin(), in.end());
  try {
    const Contact c = parseContactText(text);
    if (contactText(c) != text) __builtin_trap();
  } catch (const DecodeError&) {
  }
  try {
    const Bytes b = base64UrlDecode(text);
    if (base64UrlEncode(b) != text) __builtin_trap();
  } catch (const DecodeError&) {
  }
  try {
    const RelayAddress a = parseRelayAddressText(text);
    if (relayAddressError(a) || hostSyntaxError(a.host) || relayAddressText(a) != text) __builtin_trap();
  } catch (const std::invalid_argument&) {
  }
  // Retrieval message bodies.
  try {
    const NodeId n = decodeRetrieveRequestBody(in);
    if (!std::equal(n.begin(), n.end(), in.begin(), in.end())) __builtin_trap();
  } catch (const DecodeError&) {
  }
  try {
    const ChallengeValue c = decodeChallengeBody(in);
    if (!std::equal(c.begin(), c.end(), in.begin(), in.end())) __builtin_trap();
  } catch (const DecodeError&) {
  }
  try {
    const RetrievalEndBody e = decodeRetrievalEndBody(in);
    if (!std::equal(in.begin(), in.end(), encodeRetrievalEnd(Suite::kEd25519_XWing, e).begin() + 8)) __builtin_trap();
  } catch (const DecodeError&) {
  }
  try {
    const std::uint32_t batch = decodeRetrievalAckBody(in);
    if (!std::equal(in.begin(), in.end(), encodeRetrievalAck(Suite::kEd25519_XWing, batch).begin() + 8)) __builtin_trap();
  } catch (const DecodeError&) {
  }
  for (Suite s : kSuites) {
    try {
      const RetrieveBody b = decodeRetrieveBody(params(s), in);
      const Bytes again = encodeRetrieve(s, b);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
  }
}

// The relay's retrieval state machine ("Retrieving Stored Messages"), on
// a fresh relay where alice published and has stored messages. The input is
// a sequence of operations on connections: arbitrary messages, a correct
// Retrieve Request and Retrieve (alice signs), Acks, new Sealed Messages
// for alice, polls, time passing, new connections. Checked after each:
// only Challenge, Sealed Message and Retrieval End leave the relay on a
// retrieval connection; nothing before an accepted Retrieve; batches are
// 0, 1, 2, ... with the count of the messages before their End; a message
// is sent at most once per connection; a next batch only after the Ack of
// the previous; the stored messages never grow except by a new one; an
// Ack removes its batch's messages.
void retrievalMachine(ByteView in) {
  Node& alice = *nodes().alice;
  const Suite s = Suite::kEd25519_XWing;
  const NodeId a = alice.nodeId(s);
  const RelayAddress self{kRelayTransportTcp, 7000, "relay.test"};
  auto now = std::make_shared<std::uint64_t>(vectors::kNow);
  RelayOptions ro;
  ro.addresses = {self};
  Relay relay([now] { return *now; }, SuiteSet::all(), ro);
  for (const Bytes& m : nodes().alice_publish.at(s))
    if (relay.handle(m).rejected) __builtin_trap();
  std::uint32_t made = 0;
  auto sealedFor = [&] {
    const SuiteParams& p = params(s);
    const std::uint32_t len = static_cast<std::uint32_t>(minSealedBody(p) + 1);
    Bytes m = envelopeHeader(s, len, a, static_cast<std::uint8_t>(PrekeyKind::kSigned), 1);
    m.resize(8 + len, 0x33);
    const std::uint32_t k = made++;
    for (int i = 0; i < 4; ++i) m[m.size() - 1 - i] = static_cast<std::uint8_t>(k >> (8 * i));
    return m;
  };
  for (int i = 0; i < 3; ++i)
    if (relay.handle(sealedFor()).rejected) __builtin_trap();

  struct Conn {
    RelaySession session;
    std::optional<ChallengeValue> challenge;
    std::uint32_t next_batch = 0;
    std::uint32_t in_batch = 0;
    std::optional<std::uint32_t> unacked;
    std::map<std::uint32_t, std::vector<Bytes>> batches;
    std::set<Bytes> seen;
    bool closed = false;
  };
  std::vector<Conn> conns(1);
  std::size_t pos = 0;
  auto take = [&](std::size_t n) {
    ByteView v = in.subspan(pos, std::min(n, in.size() - pos));
    pos += v.size();
    return v;
  };
  auto check = [&](Conn& c, const std::vector<Bytes>& frames) {
    for (const Bytes& f : frames) {
      const OuterHeader h = decodeHeader(f, SuiteSet::all());
      if (h.type == MsgType::kChallenge) {
        if (c.session.retrieving) __builtin_trap();
        c.challenge = decodeChallengeBody(ByteView(f).subspan(8));
      } else if (h.type == MsgType::kSealed) {
        if (!c.session.retrieving || c.unacked || !c.seen.insert(f).second) __builtin_trap();
        c.batches[c.next_batch].push_back(f);
        ++c.in_batch;
      } else if (h.type == MsgType::kRetrievalEnd) {
        const RetrievalEndBody e = decodeRetrievalEndBody(ByteView(f).subspan(8));
        if (!c.session.retrieving || c.unacked || e.batch != c.next_batch || e.count != c.in_batch) __builtin_trap();
        c.batches[e.batch];
        c.unacked = e.batch;
        ++c.next_batch;
        c.in_batch = 0;
      } else {
        __builtin_trap();
      }
    }
    if (c.in_batch != 0) __builtin_trap();  // a batch always ends in the same output
  };
  while (pos < in.size()) {
    const std::uint8_t op = take(1)[0];
    Conn& c = conns[op % conns.size()];
    const std::size_t stored_before = relay.storedMessages(a);
    bool added = false;
    std::optional<std::uint32_t> acked;
    if (c.closed && (op >> 4) % 8 != 7) continue;
    try {
      switch ((op >> 4) % 8) {
        case 0: {  // an arbitrary message
          ByteView len = take(2);
          const std::size_t n = len.size() == 2 ? (len[0] << 8 | len[1]) : 0;
          ByteView m = take(n);
          if (!Relay::isRetrievalMessage(m)) break;
          // An Ack of the unacknowledged batch, as the fuzzer may write it.
          try {
            if (c.unacked && decodeHeader(m, SuiteSet::all()).type == MsgType::kRetrievalAck &&
                decodeRetrievalAckBody(m.subspan(8)) == *c.unacked) {
              acked = *c.unacked;
              c.unacked.reset();
            }
          } catch (const DecodeError&) {
          }
          auto out = relay.handleRetrieval(c.session, m);
          check(c, out.frames);
          c.closed = out.close;
          break;
        }
        case 1: {
          auto out = relay.handleRetrieval(c.session, encodeRetrieveRequest(s, a));
          check(c, out.frames);
          c.closed = out.close;
          break;
        }
        case 2: {
          if (!c.challenge) break;
          auto out = relay.handleRetrieval(c.session, alice.makeRetrieve(a, *c.challenge, self));
          const bool was = c.session.retrieving;
          check(c, out.frames);
          c.closed = out.close;
          if (!was && c.session.retrieving && relay.storedMessages(a) != c.batches[0].size()) __builtin_trap();
          break;
        }
        case 3: {
          ByteView b = take(1);
          const std::uint32_t batch = b.empty() ? 0 : b[0] % 4;
          const bool known = c.unacked && *c.unacked == batch;
          auto out = relay.handleRetrieval(c.session, encodeRetrievalAck(s, batch));
          if (known) {
            acked = batch;
            c.unacked.reset();
            for (const Bytes& m : c.batches[batch])
              for (const Bytes& st : relay.storedMessageList(a))
                if (st == m) __builtin_trap();
          }
          check(c, out.frames);
          c.closed = out.close;
          break;
        }
        case 4: {
          relay.handle(sealedFor());
          added = true;
          for (Conn& o : conns)
            if (!o.closed) check(o, relay.pollRetrieval(o.session));
          break;
        }
        case 5:
          check(c, relay.pollRetrieval(c.session));
          break;
        case 6: {
          ByteView t = take(1);
          *now += t.empty() ? 1 : t[0];
          relay.tick();
          break;
        }
        case 7:
          if (conns.size() < 4) conns.emplace_back();
          break;
      }
    } catch (const DecodeError&) {
      c.closed = true;
    }
    const std::size_t stored_after = relay.storedMessages(a);
    if (stored_after > stored_before + (added ? 1 : 0)) __builtin_trap();
    if (!acked && !added && stored_after != stored_before && (op >> 4) % 8 != 6) __builtin_trap();
  }
}

}  // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
  Nodes& n = nodes();
  Node& bob = *n.bob;
  ByteView in(data, size);

  // The input as a Retirement message, for the checks below.
  std::optional<RetirementMessage> retirement;
  try {
    retirement = decodeRetirement(in, SuiteSet::all());
    if (encodeRetirement(*retirement) != Bytes(in.begin(), in.end())) __builtin_trap();
    checkStatusRules(*retirement);
  } catch (const DecodeError&) {
  }

  // Fuzzer-controlled Inner Message, correctly encrypted to the signed
  // prekey of one of bob's keys (suite and key chosen by the first byte), so
  // steps 7-11 are reachable.
  if (size > 0) {
    const Suite s = kSuites[data[0] % kSuites.size()];
    const NodeId receiver = (data[0] & 2) ? n.bob2.at(s) : bob.nodeId(s);
    ByteView inner = in.subspan(1);
    const PrekeyRecord& spk = bob.prekeyRecord(receiver, PrekeyKind::kSigned, bob.currentSignedPrekeyId(receiver));
    Bytes msg = seal(s, receiver, spk, inner.size(), [&](const Bytes&, const Bytes&) { return Bytes(inner.begin(), inner.end()); });
    auto r2 = bob.receive(msg);
    if (auto* rj = std::get_if<Rejected>(&r2)) {
      // Only post-decryption steps (or step 3 for short plaintexts) may reject.
      if (rj->step != 3 && rj->step < 7) __builtin_trap();
    } else {
      auto* a = std::get_if<Accepted>(&r2);
      if (a && a->receiver != receiver) __builtin_trap();
      n.dirty = true;
    }

    // The same bytes as the content of a Retirement Notice that mallory
    // signs correctly: steps 7 to 10 pass, and step 11 decides on the
    // carried Retirement message. Then from trent, who is retired at bob:
    // step 10 lets it through only with a Retirement message for trent.
    static std::uint64_t seq = 0;
    const Bytes content(inner.begin(), inner.end());
    for (const Identity* id : {&mallory(s), &trent(s)}) {
      if (n.dirty) break;
      const NodeId sender = computeNodeId(s, id->publicKey());
      if (checkNotice(bob, s, receiver, sender, notice(s, *id, receiver, spk, content, ++seq), content)) n.dirty = true;
    }
  }

  // Node receive: never throws; returns Accepted, Rejected, a ValidBundle
  // or a RetirementAccepted.
  Nodes& n2 = nodes();  // fresh again if the sealed inputs changed the state
  Node& b = *n2.bob;
  Node& a = *n2.alice;
  Node& k = *n2.kim;
  const bool for_bob = retirement && acceptable(b, *retirement);
  const bool for_alice = retirement && acceptable(a, *retirement);
  const bool for_kim = retirement && acceptable(k, *retirement);
  auto r = b.receive(in);
  if (!std::holds_alternative<Rejected>(r)) n2.dirty = true;
  if (auto* acc = std::get_if<Accepted>(&r)) {
    if (!contentLengthOk(static_cast<std::uint8_t>(acc->content_type), acc->content.size())) __builtin_trap();
    if ((acc->content_type == ContentType::kRetirementNotice) != acc->retirement.has_value()) __builtin_trap();
    if (!b.isOwnNodeId(acc->suite, acc->receiver) || acc->sender == acc->receiver) __builtin_trap();
  }
  // A Retirement message is accepted by bob exactly when it is valid,
  // concerns him and changes the status.
  if (auto* ra = std::get_if<RetirementAccepted>(&r)) {
    if (!for_bob || ra->node_id != retirement->nodeId() || !ra->status.retired()) __builtin_trap();
    if (ra->own_key_exposed != b.isOwnNodeId(ra->suite, ra->node_id)) __builtin_trap();
    if (b.retirementStatus(ra->suite, ra->node_id) != ra->status) __builtin_trap();
    if (ra->successor_verified !=
        (retirement->rotation() && successorVerified(retirement->suite, *retirement->rotation(), b.supportedSuites())))
      __builtin_trap();
    // From then on: the same message changes nothing.
    if (!std::holds_alternative<RetirementRejected>(b.processRetirement(in))) __builtin_trap();
  } else if (for_bob) {
    __builtin_trap();
  }
  // alice has a Fetch for her own Node Identifier outstanding: a Retirement
  // message for it, which she did not send, makes her treat her key as exposed.
  auto ro = a.receive(in);
  if (!std::holds_alternative<Rejected>(ro)) n2.dirty = true;
  if (auto* ra = std::get_if<RetirementAccepted>(&ro)) {
    if (!for_alice || ra->own_key_exposed != a.isOwnNodeId(ra->suite, ra->node_id)) __builtin_trap();
    if (ra->own_key_exposed) {
      if (!a.ownRetirement(ra->node_id).exposed || !a.isRetiredKey(ra->node_id)) __builtin_trap();
      bool refused = false;
      try {
        (void)a.makePublish(ra->node_id);
      } catch (const std::logic_error&) {
        refused = true;
      }
      if (!refused) __builtin_trap();
    }
  } else if (for_alice) {
    __builtin_trap();
  }
  // kim, without identity key of suite 0x02, still processes its Retirement
  // messages, and accepts no Sealed Message of it.
  auto rk = k.receive(in);
  if (!std::holds_alternative<Rejected>(rk)) n2.dirty = true;
  if (std::holds_alternative<RetirementAccepted>(rk) != for_kim) __builtin_trap();
  if (auto* acc = std::get_if<Accepted>(&rk); acc && acc->suite != Suite::kEd25519_XWing) __builtin_trap();

  // Bundle and Retirement processing on the (possibly changed) nodes.
  if (!std::holds_alternative<BundleRejected>(a.processBundle(in))) n2.dirty = true;
  if (!std::holds_alternative<RetirementRejected>(b.processRetirement(in))) n2.dirty = true;
  (void)b.verifySuccessorLater(in);

  // Relay (fresh state per input), over a stream.
  Relay relay([] { return vectors::kNow; });
  auto rr = relay.handle(in);
  if (rr.retired.has_value() != (retirement && !retirementError(*retirement))) __builtin_trap();
  if (rr.retired) {
    const Suite s = rr.retired->suite;
    const NodeId& id = rr.retired->node_id;
    if (rr.rejected || id != retirement->nodeId() || relay.retirementStatus(s, id) != rr.retired->status) __builtin_trap();
    // A Fetch is answered with the stored message, never with a Bundle.
    auto f = relay.handle(encodeFetch(s, id));
    if (f.reply || f.retirement.size() != 1 || f.retirement[0] != Bytes(in.begin(), in.end())) __builtin_trap();
    // The same message again does not change the status.
    if (!relay.handle(in).rejected) __builtin_trap();
    // A relay that stored prekeys of N deletes them and takes no new ones.
    if (id == a.nodeId(s)) {
      Relay stocked([] { return vectors::kNow; });
      const std::vector<Bytes>& publish = n2.alice_publish.at(s);
      for (const Bytes& m : publish)
        if (stocked.handle(m).rejected) __builtin_trap();
      if (stocked.storedPrekeyRecords(s, id) == 0) __builtin_trap();
      if (!stocked.handle(in).retired || stocked.storedPrekeyRecords(s, id) != 0) __builtin_trap();
      for (const Bytes& m : publish)
        if (!stocked.handle(m).rejected) __builtin_trap();
    }
  }
  // The same input over a datagram transport that does not verify source
  // addresses: a Fetch, Retrieve Request or Retrieve is rejected,
  // everything else is processed the same.
  Relay relay_dg([] { return vectors::kNow; });
  auto rd = relay_dg.handle(in, Transport::kDatagram);
  bool is_fetch = false;
  try {
    const MsgType t = decodeHeader(in, SuiteSet::all()).type;
    is_fetch = t == MsgType::kFetch || t == MsgType::kRetrieveRequest || t == MsgType::kRetrieve;
  } catch (const DecodeError&) {
  }
  if (is_fetch) {
    if (!rd.rejected || rd.reply || !rd.retirement.empty()) __builtin_trap();
  } else if (rd.rejected != rr.rejected || rd.reason != rr.reason) {
    __builtin_trap();
  }

  // Stream framing: the input as a frame, split anywhere, decodes to itself;
  // the input as a byte stream never crashes the decoder.
  {
    const Bytes frame = encodeFrame(in);
    FrameDecoder dec;
    const std::size_t cut = size ? data[0] % (frame.size() + 1) : 0;
    dec.feed(ByteView(frame).first(cut));
    dec.feed(ByteView(frame).subspan(cut));
    auto m = dec.next();
    if (size <= kMaxFrameLength && (!m || *m != Bytes(in.begin(), in.end()) || dec.next())) __builtin_trap();
    FrameDecoder raw(4096);
    try {
      raw.feed(in);
      while (auto x = raw.next()) (void)x;
    } catch (const DecodeError&) {
    }
  }

  // Raw decoders on the input as a body, for every suite; round-trip check.
  for (Suite suite : kSuites) {
    const SuiteParams* p = &params(suite);
    try {
      PublishBody body = decodePublishBody(*p, in);
      Bytes again = encodePublish(p->suite, body);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      BundleBody body = decodeBundleBody(*p, in);
      Bytes again = encodeBundle(p->suite, body);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      InnerMessage m = decodeInner(*p, in);
      Bytes again = encodeInner(*p, m);
      if (!std::equal(again.begin(), again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      (void)decodeSealedBody(*p, in);
    } catch (const DecodeError&) {
    }
    try {
      RevocationBody body = decodeRevocationBody(*p, in);
      Bytes again = encodeRevocation(p->suite, body);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
      (void)revocationError(p->suite, body);
    } catch (const DecodeError&) {
    }
    try {
      RotationBody body = decodeRotationBody(*p, in);
      Bytes again = encodeRotation(p->suite, body);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
      // Validity never depends on the receiver's suites; the successor check may.
      (void)rotationError(p->suite, body);
      if (successorVerified(p->suite, body, SuiteSet::of(p->suite)) && body.new_suite != u8(p->suite)) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      (void)decodeRetirementNotice(in, p->suite, SuiteSet::of(p->suite));
    } catch (const DecodeError&) {
    }
  }
  if (size > 0) {
    if (auto succ = decodeSuccessor(data[0], in.subspan(1)))
      if (encodeSuccessor(*succ) != Bytes(in.begin() + 1, in.end())) __builtin_trap();
  }
  try {
    (void)decodeFetchBody(in);
  } catch (const DecodeError&) {
  }
  try {
    (void)decodeHeader(in, SuiteSet::all());
  } catch (const DecodeError&) {
  }
  implementationParsers(in);
  relayListCodecs(in);
  retrievalMachine(in);
  return 0;
}
