// An ECDP node: identities, prekeys, sequence counters, peer tables,
// sending and the 12 receive steps ("Receiving a Sealed Message").
#pragma once

#include <functional>
#include <map>
#include <deque>
#include <set>
#include <string>
#include <variant>

#include "ecdp/crypto.hpp"
#include "ecdp/wire.hpp"

namespace ecdp {

using Clock = std::function<std::uint64_t()>;
std::uint64_t systemNow();

// Produces fixed pseudo-random bytes for a label. When set on a Node, every
// key, encapsulation and ML-DSA signature becomes deterministic. Test vectors only.
using TestSeedFn = std::function<Bytes(const std::string& label, std::size_t n)>;

struct Accepted {
  NodeId sender{};
  ContentType content_type{};
  Bytes content;
  // Extra context for the application (not part of the delivery triple).
  Suite suite{};
  std::uint64_t sequence = 0;
};
struct Rejected {
  int step = 0;  // 1..11; step 2 also covers a rejected Bundle
  std::string reason;
};
// A Bundle that passed "Processing a Bundle".
struct ValidBundle {
  Suite suite{};
  NodeId node_id{};
  Bytes ik;
  PrekeyRecord signed_prekey;
  std::optional<PrekeyRecord> one_time_prekey;
};
// receive(): a Sealed Message is Accepted or Rejected; a Bundle (type 0x04,
// step 2) yields a ValidBundle or Rejected{2, ...}.
using ReceiveResult = std::variant<Accepted, Rejected, ValidBundle>;

struct BundleRejected {
  std::string reason;
};
using BundleResult = std::variant<ValidBundle, BundleRejected>;

class Node {
 public:
  struct Options {
    std::vector<Suite> suites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};
    Clock clock = systemNow;
    TestSeedFn test_seed;  // vectors only; empty = real randomness, hedged ML-DSA
    std::uint64_t signed_prekey_lifetime = 7 * 86400;  // MUST be <= 29 days
    std::uint64_t one_time_prekey_lifetime = 30 * 86400;
    // Step 11 rate limit on creating new peer records: at most
    // `max_new_peers` new records per `new_peer_window` seconds, over all
    // suites. 0 disables the limit (the default).
    std::size_t max_new_peers = 0;
    std::uint64_t new_peer_window = 3600;
  };

  explicit Node(Options opts);
  Node(const Node&) = delete;
  Node& operator=(const Node&) = delete;

  bool supports(Suite s) const { return suites_.count(s) != 0; }
  const NodeId& nodeId(Suite s) const { return st(s).node_id; }
  const Bytes& identityKey(Suite s) const { return st(s).identity.publicKey(); }

  // Prekey management.
  void rotateSignedPrekey(Suite s);
  std::vector<std::uint32_t> addOneTimePrekeys(Suite s, std::size_t count);
  // Deletes expired one-time prekeys and signed prekeys replaced > 30 days ago.
  void expirePrekeys();
  bool holdsPrekey(Suite s, PrekeyKind k, std::uint32_t id) const;
  std::size_t oneTimePrekeyCount(Suite s) const { return st(s).one_time.size(); }
  std::size_t usedRemoteOneTimePrekeyCount(Suite s) const { return st(s).used_remote_otpks.size(); }
  std::size_t peerCount(Suite s) const { return st(s).peers.size(); }

  // Publish messages carrying the current signed prekey and all held
  // one-time prekeys, split so that each body_length is at most 65535
  // ("Transport"); every Publish repeats the signed prekey.
  std::vector<Bytes> makePublish(Suite s) const;
  // Fetch for `target`; recorded as outstanding until a Bundle answers it.
  Bytes makeFetch(Suite s, const NodeId& target);
  // "Processing a Bundle": a Bundle answers the Fetch for
  // N = NodeID(suite, ik) with the Bundle's suite; it is rejected if that
  // Fetch is not outstanding. The Fetch stays outstanding until a Bundle
  // answering it is accepted (a rejected Bundle does not clear it).
  BundleResult processBundle(ByteView msg);
  // The validity rules for a Bundle answering a Fetch for (requested, suite).
  BundleResult validateBundle(ByteView msg, const NodeId& requested, Suite suite) const;
  bool fetchOutstanding(Suite s, const NodeId& target) const { return pending_fetches_.count({s, target}) != 0; }

  // "Sending a Sealed Message". Selects the one-time prekey unless this node
  // already encrypted to it (then the signed prekey), increments the sequence
  // counter, builds, signs and encrypts. Throws on invalid input.
  Bytes send(ContentType type, ByteView content, const ValidBundle& bundle);

  // The 12 receive steps, in order. State changes only in step 12.
  ReceiveResult receive(ByteView msg);

  // Introspection / test support.
  std::uint64_t sequence(Suite s) const { return st(s).sequence; }
  void setSequence(Suite s, std::uint64_t v) { st(s).sequence = v; }
  std::optional<std::uint64_t> lastSequence(Suite s, const NodeId& peer) const;
  // Re-derives the 32-byte private key of a held prekey (vectors only).
  SecretBytes prekeyPrivate(Suite s, PrekeyKind k, std::uint32_t id) const;
  const PrekeyRecord& prekeyRecord(Suite s, PrekeyKind k, std::uint32_t id) const;
  std::uint32_t currentSignedPrekeyId(Suite s) const { return st(s).current_signed; }

 private:
  struct Prekey {
    KemKeyPair key;
    PrekeyRecord record;
    std::optional<std::uint64_t> replaced_at;  // signed prekeys only
  };
  struct Peer {
    Bytes ik;
    std::uint64_t last_sequence = 0;
  };
  struct SuiteState {
    Identity identity;
    NodeId node_id{};
    std::map<std::uint32_t, Prekey> signed_pks;
    std::map<std::uint32_t, Prekey> one_time;
    std::uint32_t current_signed = 0;
    std::uint32_t next_prekey_id = 1;
    std::uint64_t sequence = 0;
    std::map<NodeId, Peer> peers;
    // One-time prekeys this node has encrypted to, keyed by (recipient
    // NodeID, prekey_id) within this suite, with their not_after; an entry
    // is forgotten once not_after has passed.
    std::map<std::pair<NodeId, std::uint32_t>, std::uint64_t> used_remote_otpks;
  };

  SuiteState& st(Suite s);
  const SuiteState& st(Suite s) const;
  Prekey makePrekey(Suite s, SuiteState& ss, PrekeyKind kind, std::uint64_t not_after);
  SignMode signMode() const { return opts_.test_seed ? SignMode::kDeterministic : SignMode::kHedged; }

  Options opts_;
  std::set<Suite> suites_;
  std::map<Suite, SuiteState> state_;
  std::set<std::pair<Suite, NodeId>> pending_fetches_;
  std::deque<std::uint64_t> peer_creations_;  // times of recent new peer records
};

}  // namespace ecdp
