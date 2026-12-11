// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// A PQSM node ("Node State"): for each supported suite, its own Node
// Identifiers, one retirement table, the outstanding Fetches, the Bundles it
// holds and the one-time prekeys it has encrypted to; for each identity key,
// the key pair, prekeys, sequence counter, peer table and the Retirement
// messages sent and accepted for that key. It implements sending, the 12
// receive steps ("Receiving a Sealed Message"), "Processing a Bundle",
// "Processing a Retirement Message" and "Retiring One's Own Identity Key".
//
// Identity keys are named by their Node Identifier. Every function that
// takes a `Suite` instead of a key uses the first identity key that the node
// created in that suite (its "primary" key).
#pragma once

#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <variant>

#include "pqsm/crypto.hpp"
#include "pqsm/retirement.hpp"
#include "pqsm/wire.hpp"

namespace pqsm {

using Clock = std::function<std::uint64_t()>;
// "Prekeys": the private key of a one-time prekey is deleted when a message
// encrypted to it is accepted, and no later than two days after its
// not_after (a message sent just before not_after can still be retrieved).
inline constexpr std::uint64_t kOneTimePrekeyGrace = 2 * 86400;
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
  NodeId receiver{};  // the identity key that accepted the message (step 4)
  std::uint64_t sequence = 0;
  // Set when content_type is Retirement Notice: the carried Revocation or
  // Rotation message, applied in step 12.
  std::optional<RetirementAccepted> retirement;
};
struct Rejected {
  int step = 0;  // 1..11; step 2 also covers a rejected Bundle or Retirement message
  std::string reason;
  // Rejected at step 11 only because the limit on the rate of creation of
  // new peer records was exceeded (every other check passed).
  bool peer_limit = false;
};
// A Bundle that passed "Processing a Bundle". The node holds every Bundle it
// accepts until it discards it; send() takes one of them.
struct ValidBundle {
  Suite suite{};
  NodeId node_id{};
  Bytes ik;
  PrekeyRecord signed_prekey;
  std::optional<PrekeyRecord> one_time_prekey;
  bool operator==(const ValidBundle&) const = default;
};
// receive(): a Sealed Message is Accepted or Rejected; a Bundle (type 0x04,
// step 2) yields a ValidBundle or Rejected{2, ...}; a Revocation or Rotation
// (type 0x05 or 0x06, step 2) yields a RetirementAccepted or Rejected{2, ...}.
using ReceiveResult = std::variant<Accepted, Rejected, ValidBundle, RetirementAccepted>;

struct BundleRejected {
  std::string reason;
};
using BundleResult = std::variant<ValidBundle, BundleRejected>;

// What the node records about the retirement of one of its own identity keys.
struct OwnRetirement {
  // The node has sent a Retirement message for the key, or accepted one.
  bool retired = false;
  // It accepted a Retirement message for the key (which it did not send):
  // it treats the private key as exposed.
  bool exposed = false;
  // It has sent or accepted a Revocation for the key.
  bool revoked = false;
  // When it first sent or accepted a Retirement message for the key.
  std::optional<std::uint64_t> since;
  // The copy of the first Rotation that it signed and sent for the key.
  std::optional<Bytes> first_rotation;
  // Copies of the Retirement messages for the key that it sent, and of those
  // that it accepted ("Node State").
  std::vector<Bytes> sent;
  std::vector<Bytes> accepted;
};

// The relay table entry for a Node Identifier ("Relays of a Node"): the
// relay list that the node knows for it, and the `sequence` of the Relay
// List content that it came from, if any.
struct PeerRelays {
  RelayList relays;
  std::optional<std::uint64_t> sequence;
  bool operator==(const PeerRelays&) const = default;
};

class Node {
 public:
  struct Options {
    // Supported suites. A message of any other suite is rejected.
    std::vector<Suite> suites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};
    // Suites in which the node creates one identity key at construction;
    // nullopt means every supported suite. A supported suite without an
    // identity key processes Bundles and Retirement messages and sends
    // Fetches, but accepts and sends no Sealed Message.
    std::optional<std::vector<Suite>> identity_suites;
    Clock clock = systemNow;
    TestSeedFn test_seed;  // vectors only; empty = real randomness, hedged ML-DSA
    std::uint64_t signed_prekey_lifetime = 7 * 86400;    // MUST be <= 29 days
    std::uint64_t one_time_prekey_lifetime = 29 * 86400;  // MUST be <= 29 days
    // Step 11 rate limit on creating new peer records: at most
    // `max_new_peers` new records per `new_peer_window` seconds, over all
    // suites and keys. 0 disables the limit (the default).
    std::size_t max_new_peers = 0;
    std::uint64_t new_peer_window = 3600;
    // Local timeout after which a Fetch is no longer outstanding
    // ("Processing a Bundle", SHOULD). 0 disables it.
    std::uint64_t fetch_timeout = 0;
  };

  explicit Node(Options opts);
  Node(const Node&) = delete;
  Node& operator=(const Node&) = delete;

  // ----------------------------------------------------------- persistence
  // The complete state of the node ("Node State"), in the versioned format
  // of README "On-disk format", except the Revocations signed in advance,
  // which are stored apart (presignedRevocations()). It contains private
  // keys: store it only encrypted (storage::NodeStore). The encoding is
  // canonical: importState(exportState()) exports the same bytes.
  SecretBytes exportState() const;
  // Restores a node from exportState(). `opts` supplies the clock, the
  // limits and the test seeds; the suites, keys and tables come from the
  // state. Strict: throws DecodeError on malformed, non-canonical or
  // inconsistent input (a Node Identifier that is not the hash of its key,
  // a private key that does not match its public key, a Prekey Record whose
  // signature does not verify, ...).
  static std::unique_ptr<Node> importState(ByteView state, Options opts);
  // The Revocations signed in advance, by identity key.
  std::vector<std::pair<NodeId, Bytes>> presignedRevocations() const;
  std::optional<Bytes> presignedRevocation(const NodeId& key) const;

  // ---------------------------------------------------------------- timers
  // The earliest time at which a deletion of expirePrekeys() becomes due
  // (two days after a one-time prekey's not_after, 30 days after a signed prekey was
  // replaced or after its not_after, 30 days after an own key was retired,
  // a used one-time prekey entry, a held Bundle, a Fetch timeout); nullopt
  // if none. A caller that runs tick() at that time deletes every private
  // key at its deadline, even if nothing else happens.
  std::optional<std::uint64_t> nextDeadline() const;
  // Performs the deletions that are due; true if the state changed.
  bool tick() { return expirePrekeys(); }

  // ------------------------------------------------------ suites and keys
  bool supports(Suite s) const { return suites_.count(s) != 0; }
  SuiteSet supportedSuites() const;
  // Creates a new identity key of a supported suite (for example a
  // successor of the same suite) and its signed prekey; returns its Node
  // Identifier.
  NodeId addIdentityKey(Suite s);
  // The node's own Node Identifiers of suite `s`: every identity key of that
  // suite that it has or has had, in the order of creation.
  std::vector<NodeId> ownNodeIds(Suite s) const;
  bool isOwnNodeId(Suite s, const NodeId& n) const;
  bool hasIdentityKey(Suite s) const;
  // Primary key of a suite (throws if the suite has no identity key).
  const NodeId& nodeId(Suite s) const;
  Suite suiteOf(const NodeId& key) const;
  const Bytes& identityKey(const NodeId& key) const;
  const Bytes& identityKey(Suite s) const { return identityKey(nodeId(s)); }

  // --------------------------------------------------------------- prekeys
  // Signing a Prekey Record throws std::logic_error once the key is retired.
  void rotateSignedPrekey(const NodeId& key);
  void rotateSignedPrekey(Suite s) { rotateSignedPrekey(nodeId(s)); }
  std::vector<std::uint32_t> addOneTimePrekeys(const NodeId& key, std::size_t count);
  std::vector<std::uint32_t> addOneTimePrekeys(Suite s, std::size_t count) { return addOneTimePrekeys(nodeId(s), count); }
  // Performs every deletion that is due ("Prekeys", "Retiring One's Own
  // Identity Key", "Sending a Sealed Message"): one-time prekeys two days
  // after their not_after (kOneTimePrekeyGrace);
  // signed prekeys 30 days after they were replaced or after their
  // not_after, whichever comes first; the identity private key and every
  // prekey private key of a key 30 days after it was retired; used one-time
  // prekey entries and held Bundles whose not_after has passed; Fetches older
  // than the timeout. Every operation of the node calls it first.
  bool expirePrekeys();
  bool holdsPrekey(const NodeId& key, PrekeyKind k, std::uint32_t id) const;
  bool holdsPrekey(Suite s, PrekeyKind k, std::uint32_t id) const { return holdsPrekey(nodeId(s), k, id); }
  std::size_t oneTimePrekeyCount(const NodeId& key) const;
  std::size_t oneTimePrekeyCount(Suite s) const { return oneTimePrekeyCount(nodeId(s)); }
  std::size_t signedPrekeyCount(const NodeId& key) const;
  // One-time prekeys of other nodes that this suite has encrypted to.
  std::size_t usedRemoteOneTimePrekeyCount(Suite s) const { return st(s).used_one_time.size(); }
  std::size_t peerCount(const NodeId& key) const;
  std::size_t peerCount(Suite s) const { return peerCount(nodeId(s)); }
  std::vector<std::uint32_t> oneTimePrekeyIds(const NodeId& key) const;
  // The held one-time prekeys whose not_after has not passed (publishable).
  std::vector<std::uint32_t> unexpiredOneTimePrekeyIds(const NodeId& key) const;
  std::uint32_t nextPrekeyId(const NodeId& key) const;
  // When the current signed prekey of `key` was generated.
  std::uint64_t signedPrekeyCreatedAt(const NodeId& key) const;
  // When the identity key was created.
  std::uint64_t keyCreatedAt(const NodeId& key) const;
  // The key is not retired, not forgotten, and its private key is held.
  bool keyUsable(const NodeId& key) const;
  // The identity private key is held and not due for deletion (a retired
  // key can still sign Retirement Notices for itself).
  bool canSign(const NodeId& key) const;
  struct PeerInfo {
    NodeId node_id{};
    Bytes ik;
    std::uint64_t last_sequence = 0;
  };
  std::vector<PeerInfo> peers(const NodeId& key) const;
  // The retirement table of suite `s`.
  std::vector<std::pair<NodeId, RetirementStatus>> retirementTable(Suite s) const;

  // Publish messages carrying the current signed prekey and all held
  // unexpired one-time prekeys, split so that each body_length is at most
  // 65535 ("Transport"); every Publish repeats the signed prekey. Throws
  // std::logic_error once the key is retired.
  std::vector<Bytes> makePublish(const NodeId& key);
  // The same with only the listed held one-time prekeys (each must be held
  // and unexpired); with an empty list, the signed prekey alone.
  std::vector<Bytes> makePublish(const NodeId& key, const std::vector<std::uint32_t>& one_time_ids);
  std::vector<Bytes> makePublish(Suite s) { return makePublish(nodeId(s)); }

  // --------------------------------------------------------------- Bundles
  // A Fetch for `target` in suite `s`, recorded as outstanding. A node can
  // have several Fetches for one N outstanding. Throws std::logic_error if
  // `target` is revoked. Any supported suite can send a Fetch, also one
  // without identity key, and `target` can be an own Node Identifier.
  Bytes makeFetch(Suite s, const NodeId& target);
  std::size_t outstandingFetches(Suite s, const NodeId& target) const;
  bool fetchOutstanding(Suite s, const NodeId& target) const { return outstandingFetches(s, target) != 0; }
  // The local timeout of one Fetch for `target` (the oldest).
  void dropFetch(Suite s, const NodeId& target);
  // "Processing a Bundle": the Bundle answers the Fetch for
  // N = NodeID(suite, ik); it is rejected unless such a Fetch is
  // outstanding, N is not retired and its Prekey Records are valid. An
  // accepted Bundle ends exactly one outstanding Fetch for N and is held.
  BundleResult processBundle(ByteView msg);
  // The validity rules for a Bundle answering a Fetch for (requested, suite),
  // including that `requested` is not retired; no Fetch needed, no state change.
  BundleResult validateBundle(ByteView msg, const NodeId& requested, Suite suite) const;
  std::size_t heldBundles(Suite s, const NodeId& n) const;
  std::vector<ValidBundle> heldBundleList(Suite s, const NodeId& n) const;
  // Discards one held Bundle equal to `b` (a node may discard a Bundle it
  // no longer needs; it can then no longer send with it).
  void releaseBundle(const ValidBundle& b);
  // Considers every outstanding Fetch no longer outstanding (local timeout),
  // for example after a restart, when their answers can no longer arrive.
  void dropAllFetches();

  // --------------------------------------------------------------- sending
  // "Sending a Sealed Message" with identity key `key`: `bundle` must be a
  // Bundle that the node accepted and still holds (the caller may leave out
  // its one-time prekey to use the signed prekey), whose signed prekey has
  // not expired; the one-time prekey is used if it has not expired and no
  // identity key of the suite has encrypted to it, otherwise the signed
  // prekey. Throws when the recipient is retired, when `key` is retired and
  // the content is not a Retirement Notice for `key`, and when a Retirement
  // Notice carries a Retirement message for an own key that the rules of
  // "Retiring One's Own Identity Key" forbid to send. A Retirement Notice
  // for an own key is applied with retire() before it is sent.
  Bytes send(const NodeId& key, ContentType type, ByteView content, const ValidBundle& bundle);
  Bytes send(ContentType type, ByteView content, const ValidBundle& bundle) {
    return send(nodeId(bundle.suite), type, content, bundle);
  }
  // "Message Exchanges": an answer to `to` (Acknowledgment of a Data
  // message; Data or Acknowledgment Not Found for a Data Request), sent with
  // the identity key that accepted it. Throws for an Acknowledgment or a
  // Retirement Notice (never answered) and when that key is retired.
  Bytes answer(const Accepted& to, ContentType type, ByteView content, const ValidBundle& bundle);

  // ------------------------------------------------------------- receiving
  // The 12 receive steps, in order. When it processes a Sealed Message, the
  // node changes its state only in step 12 (deletions that are due by time
  // happen first, in expirePrekeys()).
  ReceiveResult receive(ByteView msg);
  // "Processing a Retirement Message" for a complete message of type 0x05 or
  // 0x06. The rules are evaluated cheapest first (2, 3, then the signature
  // of rule 1); a rejected message changes no state.
  RetirementResult processRetirement(ByteView msg);
  // The retirement table of suite `s`: the status recorded for N.
  RetirementStatus retirementStatus(Suite s, const NodeId& n) const;
  std::size_t retirementCount(Suite s) const { return st(s).retired.size(); }
  // "MAY verify the successor later": for a Rotation that agrees with the
  // status recorded for its N, whether its successor is verified now.
  // nullopt if the message is not such a Rotation. Changes no state other
  // than the relay table: if the successor is verified and the table has no
  // relay list for it, the relay list of N is recorded for it.
  std::optional<bool> verifySuccessorLater(ByteView rotation_msg);

  // ----------------------------------------------------------- relay table
  // "Relays of a Node": per suite, N -> relay list and optional sequence.
  // A Contact replaces the relay list of its Node Identifier and keeps the
  // recorded sequence. Throws std::invalid_argument for an unsupported
  // suite, an invalid list or an own Node Identifier.
  void addContact(const Contact& c);
  std::optional<PeerRelays> peerRelays(Suite s, const NodeId& n) const;
  std::vector<std::pair<NodeId, PeerRelays>> relayTable(Suite s) const;

  // ---------------------------------------------- own relays of each key
  // The relay list of an identity key (empty: none set). Setting it does
  // not publish anything (the caller publishes first). Throws for a retired
  // key or an invalid list.
  void setRelayList(const NodeId& key, const RelayList& relays);
  const RelayList& relayList(const NodeId& key) const;
  // Records that prekeys of `key` were published at `relay` now.
  void notePublished(const NodeId& key, const RelayAddress& relay);
  // The last time prekeys of `key` were published at each relay.
  std::map<RelayAddress, std::uint64_t> publishedRelays(const NodeId& key) const;
  // The stream addresses from which `key` retrieves: those of its relay
  // list, and every relay removed from the list until it has retrieved
  // there once at least 30 days after it last published there.
  std::vector<RelayAddress> retrievalRelays(const NodeId& key) const;
  // A retrieval of `key` at `relay` completed now: a removed relay whose
  // obligation is met is dropped. Returns true if the state changed.
  bool noteRetrieved(const NodeId& key, const RelayAddress& relay);

  // -------------------------------------------- retiring one's own key
  // A complete Revocation message for `key`. Signing does not retire the key.
  Bytes signRevocation(const NodeId& key) const;
  Bytes signRevocation(Suite s) const { return signRevocation(nodeId(s)); }
  // Signs a Revocation in advance and keeps it for exposureResponse(); the
  // application stores the returned copy apart from the private key.
  Bytes presignRevocation(const NodeId& key);
  // Gives the node a Revocation of `key` signed in advance (for example
  // after the private key was lost).
  void holdPresignedRevocation(const NodeId& key, ByteView revocation);
  // successor_signed_data signed by `key`, by which it agrees to succeed
  // (`old_suite`, `old_node_id`). Refused once `key` is retired.
  Bytes signSuccessorConsent(const NodeId& key, Suite old_suite, const NodeId& old_node_id) const;
  // A Rotation that retires `key` and names `successor_ik` of `new_suite`,
  // with `new_signature` from signSuccessorConsent() of the successor. The
  // successor may be another key of this node or of another node. Signing
  // does not retire the key. Throws std::logic_error once the key is retired
  // or exposed, std::invalid_argument if the successor did not agree.
  Bytes makeRotation(const NodeId& key, Suite new_suite, ByteView successor_ik, ByteView new_signature);
  // To be called before a Retirement message for an own key is sent to any
  // party: checks the rules of "Retiring One's Own Identity Key", applies the
  // message to the state of the suite (status, Fetches, Bundles) and keeps a
  // copy. A Revocation is always allowed. A Rotation is allowed only if it
  // is one that this node signed with makeRotation() and it is the first
  // Rotation sent for the key (or a copy of it), and the node has neither
  // sent nor accepted a Revocation for the key.
  void retire(ByteView retirement_msg);
  const OwnRetirement& ownRetirement(const NodeId& key) const;
  const OwnRetirement& ownRetirement(Suite s) const { return ownRetirement(nodeId(s)); }
  bool isRetiredKey(const NodeId& key) const { return ownRetirement(key).retired; }
  // After the node accepted a Rotation for an own key that it did not send:
  // the message to send to relays (as itself) and to peers (in Retirement
  // Notices) to cancel that succession: a Revocation, signed now or in
  // advance, or else the copy of its own first Rotation. The returned
  // message has been applied with retire(). nullopt if the node has no
  // means, or if the accepted message was a Revocation (nothing to do).
  std::optional<Bytes> exposureResponse(const NodeId& key);
  // Deletes the identity private key of a retired key; after a Revocation
  // also every prekey private key of that key.
  void deletePrivateKeys(const NodeId& key);
  void deletePrivateKeys(Suite s) { deletePrivateKeys(nodeId(s)); }
  // Deletes every prekey private key of a retired key at once ("After a
  // Revocation, the node SHOULD delete every private key of that identity
  // at once"), keeping the identity private key for its Retirement Notices.
  void deletePrekeyPrivateKeys(const NodeId& key);
  bool holdsIdentityPrivateKey(const NodeId& key) const;
  bool holdsIdentityPrivateKey(Suite s) const { return holdsIdentityPrivateKey(nodeId(s)); }
  // A Retrieve message ("Retrieving Stored Messages", step 3) of `key`,
  // signed over the challenge and the address at which the node reached
  // the relay. The rules of "Retiring One's Own Identity Key" do not forbid
  // it: a rotated key retrieves for as long as it holds its private key.
  // Throws once the private key is deleted.
  Bytes makeRetrieve(const NodeId& key, const ChallengeValue& challenge, const RelayAddress& relay) const;
  // "MAY then delete the state of that identity key": allowed for a retired
  // key whose private keys are all deleted. Keeps its Node Identifier and
  // its Retirement messages.
  void forgetKey(const NodeId& key);
  bool keyForgotten(const NodeId& key) const;

  // ------------------------------------------- introspection / test support
  std::uint64_t sequence(const NodeId& key) const;
  std::uint64_t sequence(Suite s) const { return sequence(nodeId(s)); }
  void setSequence(const NodeId& key, std::uint64_t v);
  void setSequence(Suite s, std::uint64_t v) { setSequence(nodeId(s), v); }
  std::optional<std::uint64_t> lastSequence(const NodeId& key, const NodeId& peer) const;
  std::optional<std::uint64_t> lastSequence(Suite s, const NodeId& peer) const { return lastSequence(nodeId(s), peer); }
  // Re-derives the 32-byte private key of a held prekey (vectors only).
  SecretBytes prekeyPrivate(const NodeId& key, PrekeyKind k, std::uint32_t id) const;
  SecretBytes prekeyPrivate(Suite s, PrekeyKind k, std::uint32_t id) const { return prekeyPrivate(nodeId(s), k, id); }
  const PrekeyRecord& prekeyRecord(const NodeId& key, PrekeyKind k, std::uint32_t id) const;
  const PrekeyRecord& prekeyRecord(Suite s, PrekeyKind k, std::uint32_t id) const { return prekeyRecord(nodeId(s), k, id); }
  std::uint32_t currentSignedPrekeyId(const NodeId& key) const;
  std::uint32_t currentSignedPrekeyId(Suite s) const { return currentSignedPrekeyId(nodeId(s)); }

 private:
  struct Prekey {
    KemKeyPair key;
    PrekeyRecord record;
    std::optional<std::uint64_t> replaced_at;  // signed prekeys only
    std::uint64_t created_at = 0;
  };
  struct Peer {
    Bytes ik;
    std::uint64_t last_sequence = 0;
  };
  struct KeyState {
    Suite suite{};
    Identity identity;
    NodeId node_id{};
    std::string seed_prefix;  // labels of the deterministic seeds (vectors)
    std::map<std::uint32_t, Prekey> signed_pks;
    std::map<std::uint32_t, Prekey> one_time;
    std::uint32_t current_signed = 0;
    std::uint32_t next_prekey_id = 1;
    std::uint64_t sequence = 0;
    std::map<NodeId, Peer> peers;
    OwnRetirement own;
    std::optional<Bytes> presigned;           // Revocation signed in advance
    std::vector<Bytes> signed_rotations;      // Rotations signed with makeRotation()
    bool forgotten = false;
    std::uint64_t created_at = 0;
    RelayList relays;                                 // its relay list
    std::map<RelayAddress, std::uint64_t> published;  // last Publish per relay
  };
  struct HeldBundle {
    ValidBundle bundle;
  };
  struct SuiteState {
    std::map<NodeId, KeyState> keys;  // own Node Identifiers, with their state
    std::vector<NodeId> order;        // creation order; order.front() is the primary key
    // Retirement table, shared by every key of the suite: entries are never
    // deleted, and change only as the table "Changes of Retirement Status" allows.
    std::map<NodeId, RetirementStatus> retired;
    // Outstanding Fetches: for each N, the times at which they were sent.
    std::map<NodeId, std::deque<std::uint64_t>> fetches;
    std::vector<HeldBundle> held;
    // One-time prekeys encrypted to by any key of the suite: (N, prekey_id)
    // with not_after; an entry is forgotten once not_after has passed.
    std::map<std::pair<NodeId, std::uint32_t>, std::uint64_t> used_one_time;
    // Relay table ("Relays of a Node").
    std::map<NodeId, PeerRelays> relay_table;
  };

  SuiteState& st(Suite s);
  const SuiteState& st(Suite s) const;
  KeyState& ks(const NodeId& key);
  const KeyState& ks(const NodeId& key) const;
  KeyState* findOwn(Suite s, const NodeId& n);
  const KeyState* findOwn(Suite s, const NodeId& n) const;
  KeyState& createKey(Suite s);
  Prekey makePrekey(KeyState& k, PrekeyKind kind, std::uint64_t not_after);
  // The identity for signing; throws once its private key is deleted or due
  // for deletion (30 days after the key was retired).
  const Identity& signingIdentity(const KeyState& k) const;
  bool keyDeletionDue(const KeyState& k) const;
  // Rules 1-3 for a parsed Retirement message, without any state change.
  // `notice_sender` is the sender of the Retirement Notice that carries it.
  RetirementResult checkRetirement(const RetirementMessage& m, const std::optional<NodeId>& notice_sender) const;
  void applyRetirement(const RetirementAccepted& a, ByteView msg);
  // A verified successor without a relay list gets the relay list of N.
  void inheritRelays(Suite s, const NodeId& n, const RotationBody& r);
  // Records a status change made by a Retirement message (accepted or own).
  void applyStatus(Suite s, const NodeId& n, const RetirementStatus& next);
  SignMode signMode() const { return opts_.test_seed ? SignMode::kDeterministic : SignMode::kHedged; }

  struct ImportTag {};
  Node(ImportTag, Options opts) : opts_(std::move(opts)) {}
  void checkOptions() const;

  Options opts_;
  std::set<Suite> suites_;
  std::map<Suite, SuiteState> state_;
  std::deque<std::uint64_t> peer_creations_;  // times of recent new peer records
};

}  // namespace pqsm
