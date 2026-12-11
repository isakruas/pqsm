// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// The node's policy layer: everything the specification leaves to the
// implementation's choice, on top of `Node` (README "Node policy").
//
// An Agent owns a Node and decides when to replace signed prekeys, how many
// one-time prekeys to publish at each relay, when to rotate the identity
// key, how to distribute Retirement messages, how to answer exposure, which
// successors to follow, and how to deliver reliably (Acknowledgments and
// resends). It implements "Relays of a Node": the relay list of each own
// identity key (published before it is advertised, sent to peers in Relay
// List contents), the relay table of peers (Contacts, Relay Lists,
// successors), one relay per recipient, and "Retrieving Stored Messages" at
// every relay of each own key.
//
// It performs no I/O: it consumes messages received from relays and timer
// ticks, and produces messages to send (outgoing()) and Data to hand to the
// application (inbox()). It names the connections that it wants
// (wantedLinks()); the caller opens them and reports onConnected,
// onConnectFailed and onDisconnected. The caller commits exportState()
// durably after every call that changed the state (dirty()) and only then
// sends the outgoing messages and delivers the inbox items, so no effect of
// a state change leaves the process before the change is committed.
#pragma once

#include <deque>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "pqsm/node.hpp"

namespace pqsm {

// A stream connection of the node to a relay address (transport tcp). A
// retrieval connection carries the one retrieval of `retrieval_key` that a
// connection is used for; the general connection (no key) carries Publish,
// Fetch, Sealed and Retirement messages. A datagram is sent to a udp address
// and has no connection (`retrieval_key` empty).
struct LinkId {
  RelayAddress addr;
  std::optional<NodeId> retrieval_key;
  auto operator<=>(const LinkId&) const = default;
  bool operator==(const LinkId&) const = default;
};
std::string linkText(const LinkId& l);

struct AgentOptions {
  std::vector<Suite> suites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};
  Clock clock = systemNow;
  TestSeedFn test_seed;  // tests only

  // The relay list given to a new identity key that has no other list (the
  // list of each key is kept in the state; setRelayList changes it). Keys
  // that use this list follow it when it changes (applyDefaultRelays).
  RelayList default_relays;

  // Prekeys ("Prekeys"): the signed prekey is replaced every
  // `signed_prekey_interval` (SHOULD: at least every 7 days) and gets a
  // not_after `signed_prekey_lifetime` ahead (MUST: at most 29 days).
  std::uint64_t signed_prekey_interval = 7 * 86400;
  std::uint64_t signed_prekey_lifetime = 14 * 86400;
  // One-time prekeys: each relay of a key's list gets `one_time_prekeys`
  // records; the node tops the relay up when fewer than
  // `one_time_prekeys_low` of those it published there are still unused
  // (checked after each retrieval and at each signed prekey replacement).
  // Each one-time prekey is published to one relay only.
  std::uint32_t one_time_prekeys = 100;
  std::uint32_t one_time_prekeys_low = 25;
  std::uint64_t one_time_prekey_lifetime = 29 * 86400;

  // Identity keys ("Retiring an Identity Key"): a Rotation every
  // `rotation_interval` (SHOULD: at least every 90 days; 0 disables).
  std::uint64_t rotation_interval = 90 * 86400;
  // Send Rotations to relays (true), or only to peers in Retirement
  // Notices, keeping the link private ("Security Considerations").
  bool rotation_to_relays = true;
  // Sign a Revocation when an identity key is generated, stored apart.
  bool presign_revocation = true;
  // Create a new identity key when a suite has no usable one left (after a
  // Revocation or an exposure).
  bool replace_retired_keys = true;
  // After a Rotation, the identity private key is kept for this long (and
  // until the Retirement Notices are sent and the key has retrieved once at
  // each of its relays after this time), so that messages in transit to the
  // rotated identity are still retrieved; at most 29 days (MUST: deleted no
  // later than 30 days after the Rotation).
  std::uint64_t retired_key_grace = 86400;

  // Successors ("Processing a Retirement Message"): follow only verified
  // successors, at most `max_rotations_followed` Rotations per message.
  bool follow_successors = true;
  std::uint32_t max_rotations_followed = 4;

  // Delivery ("Message Exchanges", "Security Considerations").
  bool acknowledge_data = true;      // acknowledge every accepted Data message
  bool reliable_delivery = true;     // resend unacknowledged content in a new message
  std::uint64_t resend_interval = 600;
  std::uint32_t max_send_attempts = 8;
  bool answer_data_requests = true;  // answer with offered data or Not Found
  // Data already delivered (by data_id) is not delivered again for this long.
  std::uint64_t dedup_window = 30 * 86400;

  // Transport: Sealed Messages in datagrams to the udp address of the
  // recipient's relay (same host as its tcp address), if `use_datagrams`;
  // one transport per recipient (a stream once a message to it does not
  // fit in `max_datagram` bytes).
  bool use_datagrams = false;
  std::size_t max_datagram = 65507;
  std::size_t max_message_size = 1u << 20;

  // A Fetch not answered within this time ends; the relay "does not
  // answer", and the next Fetch for that recipient goes to another relay of
  // its list.
  std::uint64_t fetch_timeout = 30;
  // Fetch for the node's own Node Identifiers, to learn of Retirement
  // messages for them that it did not send.
  std::uint64_t self_check_interval = 3600;
  // A new retrieval at each relay at least this often (SHOULD: once a day).
  std::uint64_t retrieval_interval = 3600;

  // Step 11: rate of creation of new peer records.
  std::size_t max_new_peers = 1000;
  std::uint64_t new_peer_window = 3600;

  // Throws std::invalid_argument with the reason if inconsistent.
  void validate() const;
};

struct Outgoing {
  std::uint64_t id = 0;
  LinkId link;           // the connection (or, for a datagram, the udp address)
  bool datagram = false;
  Bytes frame;           // a PQSM message
  bool durable = true;   // kept across restarts until sent
  std::string what;      // for the log; contains no secret
  std::optional<NodeId> publish_of;  // a Publish of this identity key
};

struct InboxItem {
  std::uint64_t id = 0;
  std::uint64_t received_at = 0;
  Suite suite{};
  NodeId sender{}, receiver{};
  std::uint64_t sequence = 0;
  NodeId data_id{};
  Bytes payload;
};

struct AgentEvent {
  enum Level : std::uint8_t { kDebug, kInfo, kWarn, kError } level = kInfo;
  std::string text;  // contains no secret
};

struct JobInfo {
  std::uint64_t id = 0;
  std::string kind, state, result;
  NodeId original{}, recipient{};
  std::uint32_t attempts = 0, followed = 0;
  NodeId data_id{};
  std::optional<RelayAddress> relay;  // the relay used for the recipient
};

class Agent {
 public:
  // A new node: identity keys in every suite, pre-signed Revocations, the
  // default relay list (staged until published).
  static std::unique_ptr<Agent> create(AgentOptions opts);
  // Restores an agent from exportState() and exportPresigned(). Strict:
  // throws DecodeError on malformed or inconsistent input.
  static std::unique_ptr<Agent> load(ByteView state, ByteView presigned, AgentOptions opts);
  // Everything but the pre-signed Revocations (contains private keys).
  SecretBytes exportState() const;
  // The pre-signed Revocations, stored apart from the private keys.
  SecretBytes exportPresigned() const;
  static void validatePresigned(ByteView presigned);  // strict parser check (fuzzing)

  // ---- relays ("Relays of a Node")
  // Changes the relay list of an own usable key. The node first publishes
  // prekeys at the relays that are new in the list; the list takes effect
  // (is given in Contacts and sent to peers in Relay List contents) once
  // those Publish messages are sent. Throws std::invalid_argument for an
  // invalid list, or a udp address without a tcp address of the same host
  // (Publish and retrieval use the stream). The key stops following
  // default_relays.
  void setRelayList(const NodeId& key, const RelayList& relays);
  // Makes the key follow default_relays again (and applies it).
  void useDefaultRelays(const NodeId& key);
  // Gives keys that follow default_relays the configured list, if it changed.
  void applyDefaultRelays();
  // The list of a key that is waiting for its Publish messages, if any.
  std::optional<RelayList> stagedRelayList(const NodeId& key) const;
  // The Contact of an own usable key; nullopt while it has no relay list in
  // effect.
  std::optional<Contact> contact(const NodeId& key) const;
  // Records the relay list of a Contact that the application received
  // through an authenticated channel.
  void addContact(const Contact& c);

  // ---- connections
  // The connections that the agent needs now: one retrieval connection per
  // own key and relay it retrieves from, and the general connections that
  // have messages to send or answers to wait for.
  std::set<LinkId> wantedLinks() const;
  void onConnected(const LinkId& link);
  // A connection attempt failed: the relay does not answer.
  void onConnectFailed(const LinkId& link);
  void onDisconnected(const LinkId& link);
  // A message received on a connection. Returns false if the connection
  // must be closed (protocol error, or a batch that is not acknowledged).
  bool onFrame(const LinkId& link, ByteView msg);
  // Connections that the agent wants closed (to retrieve again on a new one).
  std::vector<LinkId> takeCloseRequests();
  bool linkConnected(const LinkId& link) const;

  std::optional<std::uint64_t> nextDeadline() const;
  void tick();

  // ---- commands
  // Sends Data to `to`, which needs a relay list (a Contact, a Relay List or
  // an inherited list). The suite is the one in which the relay table has
  // `to` if not given. Returns the job id; the data_id is random if not given.
  std::uint64_t sendData(const NodeId& to, ByteView payload, std::optional<NodeId> data_id = std::nullopt,
                         std::optional<Suite> suite = std::nullopt);
  std::uint64_t requestData(const NodeId& from, const NodeId& data_id, std::optional<Suite> suite = std::nullopt);
  // Publishes the signed prekey and a stock of one-time prekeys of every
  // usable key at every relay of its list.
  void publishAll();
  // Rotation to a new identity key of the same suite; returns the successor.
  // The successor gets the relay list of the retired key and publishes
  // there before the Rotation is sent.
  NodeId rotate(const NodeId& key);
  // Revocation of an own key (signed now, or the one signed in advance).
  void revoke(const NodeId& key);
  // Fetches for the own Node Identifiers now, at the relays of each key.
  void checkSelf();

  // ---- effects (after the state is committed)
  const std::deque<Outgoing>& outgoing() const { return queue_; }
  // The message left the process (written to its connection, or sent as a
  // datagram).
  void sent(std::uint64_t outgoing_id);
  const std::vector<InboxItem>& inbox() const { return inbox_; }
  void delivered(std::uint64_t inbox_id);
  std::vector<AgentEvent> takeEvents();
  bool dirty() const { return dirty_; }
  bool presignedDirty() const { return presigned_dirty_; }
  void markClean() { dirty_ = presigned_dirty_ = false; }

  // ---- inspection
  Node& node() { return *node_; }
  const Node& node() const { return *node_; }
  std::optional<JobInfo> job(std::uint64_t id) const;
  std::vector<JobInfo> jobs() const;
  // Application hook: the data offered for a data_id (Data Requests).
  std::function<std::optional<Bytes>(const NodeId& data_id)> lookupOffer;
  std::string describeIds() const;
  std::string describePeers() const;
  std::string describeStatus() const;
  std::string describeRelays() const;
  // The successor recorded for a rotated peer: new_suite, new_node_id, verified.
  struct Successor {
    std::uint8_t new_suite = 0;
    NodeId new_node_id{};
    bool verified = false;
  };
  std::optional<Successor> successorOf(Suite s, const NodeId& n) const;
  // When the last retrieval of `key` at `relay` completed (batch 0
  // processed), in this process.
  std::optional<std::uint64_t> lastRetrieval(const NodeId& key, const RelayAddress& relay) const;

 private:
  enum class JobKind : std::uint8_t { kData = 1, kRequest = 2, kAnswer = 3, kNotice = 4, kRelayList = 5 };
  enum class JobState : std::uint8_t { kNeedBundle = 1, kFetching = 2, kAwaitAck = 3, kDone = 4, kFailed = 5 };
  struct SentAttempt {
    NodeId recipient{};
    std::uint64_t sequence = 0;
    Hash hash{};
  };
  struct Job {
    std::uint64_t id = 0;
    JobKind kind = JobKind::kData;
    JobState state = JobState::kNeedBundle;
    bool suite_known = false;
    Suite suite = Suite::kEd25519_XWing;
    NodeId key{};  // sending key (fixed for answers and notices)
    bool key_fixed = false;
    NodeId recipient{}, original{}, about{};
    ContentType type = ContentType::kData;
    Bytes content;
    std::uint32_t followed = 0, attempts = 0, fetch_tries = 0;
    std::uint64_t created_at = 0, next_at = 0;
    std::optional<RelayAddress> fetch_relay;  // in memory only
    std::vector<SentAttempt> sent;
    std::string result;
  };
  enum class Phase : std::uint8_t { kIdle, kRequested, kRetrieveSent, kRetrieving };
  struct LinkState {
    bool connected = false;
    std::uint64_t connected_at = 0;
    // Retrieval connections.
    Phase phase = Phase::kIdle;
    std::uint32_t expected_batch = 0;
    std::uint32_t received = 0;     // Sealed Messages of the current batch
    bool peer_limited = false;      // one of them was rejected only by the step-11 limit
    std::optional<std::uint64_t> completed_at;  // batch 0 processed
  };
  struct StagedList {
    RelayList relays;
    std::uint64_t staged_at = 0;
  };
  struct RetrievalRetry {
    std::uint32_t failures = 0;
    std::uint64_t retry_at = 0;
  };

  explicit Agent(AgentOptions opts) : opts_(std::move(opts)) {}
  Node::Options nodeOptions() const;
  std::uint64_t now() const { return opts_.clock(); }
  void event(AgentEvent::Level l, std::string text) { events_.push_back({l, std::move(text)}); }
  std::uint64_t newId() { return next_id_++; }
  void enqueue(const LinkId& link, bool datagram, Bytes frame, bool durable, std::string what,
               std::optional<NodeId> publish_of = std::nullopt);
  static LinkId general(const RelayAddress& a) { return LinkId{a, std::nullopt}; }

  // ---- relays
  void stageRelayList(const NodeId& key, const RelayList& relays, const char* why);
  void commitStagedLists();
  void listChanged(const NodeId& key);
  std::vector<RelayAddress> ownPublishRelays(const NodeId& key) const;  // tcp, list and staged list
  // The relay through which `n` (suite s) is reached: the recorded one if
  // it is still a tcp address of its list, otherwise the first tcp address.
  std::optional<RelayAddress> relayFor(Suite s, const NodeId& n) const;
  // The relay did not answer: the next tcp address of the list.
  void switchRelay(Suite s, const NodeId& n, const RelayAddress& failed);
  std::size_t heldAt(const NodeId& key, const RelayAddress& relay);
  void restock(const NodeId& key, const RelayAddress& relay, bool force);

  // ---- retrieval
  bool onRetrievalFrame(const LinkId& link, LinkState& l, ByteView msg);
  void retrievalFailed(const LinkId& link);
  std::uint64_t renewAt(const LinkId& link, const LinkState& l) const;
  bool retrieves(const NodeId& key) const;

  // Returns true if the message was a Sealed Message rejected only by the
  // step-11 limit on new peer records.
  bool processMessage(const LinkId& link, ByteView msg);
  void onAccepted(const Accepted& a, ByteView msg);
  void onRetirement(const RetirementAccepted& r);
  void onBundle(const LinkId& link, const ValidBundle& b);

  void runJobs();
  bool followOrFail(Job& j);
  void sendJob(Job& j, const ValidBundle& b, const RelayAddress& relay);
  void finish(Job& j, JobState st, std::string result);
  std::optional<NodeId> usableKey(Suite s) const;
  std::uint64_t addJob(Job j);
  void addRelayListJob(const NodeId& key, const NodeId& peer);

  void distribute(ByteView retirement_msg, const NodeId& key, bool to_relays);
  void purgePublishes(const NodeId& key);
  void publishKey(const NodeId& key, const RelayAddress& relay, std::uint32_t one_time);
  void presign(const NodeId& key);
  void replaceIfNeeded(Suite s, const NodeId& retired);
  void retiredKeyHousekeeping();
  bool noticesUnsent(const NodeId& key) const;

  AgentOptions opts_;
  std::unique_ptr<Node> node_;
  std::deque<Outgoing> queue_;
  std::map<std::uint64_t, Job> jobs_;
  std::vector<InboxItem> inbox_;
  std::map<std::pair<Suite, NodeId>, Successor> successors_;
  std::map<NodeId, bool> datagram_to_;  // one transport per recipient: true = datagrams
  std::map<NodeId, std::uint64_t> seen_data_;
  std::map<NodeId, StagedList> staged_lists_;
  std::set<NodeId> default_list_keys_;  // keys that follow default_relays
  RelayList applied_default_;           // the default list last applied
  // One-time prekeys published at each relay, by key.
  std::map<std::pair<NodeId, RelayAddress>, std::set<std::uint32_t>> otp_at_;
  // The relay used for each recipient (suite, N).
  std::map<std::pair<Suite, NodeId>, RelayAddress> relay_of_;
  // (own key, peer) to which the key's current relay list was sent.
  std::set<std::pair<NodeId, NodeId>> list_sent_;
  std::uint64_t next_id_ = 1;
  std::uint64_t last_self_check_ = 0;
  // In memory only.
  std::map<LinkId, LinkState> links_;
  std::map<std::pair<NodeId, RelayAddress>, RetrievalRetry> retry_;
  std::map<std::pair<NodeId, RelayAddress>, std::uint64_t> last_retrieved_;
  std::vector<LinkId> close_requests_;
  // Self-check Fetches of own keys at the relays where they publish, by
  // the time sent: a relay that does not answer with the current signed
  // prekey (a Publish lost on a connection that the relay closed, or
  // prekeys it deleted) gets the prekeys again.
  std::map<std::pair<NodeId, RelayAddress>, std::uint64_t> self_checks_;
  void republish(const NodeId& key, const RelayAddress& relay, const std::string& why);
  std::vector<AgentEvent> events_;
  bool dirty_ = true, presigned_dirty_ = true;
};

}  // namespace pqsm
