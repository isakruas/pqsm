// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// A PQSM relay ("Relay Behavior", "Retrieving Stored Messages", "Retirement
// Messages at a Relay"). Untrusted by design; it stores Prekey Records,
// answers Fetch with Bundles, stores Sealed Messages for the Node Identifier
// of their receiver until that node retrieves them over a stream connection
// (Retrieve Request, Challenge, Retrieve, Retrieval End, Retrieval Ack), and
// never forwards a message to another relay. It records the retirement
// status of Node Identifiers and stores the Retirement messages that
// justify it.
//
// Beyond the specification (README "Relay"): storage and rate limits per
// network source and per Node Identifier ("Security Considerations"), and a
// storage interface through which every state change is made durable before
// any of its effects is returned.
#pragma once

#include <deque>
#include <map>
#include <set>

#include "pqsm/node.hpp"
#include "pqsm/transport.hpp"

namespace pqsm {

// Limits that a relay grants (Security Considerations: "Relays SHOULD limit
// the storage and the rate they grant to each network source and to each
// Node Identifier"). 0 means unlimited; every limit is 0 by default in the
// library, and the pqsm-relay daemon sets the values of its configuration.
// Retirement statuses are never deleted to meet a limit, and a Retirement
// message is never refused for a storage limit.
struct RelayLimits {
  // Rate per network source: messages and bytes per minute (token buckets
  // whose capacity is one minute's worth).
  std::uint64_t source_messages_per_minute = 0;
  std::uint64_t source_bytes_per_minute = 0;
  // Rate per Node Identifier, per minute: Publish messages for N, Fetches
  // for N (each may take one of its one-time prekeys), Sealed Messages to N.
  std::uint64_t node_publish_per_minute = 0;
  std::uint64_t node_fetch_per_minute = 0;
  std::uint64_t node_sealed_per_minute = 0;
  // Storage per Node Identifier.
  std::uint64_t node_max_one_time_prekeys = 0;
  std::uint64_t node_max_messages = 0;
  std::uint64_t node_max_message_bytes = 0;
  // Storage per network source: Node Identifiers whose prekeys it made the
  // relay store, and bytes of stored Sealed Messages it sent.
  std::uint64_t source_max_nodes = 0;
  std::uint64_t source_max_message_bytes = 0;
  // Storage of Sealed Messages over all sources.
  std::uint64_t total_max_message_bytes = 0;
  // Retrieval: Challenges per minute per network source.
  std::uint64_t source_challenges_per_minute = 0;
};

// Relays reject a Sealed Message whose receiver has had no Publish with a
// valid signed prekey accepted in the last 30 days.
inline constexpr std::uint64_t kPublishValidity = 30ull * 86400;
// A Challenge is answered within 60 seconds.
inline constexpr std::uint64_t kChallengeLifetime = 60;

struct RelayOptions {
  RelayLimits limits;
  // The relay's own addresses: a Retrieve is accepted only if its `relay`
  // is one of them ("Retrieving Stored Messages", step 4). They are the
  // addresses that nodes put in their relay lists.
  RelayList addresses;
  // Stored Sealed Messages older than this are deleted (0: kept until
  // retrieved). "A relay MAY delete stored Sealed Messages that nobody
  // retrieves, under its storage limits."
  std::uint64_t mail_max_age = 0;
};

// Durable storage of a relay's state. Relay calls these synchronously,
// before it returns the effects of the change; a throwing call aborts the
// operation (the relay process must then stop: its memory is ahead of disk).
class RelayStorage {
 public:
  virtual ~RelayStorage() = default;
  virtual void putEntry(Suite s, const NodeId& n, const Bytes& ik, const std::optional<PrekeyRecord>& signed_prekey,
                        const std::string& source) = 0;
  virtual void putSeen(Suite s, const NodeId& n, const std::map<std::uint32_t, std::uint64_t>& seen) = 0;
  virtual void putOneTime(Suite s, const NodeId& n, const PrekeyRecord& r) = 0;
  virtual void eraseOneTime(Suite s, const NodeId& n, std::uint32_t prekey_id) = 0;
  virtual void eraseEntry(Suite s, const NodeId& n) = 0;
  virtual void putRetired(Suite s, const NodeId& n, const RetirementStatus& st, const std::vector<Bytes>& evidence) = 0;
  virtual void putMail(const NodeId& to, std::uint64_t id, std::uint64_t stored_at, const std::string& source,
                       ByteView msg) = 0;
  virtual void eraseMail(const NodeId& to, std::uint64_t id) = 0;
  // When the relay last accepted a Publish with a valid signed prekey for N.
  virtual void putPublished(Suite s, const NodeId& n, std::uint64_t at) = 0;
  virtual void erasePublished(Suite s, const NodeId& n) = 0;
};

// The retrieval state of one stream connection ("Retrieving Stored
// Messages"). A connection is used for one retrieval.
struct RelaySession {
  std::string source;  // network source (address), for limits
  // The last Challenge sent on this connection.
  struct LastChallenge {
    ChallengeValue value{};
    std::uint64_t sent_at = 0;
    Suite suite{};
    NodeId node_id{};   // of the Retrieve Request that it answered
    bool used = false;  // a Retrieve used it
  };
  std::optional<LastChallenge> challenge;
  // Set once a Retrieve is accepted.
  bool retrieving = false;
  Suite suite{};
  NodeId node_id{};
  std::uint32_t next_batch = 0;
  std::optional<std::uint32_t> unacked;               // the batch sent last, until its Ack
  std::map<std::uint32_t, std::vector<std::uint64_t>> batches;  // batch -> stored message ids
  std::set<std::uint64_t> sent;                       // message ids sent on this connection
};

class Relay {
 public:
  explicit Relay(Clock clock = systemNow, SuiteSet suites = SuiteSet::all(), RelayOptions opts = {})
      : clock_(std::move(clock)), suites_(suites), opts_(opts) {}

  struct Result {
    bool rejected = false;
    std::string reason;                   // for rejected or informational
    std::optional<Bytes> reply;           // Bundle in answer to a Fetch
    // A Sealed Message was stored for this Node Identifier: connections
    // retrieving for it may get a new batch (pollRetrieval).
    std::optional<NodeId> stored_for;
    std::optional<std::pair<Suite, NodeId>> published;  // node of a valid Publish
    // Answer to a Fetch for a retired Node Identifier: the Revocation if one
    // is stored, otherwise the Rotation or the two Rotations that conflict.
    std::vector<Bytes> retirement;
    // Status change made by an accepted Revocation or Rotation.
    std::optional<RetirementAccepted> retired;
  };

  // Processes one message received over `transport` from network source
  // `source`. A Fetch, a Retrieve Request or a Retrieve received over a
  // datagram transport that does not verify source addresses is rejected
  // ("Transport"): its answer would go to an unverified address. The
  // retrieval messages belong to a connection: handleRetrieval.
  Result handle(ByteView msg, Transport transport = Transport::kStream, const std::string& source = {});

  // Whether a message is one of the retrieval messages 0x07 to 0x0B (by
  // its type byte), which a server passes to handleRetrieval.
  static bool isRetrievalMessage(ByteView msg);
  struct RetrievalOutput {
    std::vector<Bytes> frames;  // to send back on the connection, in order
    bool close = false;         // close the connection (after the frames)
    std::string reason;
  };
  // A Retrieve Request, Retrieve or Retrieval Ack received on a stream
  // connection ("Retrieving Stored Messages"). A rejected Retrieve, a
  // malformed message and a message that only relays send close the
  // connection. After a Retrieval Ack, the next batch (if any) follows.
  RetrievalOutput handleRetrieval(RelaySession& session, ByteView msg);
  // The next batch for a connection that retrieves, if the previous batch
  // was acknowledged and Sealed Messages not yet sent on it are stored:
  // the messages and their Retrieval End. Empty otherwise.
  std::vector<Bytes> pollRetrieval(RelaySession& session);

  // Deletions that are due (expired Prekey Records, forgotten one-time
  // prekey_ids, old stored messages, idle rate buckets); true if any.
  bool tick();
  std::optional<std::uint64_t> nextDeadline() const;

  // The retirement status recorded for a Node Identifier (active if none).
  // A status changes only as the table "Changes of Retirement Status"
  // allows, and is never deleted.
  RetirementStatus retirementStatus(Suite s, const NodeId& id) const;
  // Signed and one-time Prekey Records stored for a node.
  std::size_t storedPrekeyRecords(Suite s, const NodeId& id) const;
  std::size_t storedOneTimePrekeys(Suite s, const NodeId& id) const;
  std::size_t storedMessages(const NodeId& id) const;
  std::uint64_t storedMessageBytes() const { return total_mail_bytes_; }
  std::size_t retirementCount() const { return retired_.size(); }
  std::size_t nodeCount() const { return store_.size(); }

  // The Sealed Messages stored for a Node Identifier, in the order received.
  std::vector<Bytes> storedMessageList(const NodeId& id) const;
  // When the relay last accepted a Publish with a valid signed prekey for N.
  std::optional<std::uint64_t> lastPublish(Suite s, const NodeId& id) const;

  void setStorage(RelayStorage* storage) { storage_ = storage; }
  const RelayOptions& options() const { return opts_; }
  void setLimits(const RelayLimits& l) { opts_.limits = l; }
  void setAddresses(RelayList a) { opts_.addresses = std::move(a); }

  // Restoring state from storage (RelayFileStore::load). Each call checks
  // that the record is consistent (Node Identifier of the key, kinds, ...)
  // and throws DecodeError otherwise.
  void restoreEntry(Suite s, const NodeId& n, Bytes ik, std::optional<PrekeyRecord> signed_prekey,
                    std::map<std::uint32_t, PrekeyRecord> one_time, std::map<std::uint32_t, std::uint64_t> seen,
                    std::string source);
  void restoreRetired(Suite s, const NodeId& n, const RetirementStatus& st, std::vector<Bytes> evidence);
  // false (and nothing restored) for a message to a revoked Node Identifier,
  // left by a crash before its deletion completed.
  bool restoreMail(const NodeId& to, std::uint64_t id, std::uint64_t stored_at, std::string source, Bytes msg);
  void restorePublished(Suite s, const NodeId& n, std::uint64_t at);

 private:
  struct Entry {
    Bytes ik;
    std::optional<PrekeyRecord> signed_prekey;
    std::map<std::uint32_t, PrekeyRecord> one_time;
    // one-time prekey_ids ever stored, with their not_after (forgotten after it)
    std::map<std::uint32_t, std::uint64_t> seen;
    std::string source;  // network source of the Publish that created the entry
  };
  struct Retired {
    RetirementStatus status;
    std::vector<Bytes> evidence;  // the Retirement messages that justify the status
  };
  struct Mail {
    std::uint64_t id = 0;
    std::uint64_t stored_at = 0;
    std::string source;
    Bytes msg;
  };
  struct Bucket {
    double tokens = 0;
    std::uint64_t last = 0;
  };
  Result onPublish(Suite s, ByteView body, const std::string& source);
  Result onFetch(Suite s, ByteView body);
  Result onSealed(Suite s, ByteView msg, const std::string& source);
  Result onRetirement(ByteView msg);
  // Token bucket of `per_minute` capacity and refill; false if `cost`
  // tokens are not available (then nothing is taken).
  bool take(std::map<std::string, Bucket>& buckets, const std::string& key, std::uint64_t per_minute, double cost);
  void eraseMail(const NodeId& to, std::size_t index);
  bool eraseMailById(const NodeId& to, std::uint64_t id);
  RetrievalOutput onRetrieveRequest(RelaySession& session, Suite s, ByteView body);
  RetrievalOutput onRetrieve(RelaySession& session, Suite s, ByteView body);
  RetrievalOutput onRetrievalAck(RelaySession& session, ByteView body);

  Clock clock_;
  SuiteSet suites_;
  RelayOptions opts_;
  RelayStorage* storage_ = nullptr;
  std::map<std::pair<Suite, NodeId>, Entry> store_;
  std::map<std::pair<Suite, NodeId>, Retired> retired_;
  std::map<std::pair<Suite, NodeId>, std::uint64_t> published_;  // last valid Publish
  std::map<NodeId, std::vector<Mail>> mailbox_;
  std::uint64_t next_mail_id_ = 1;
  std::uint64_t total_mail_bytes_ = 0;
  std::map<std::string, std::uint64_t> source_mail_bytes_;
  std::map<std::string, std::uint64_t> source_nodes_;
  std::map<std::string, Bucket> src_msgs_, src_bytes_, src_challenges_, node_publish_, node_fetch_, node_sealed_;
};

}  // namespace pqsm
