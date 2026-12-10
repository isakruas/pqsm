// An ECDP relay ("Relay Behavior"). Untrusted by design; it stores Prekey
// Records, answers Fetch with Bundles and forwards Sealed Messages.
#pragma once

#include <deque>
#include <map>
#include <set>

#include "ecdp/node.hpp"

namespace ecdp {

class Relay {
 public:
  explicit Relay(Clock clock = systemNow, SuiteSet suites = SuiteSet::all()) : clock_(std::move(clock)), suites_(suites) {}

  struct Delivery {
    NodeId to{};
    Bytes msg;
  };
  struct Result {
    bool rejected = false;
    std::string reason;                   // for rejected or informational
    std::optional<Bytes> reply;           // Bundle in answer to a Fetch
    std::vector<Delivery> deliveries;     // Sealed Messages to online nodes
    std::optional<std::pair<Suite, NodeId>> published;  // node of a valid Publish
  };

  Result handle(ByteView msg);

  // Transport binding (outside the specification): marks a node online; it
  // returns the Sealed Messages stored while the node was offline.
  std::vector<Bytes> setOnline(const NodeId& id);
  void setOffline(const NodeId& id) { online_.erase(id); }

  std::size_t storedOneTimePrekeys(Suite s, const NodeId& id) const;
  std::size_t storedMessages(const NodeId& id) const;

 private:
  struct Entry {
    Bytes ik;
    std::optional<PrekeyRecord> signed_prekey;
    std::map<std::uint32_t, PrekeyRecord> one_time;
    std::set<std::uint32_t> ever_stored;  // one-time prekey_ids ever stored
  };
  Result onPublish(Suite s, ByteView body);
  Result onFetch(Suite s, ByteView body);
  Result onSealed(Suite s, ByteView msg);

  Clock clock_;
  SuiteSet suites_;
  std::map<std::pair<Suite, NodeId>, Entry> store_;
  std::set<NodeId> online_;
  std::map<NodeId, std::deque<Bytes>> mailbox_;
};

}  // namespace ecdp
