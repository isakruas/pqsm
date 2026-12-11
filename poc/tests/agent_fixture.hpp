// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// In-process network of Agents and Relays, with an injected clock: the pump
// plays the daemons' event loop (connections that the Agents want, their
// messages to the relays, the relays' answers and retrieval batches back),
// without sockets. Every relay has the addresses tcp:HOST:7000 and
// udp:HOST:7001.
#pragma once

#include <map>
#include <memory>

#include "fixture.hpp"
#include "pqsm/agent.hpp"

namespace fx {

struct AgentNet {
  std::shared_ptr<std::uint64_t> now = std::make_shared<std::uint64_t>(vectors::kNow);
  RelayOptions relay_opts;  // limits of relays added later
  std::map<std::string, std::unique_ptr<Relay>> relays;  // by host
  Relay& relay = addRelay("relay.test");
  // Give agents created later the udp address of relay.test in their list.
  bool udp = false;
  // Exchange Contacts between agents automatically (as their applications
  // would over an authenticated channel), when the receiver has no relay
  // list for the other's key yet.
  bool auto_contacts = true;

  struct Peer {
    AgentOptions opts;
    std::unique_ptr<Agent> agent;
    std::map<LinkId, RelaySession> links;  // open connections
    bool online = false;
    std::vector<std::string> log;
  };
  std::map<std::string, Peer> peers;
  // Every Sealed Message the relays received (for tests that replay them).
  std::vector<Bytes> sealed_seen;
  // Connections that a test refuses to a peer (the relay "does not answer").
  std::map<std::string, std::set<RelayAddress>> down;

  Clock clock() { return [n = now] { return *n; }; }

  static RelayAddress tcp(const std::string& host) { return RelayAddress{kRelayTransportTcp, 7000, host}; }
  static RelayAddress udpAddr(const std::string& host) { return RelayAddress{kRelayTransportUdp, 7001, host}; }

  Relay& addRelay(const std::string& host) {
    RelayOptions o = relay_opts;
    o.addresses = {tcp(host), udpAddr(host)};
    auto r = std::make_unique<Relay>(clock(), SuiteSet::all(), o);
    Relay& ref = *r;
    relays[host] = std::move(r);
    return ref;
  }
  Relay* relayAt(const RelayAddress& a) {
    auto it = relays.find(a.host);
    if (it == relays.end()) return nullptr;
    const RelayList& own = it->second->options().addresses;
    return std::find(own.begin(), own.end(), a) == own.end() ? nullptr : it->second.get();
  }

  AgentOptions defaults(const std::string& name, bool deterministic = true) {
    AgentOptions o;
    o.suites = {Suite::kEd25519_XWing};
    o.clock = clock();
    if (deterministic) o.test_seed = [name](const std::string& l, std::size_t k) { return vectors::testSeed(name, l, k); };
    o.one_time_prekeys = 10;
    o.one_time_prekeys_low = 3;
    o.resend_interval = 60;
    o.fetch_timeout = 10;
    o.default_relays = {tcp("relay.test")};
    if (udp) o.default_relays.push_back(udpAddr("relay.test"));
    return o;
  }

  Agent& add(const std::string& name, std::function<void(AgentOptions&)> tweak = {}) {
    Peer& p = peers[name];
    p.opts = defaults(name);
    if (tweak) tweak(p.opts);
    p.agent = Agent::create(p.opts);
    return *p.agent;
  }
  Agent& operator[](const std::string& name) { return *peers.at(name).agent; }
  NodeId id(const std::string& name, Suite s = Suite::kEd25519_XWing) {
    for (const NodeId& k : peers.at(name).agent->node().ownNodeIds(s))
      if (peers.at(name).agent->node().keyUsable(k)) return k;
    throw std::runtime_error("no usable key");
  }
  // The Contact of a peer's usable key of suite s.
  Contact contact(const std::string& name, Suite s = Suite::kEd25519_XWing) {
    auto c = peers.at(name).agent->contact(id(name, s));
    if (!c) throw std::runtime_error("no Contact yet");
    return *c;
  }

  void connect(const std::string& name) {
    peers.at(name).online = true;
    pump();
  }
  void closeLink(Peer& p, const LinkId& l) {
    if (p.links.erase(l)) p.agent->onDisconnected(l);
  }
  void disconnect(const std::string& name) {
    Peer& p = peers.at(name);
    p.online = false;
    std::vector<LinkId> open;
    for (const auto& [l, s] : p.links) open.push_back(l);
    for (const LinkId& l : open) closeLink(p, l);
  }
  // The daemon's restart: state and pre-signed Revocations out, a new Agent in.
  void restart(const std::string& name) {
    Peer& p = peers.at(name);
    const bool was = p.online;
    disconnect(name);
    SecretBytes st = p.agent->exportState();
    SecretBytes pre = p.agent->exportPresigned();
    p.agent = Agent::load(st.view(), pre.view(), p.opts);
    p.agent->applyDefaultRelays();
    // A canonical encoding: a reloaded state reloads to the same bytes
    // (the first load may differ: Fetches do not survive a restart).
    SecretBytes once = p.agent->exportState();
    SecretBytes twice = Agent::load(once.view(), pre.view(), p.opts)->exportState();
    CHECK(once.size() == twice.size() && std::equal(once.data(), once.data() + once.size(), twice.data()));
    if (was) connect(name);
  }

  // Delivers a message from a relay on an open connection; closes it if the
  // agent asks to.
  void toAgent(Peer& p, const LinkId& l, ByteView m) {
    if (!p.links.count(l)) return;
    if (!p.agent->onFrame(l, m)) closeLink(p, l);
  }
  // Later batches of connections retrieving for N at relay r.
  void pollRetrievals(Relay& r, const NodeId& n) {
    for (auto& [name, q] : peers)
      for (auto& [l, s] : std::map<LinkId, RelaySession>(q.links)) {
        (void)s;
        if (!q.links.count(l) || relayAt(l.addr) != &r) continue;
        RelaySession& sess = q.links.at(l);
        if (!sess.retrieving || sess.node_id != n) continue;
        for (const Bytes& f : r.pollRetrieval(sess)) toAgent(q, l, f);
      }
  }

  void autoContacts() {
    if (!auto_contacts) return;
    for (auto& [a, pa] : peers)
      for (auto& [b, pb] : peers) {
        if (a == b) continue;
        for (Suite s : pa.opts.suites)
          for (const NodeId& k : pa.agent->node().ownNodeIds(s)) {
            auto c = pa.agent->contact(k);
            if (!c || !pb.agent->node().supports(s) || pb.agent->node().peerRelays(s, k)) continue;
            pb.agent->addContact(*c);
          }
      }
  }

  // Moves messages until nothing is left to move.
  void pump(int max_rounds = 200) {
    for (int round = 0; round < max_rounds; ++round) {
      bool moved = false;
      autoContacts();
      for (auto& [name, p] : peers) {
        for (const AgentEvent& e : p.agent->takeEvents()) p.log.push_back(e.text);
        if (!p.online) continue;
        for (const LinkId& l : p.agent->takeCloseRequests()) {
          closeLink(p, l);
          moved = true;
        }
        for (const LinkId& l : p.agent->wantedLinks()) {
          if (p.links.count(l)) continue;
          if (!relayAt(l.addr) || down[name].count(l.addr)) {
            p.agent->onConnectFailed(l);
            continue;
          }
          RelaySession s;
          s.source = name;
          p.links.emplace(l, std::move(s));
          p.agent->onConnected(l);
          moved = true;
        }
        std::vector<Outgoing> out(p.agent->outgoing().begin(), p.agent->outgoing().end());
        for (const Outgoing& o : out) {
          Relay* r = relayAt(o.link.addr);
          if (o.datagram) {
            moved = true;
            p.agent->sent(o.id);
            if (o.frame.size() > 1 && o.frame[1] == 0x01) sealed_seen.push_back(o.frame);
            if (r) {
              Relay::Result res = r->handle(o.frame, Transport::kDatagram, name);
              if (res.stored_for) pollRetrievals(*r, *res.stored_for);
            }
            continue;
          }
          if (!p.links.count(o.link) || !r) continue;
          moved = true;
          p.agent->sent(o.id);
          if (Relay::isRetrievalMessage(o.frame)) {
            Relay::RetrievalOutput ro = r->handleRetrieval(p.links.at(o.link), o.frame);
            for (const Bytes& f : ro.frames) toAgent(p, o.link, f);
            if (ro.close) closeLink(p, o.link);
            continue;
          }
          if (o.frame.size() > 1 && o.frame[1] == 0x01) sealed_seen.push_back(o.frame);
          Relay::Result res = r->handle(o.frame, Transport::kStream, name);
          if (res.reply) toAgent(p, o.link, *res.reply);
          for (const Bytes& m : res.retirement) toAgent(p, o.link, m);
          if (res.stored_for) pollRetrievals(*r, *res.stored_for);
        }
      }
      if (!moved) return;
    }
  }
  // Moves the clock, runs every Agent's timers, pumps.
  void advance(std::uint64_t seconds) {
    *now += seconds;
    for (auto& [name, r] : relays) r->tick();
    for (auto& [name, p] : peers) p.agent->tick();
    pump();
  }
  // Runs timers until `until` (in steps of `step` seconds).
  void runFor(std::uint64_t seconds, std::uint64_t step) {
    for (std::uint64_t t = 0; t < seconds; t += step) advance(step);
  }
  bool logged(const std::string& name, const std::string& text) {
    for (const std::string& l : peers.at(name).log)
      if (l.find(text) != std::string::npos) return true;
    return false;
  }
};

inline std::string text(const Bytes& b) { return std::string(b.begin(), b.end()); }
inline Bytes bytesOf(const std::string& s) { return Bytes(s.begin(), s.end()); }

}  // namespace fx
