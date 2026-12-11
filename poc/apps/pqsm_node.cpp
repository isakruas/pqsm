// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// pqsm-node: the PQSM node daemon and its command line (README "pqsm-node").
//
//   pqsm-node [-c CONFIG] init [--kdf-log2n N]
//   pqsm-node [-c CONFIG] run [--ready-file FILE]
//   pqsm-node [-c CONFIG] <command> ...      (talks to the running daemon,
//                                             or works on the stored state
//                                             when no daemon runs)
#include <algorithm>
#include <chrono>
#include <deque>
#include <filesystem>
#include <map>
#include <memory>
#include <set>
#include <thread>

#include "daemon_util.hpp"
#include "pqsm/agent.hpp"
#include "pqsm/config.hpp"
#include "pqsm/crypto.hpp"
#include "pqsm/net.hpp"
#include "pqsm/os.hpp"
#include "pqsm/storage.hpp"

using namespace pqsm;
namespace st = pqsm::storage;

namespace {

constexpr const char* kUsage =
    "usage: pqsm-node [-c CONFIG] COMMAND [ARGS]\n"
    "\n"
    "  init [--kdf-log2n N]          create the node state (asks for a passphrase)\n"
    "  run [--ready-file FILE]       run the daemon\n"
    "  id                            show own Node Identifiers and their status\n"
    "  status                        keys, relays, jobs\n"
    "  peers                         peers and their retirement status\n"
    "  relays                        relay lists of own keys, retrieval, relay table of peers\n"
    "  set-relays NODEID ADDR...     set the relay list of an own key (tcp:HOST:PORT, udp:HOST:PORT)\n"
    "  set-relays NODEID default     let the key follow the `relay` lines of the configuration\n"
    "  contact [NODEID]              print the Contact (pqsm1:...) of own usable keys\n"
    "  add-contact pqsm1:...         record the relay list of a peer's Contact\n"
    "  publish                       publish prekeys of every usable key at every relay of its list\n"
    "  send NODEID [FILE|-] [--suite N] [--wait SECONDS]\n"
    "                                send a file (or standard input) as Data\n"
    "  offer FILE                    offer a file for Data Requests; prints its data_id\n"
    "  request NODEID DATA_ID [--suite N] [--wait SECONDS]\n"
    "  receive [--dir DIR] [--wait SECONDS]\n"
    "                                received Data: the oldest to standard output, or all into DIR\n"
    "  jobs                          outgoing jobs and their state\n"
    "  job ID\n"
    "  rotate [NODEID]               rotate a key (every usable key if none is named)\n"
    "  revoke NODEID                 revoke a key (uses the pre-signed Revocation if needed)\n"
    "  check                         fetch own Node Identifiers at the relays of each key\n"
    "\n"
    "CONFIG defaults to $PQSM_NODE_CONFIG, then ~/.config/pqsm/node.conf\n"
    "(on Windows %APPDATA%\\pqsm\\node.conf).\n";

struct UsageError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

std::string defaultConfig() {
  if (const char* e = std::getenv("PQSM_NODE_CONFIG"); e && *e) return e;
  return os::defaultNodeConfig();
}

std::string hex(const NodeId& n) { return toHex(view(n)); }

std::optional<Suite> suiteArg(const std::string& v) {
  auto s = config::parseSuites(v);
  if (s.size() != 1) throw UsageError("--suite takes one suite");
  return s[0];
}

// ---------------------------------------------------------- control frames

Bytes encodeRequest(const std::vector<std::string>& args, ByteView payload) {
  Writer w;
  w.u16(static_cast<std::uint16_t>(args.size()));
  for (const std::string& a : args) w.u32(static_cast<std::uint32_t>(a.size())).str(a);
  w.u32(static_cast<std::uint32_t>(payload.size())).raw(payload);
  return w.out;
}
std::pair<std::vector<std::string>, Bytes> decodeRequest(ByteView in) {
  Reader r(in);
  const std::uint16_t n = r.u16("argc");
  if (n == 0 || n > 64) throw DecodeError("bad argument count");
  std::vector<std::string> args;
  for (std::uint16_t i = 0; i < n; ++i) {
    const std::uint32_t len = r.u32("arg length");
    if (len > 4096) throw DecodeError("argument too long");
    ByteView v = r.take(len, "arg");
    args.emplace_back(v.begin(), v.end());
  }
  const std::uint32_t pl = r.u32("payload length");
  Bytes payload = r.bytes(pl, "payload");
  r.expectEnd("request");
  return {std::move(args), std::move(payload)};
}
Bytes encodeResponse(bool ok, const std::string& text) {
  Writer w;
  w.u8(ok ? 0 : 1).str(text);
  return w.out;
}

// --------------------------------------------------------------- the node

class NodeApp {
 public:
  NodeApp(config::NodeConfig cfg, app::Logger& log) : cfg_(std::move(cfg)), log_(log) {
    cfg_.agent.clock = clock_ = app::makeClock();
  }

  st::NodeStore::Paths paths() const { return {cfg_.state_dir, cfg_.presigned_dir}; }
  std::string inboxDir() const { return st::joinPath(cfg_.state_dir, "inbox"); }
  std::string offersDir() const { return st::joinPath(cfg_.state_dir, "offers"); }
  std::string controlPath() const { return st::joinPath(cfg_.state_dir, "control.sock"); }

  void init(unsigned log2_n) {
    SecretBytes pass = app::obtainPassphrase(cfg_.passphrase_file, true);
    store_.emplace(st::NodeStore::create(paths(), pass.view(), log2_n));
    agent_ = Agent::create(cfg_.agent);
    commit();
    st::ensurePrivateDir(inboxDir());
    st::ensurePrivateDir(offersDir());
  }

  void open() {
    SecretBytes pass = app::obtainPassphrase(cfg_.passphrase_file, false);
    store_.emplace(st::NodeStore::open(paths(), pass.view()));
    st::NodeStore::Loaded l = store_->load();
    agent_ = Agent::load(l.state.view(), l.presigned.view(), cfg_.agent);
    agent_->applyDefaultRelays();
    agent_->lookupOffer = [this](const NodeId& id) -> std::optional<Bytes> {
      return st::readPrivateFile(st::joinPath(offersDir(), hex(id)), cfg_.agent.max_message_size);
    };
    st::ensurePrivateDir(inboxDir());
    st::ensurePrivateDir(offersDir());
    commit();
  }

  // Commit before any effect of a change leaves the process.
  void commit() {
    if (agent_->presignedDirty()) {
      SecretBytes p = agent_->exportPresigned();
      store_->commitPresigned(p.view());
    }
    if (agent_->dirty() || agent_->presignedDirty()) {
      SecretBytes s = agent_->exportState();
      store_->commit(s.view());
    }
    agent_->markClean();
  }

  void logEvents() {
    for (const AgentEvent& e : agent_->takeEvents()) log_.log(static_cast<app::Logger::Level>(e.level), e.text);
  }

  // A command of the command line, on the daemon or offline.
  std::string execute(const std::vector<std::string>& a, ByteView payload, bool daemon) {
    const std::string& cmd = a.at(0);
    auto need = [&](std::size_t min, std::size_t max) {
      if (a.size() < min + 1 || a.size() > max + 1) throw UsageError("wrong number of arguments for " + cmd);
    };
    std::string out;
    if (cmd == "id") {
      need(0, 0);
      out = agent_->describeIds();
    } else if (cmd == "status") {
      need(0, 0);
      out = std::string(daemon ? "daemon running\n" : "daemon not running\n") + agent_->describeStatus();
    } else if (cmd == "peers") {
      need(0, 0);
      out = agent_->describePeers();
    } else if (cmd == "relays") {
      need(0, 0);
      out = agent_->describeRelays();
    } else if (cmd == "set-relays") {
      need(2, 1 + kMaxRelays);
      const NodeId key = config::parseNodeId(a[1]);
      if (a.size() == 3 && a[2] == "default") {
        agent_->useDefaultRelays(key);
      } else {
        RelayList list;
        for (std::size_t i = 2; i < a.size(); ++i) list.push_back(config::parseRelayAddress(a[i]));
        agent_->setRelayList(key, list);
      }
      if (auto p = agent_->stagedRelayList(key))
        out = "relay list of " + hex(key) + " staged: it takes effect once its Publish messages are sent\n";
      else
        out = "relay list of " + hex(key) + " in effect\n";
    } else if (cmd == "contact") {
      need(0, 1);
      std::vector<NodeId> keys;
      if (a.size() == 2) {
        keys.push_back(config::parseNodeId(a[1]));
      } else {
        for (Suite s : cfg_.agent.suites)
          for (const NodeId& k : agent_->node().ownNodeIds(s))
            if (agent_->node().keyUsable(k)) keys.push_back(k);
      }
      for (const NodeId& k : keys) {
        auto c = agent_->contact(k);
        if (!c)
          throw std::runtime_error("no Contact for " + hex(k) + (agent_->stagedRelayList(k)
                                                                     ? ": its relay list waits for its Publish messages (run the daemon)"
                                                                     : ": not a usable own key with a relay list"));
        out += contactText(*c) + "\n";
      }
    } else if (cmd == "add-contact") {
      need(1, 1);
      Contact c;
      try {
        c = parseContactText(a[1]);
      } catch (const DecodeError& e) {
        throw UsageError(std::string("invalid Contact: ") + e.what());
      }
      agent_->addContact(c);
      out = "Contact of " + hex(c.node_id) + " recorded\n";
    } else if (cmd == "publish") {
      need(0, 0);
      agent_->publishAll();
      out = "Publish queued for every usable key and relay\n";
    } else if (cmd == "send") {
      need(1, 3);
      std::optional<Suite> suite;
      if (a.size() >= 3) suite = suiteArg(a[2]);
      const std::uint64_t id = agent_->sendData(config::parseNodeId(a[1]), payload, std::nullopt, suite);
      const auto j = agent_->job(id);
      out = "job " + std::to_string(id) + " data_id " + hex(j->data_id) + "\n";
    } else if (cmd == "request") {
      need(2, 3);
      std::optional<Suite> suite;
      if (a.size() == 4) suite = suiteArg(a[3]);
      const std::uint64_t id = agent_->requestData(config::parseNodeId(a[1]), config::parseNodeId(a[2]), suite);
      out = "job " + std::to_string(id) + "\n";
    } else if (cmd == "offer") {
      need(0, 0);
      NodeId id{};
      randomBytes(id.data(), id.size());
      st::writeFileAtomic(offersDir(), hex(id), payload);
      out = "data_id " + hex(id) + "\n";
    } else if (cmd == "jobs") {
      need(0, 0);
      for (const JobInfo& j : agent_->jobs()) out += jobLine(j);
    } else if (cmd == "job") {
      need(1, 1);
      auto j = agent_->job(config::parseUint(a[1], UINT64_MAX));
      if (!j) throw UsageError("no job " + a[1]);
      out = jobLine(*j);
    } else if (cmd == "rotate") {
      need(0, 1);
      std::vector<NodeId> keys;
      if (a.size() == 2) {
        keys.push_back(config::parseNodeId(a[1]));
      } else {
        for (Suite s : cfg_.agent.suites)
          for (const NodeId& k : agent_->node().ownNodeIds(s))
            if (agent_->node().keyUsable(k)) keys.push_back(k);
      }
      for (const NodeId& k : keys) {
        bool own = false;
        for (Suite s : cfg_.agent.suites) own = own || agent_->node().isOwnNodeId(s, k);
        if (!own) throw UsageError("not an identity key of this node: " + hex(k));
        out += "rotated " + hex(k) + " -> " + hex(agent_->rotate(k)) + "\n";
      }
    } else if (cmd == "revoke") {
      need(1, 1);
      agent_->revoke(config::parseNodeId(a[1]));
      out = "revoked " + a[1] + "\n";
    } else if (cmd == "check") {
      need(0, 0);
      agent_->checkSelf();
      out = "self-check Fetches queued\n";
    } else {
      throw UsageError("unknown command '" + cmd + "'");
    }
    if (!daemon && !agent_->outgoing().empty() &&
        (cmd == "send" || cmd == "rotate" || cmd == "revoke" || cmd == "publish" || cmd == "request" || cmd == "set-relays"))
      out += "(queued: sent when the daemon runs)\n";
    commit();
    logEvents();
    return out;
  }

  static std::string jobLine(const JobInfo& j) {
    return "job " + std::to_string(j.id) + " " + j.kind + " " + j.state + " to " + hex(j.original) +
           (j.recipient != j.original ? " (now " + hex(j.recipient) + ")" : "") +
           (j.relay ? " via " + relayAddressText(*j.relay) : "") + " attempts " +
           std::to_string(j.attempts) + " followed " + std::to_string(j.followed) +
           (j.result.empty() ? "" : " result: " + j.result) + "\n";
  }

  int run(const std::string& ready_file);

 private:
  struct Link {
    std::unique_ptr<net::Connection> conn;
    bool up = false;
    std::chrono::steady_clock::time_point next_try{}, connect_started{}, last_activity{};
    int backoff_ms = 500;
    std::vector<std::uint64_t> inflight;  // durable frames written to the connection
  };
  struct Client {
    std::unique_ptr<net::Connection> conn;
    bool answered = false;
  };

  void manageLinks();
  void closeLink(const LinkId& id, const std::string& why, bool penalty = true);
  void pumpOutgoing();
  void deliverInbox();
  void serveClient(Client& c);

  config::NodeConfig cfg_;
  app::Logger& log_;
  Clock clock_;
  std::optional<st::NodeStore> store_;
  std::unique_ptr<Agent> agent_;
  std::map<LinkId, Link> links_;
  std::map<int, net::UdpSocket> udp_;  // by address family
  std::map<os::Socket, Client> clients_;
};

void NodeApp::closeLink(const LinkId& id, const std::string& why, bool penalty) {
  auto it = links_.find(id);
  if (it == links_.end()) return;
  Link& l = it->second;
  if (l.up) agent_->onDisconnected(id);
  else if (l.conn) agent_->onConnectFailed(id);
  if (l.conn) log_.debug(linkText(id) + ": connection closed (" + why + ")");
  l.conn.reset();
  l.up = false;
  l.inflight.clear();
  if (penalty) {
    l.next_try = std::chrono::steady_clock::now() + std::chrono::milliseconds(l.backoff_ms);
    l.backoff_ms = std::min(l.backoff_ms * 2, 60000);
  } else {
    l.next_try = std::chrono::steady_clock::now();
  }
}

void NodeApp::manageLinks() {
  const auto now = std::chrono::steady_clock::now();
  for (const LinkId& id : agent_->takeCloseRequests()) closeLink(id, "retrieving again on a new connection", false);
  const std::set<LinkId> wanted = agent_->wantedLinks();
  for (const LinkId& id : wanted) {
    Link& l = links_[id];
    if (l.conn || now < l.next_try) continue;
    try {
      net::Fd fd = net::connectNonBlocking(id.addr.host, id.addr.port);
      l.conn = std::make_unique<net::Connection>(std::move(fd), relayAddressText(id.addr), cfg_.agent.max_message_size + 4096);
      l.conn->connecting = true;
      l.connect_started = l.last_activity = now;
    } catch (const std::exception& e) {
      log_.debug(linkText(id) + ": " + e.what());
      agent_->onConnectFailed(id);
      l.next_try = now + std::chrono::milliseconds(l.backoff_ms);
      l.backoff_ms = std::min(l.backoff_ms * 2, 60000);
    }
  }
  // Connections no longer wanted: retrieval connections at once, general
  // connections after a quiet period (answers to Fetches may still come).
  std::vector<LinkId> drop;
  for (auto& [id, l] : links_) {
    if (l.conn && l.conn->connecting && now - l.connect_started > std::chrono::seconds(10)) {
      drop.push_back(id);
      continue;
    }
    if (wanted.count(id)) continue;
    if (!l.conn) {
      if (now >= l.next_try) drop.push_back(id);
      continue;
    }
    const bool quiet = l.inflight.empty() && l.conn->queuedOutput() == 0 && now - l.last_activity > std::chrono::seconds(30);
    if (id.retrieval_key || quiet) drop.push_back(id);
  }
  for (const LinkId& id : drop) {
    auto it = links_.find(id);
    if (it == links_.end()) continue;
    if (it->second.conn) closeLink(id, "no longer needed", false);
    if (!wanted.count(id)) links_.erase(id);
  }
}

void NodeApp::pumpOutgoing() {
  std::vector<Outgoing> items(agent_->outgoing().begin(), agent_->outgoing().end());
  for (const Outgoing& o : items) {
    if (o.datagram) {
      try {
        const net::SockAddr to = net::resolve(o.link.addr.host, o.link.addr.port, SOCK_DGRAM).front();
        const int fam = to.addr.ss_family;
        if (!udp_.count(fam)) udp_.emplace(fam, net::UdpSocket::forFamily(fam));
        udp_.at(fam).sendTo(o.frame, to);
        log_.debug(relayAddressText(o.link.addr) + ": datagram sent: " + o.what);
      } catch (const std::exception& e) {
        log_.warn(relayAddressText(o.link.addr) + ": datagram not sent (" + e.what() + "): " + o.what);
      }
      agent_->sent(o.id);
      continue;
    }
    auto it = links_.find(o.link);
    if (it == links_.end() || !it->second.up) continue;
    Link& l = it->second;
    if (std::find(l.inflight.begin(), l.inflight.end(), o.id) != l.inflight.end()) continue;
    l.conn->queue(o.frame);
    l.last_activity = std::chrono::steady_clock::now();
    log_.debug(linkText(o.link) + ": sent: " + o.what);
    if (o.durable) l.inflight.push_back(o.id);
    else agent_->sent(o.id);
  }
  std::vector<LinkId> failed;
  for (auto& [id, l] : links_) {
    if (!l.up) continue;
    if (!l.conn->flush()) {
      failed.push_back(id);
      continue;
    }
    if (l.conn->queuedOutput() == 0) {
      for (std::uint64_t oid : l.inflight) agent_->sent(oid);
      l.inflight.clear();
    }
  }
  for (const LinkId& id : failed) closeLink(id, "write failed");
}

void NodeApp::deliverInbox() {
  std::vector<InboxItem> items(agent_->inbox().begin(), agent_->inbox().end());
  for (const InboxItem& it : items) {
    char name[32];
    std::snprintf(name, sizeof name, "%016llx", static_cast<unsigned long long>(it.id));
    std::time_t tt = static_cast<std::time_t>(it.received_at);
    const std::tm tm = os::utcTime(tt);
    char ts[32];
    std::strftime(ts, sizeof ts, "%Y-%m-%dT%H:%M:%SZ", &tm);
    const std::string meta = "from " + hex(it.sender) + "\nto " + hex(it.receiver) + "\nsuite 0x0" +
                             std::to_string(u8(it.suite)) + "\nsequence " + std::to_string(it.sequence) +
                             "\ndata_id " + hex(it.data_id) + "\nreceived " + ts + "\nsize " +
                             std::to_string(it.payload.size()) + "\n";
    st::writeFileAtomic(inboxDir(), std::string(name) + ".data", it.payload);
    st::writeFileAtomic(inboxDir(), std::string(name) + ".meta",
                        ByteView(reinterpret_cast<const std::uint8_t*>(meta.data()), meta.size()));
    log_.info("received " + std::to_string(it.payload.size()) + " bytes from " + hex(it.sender) + " into the inbox");
    agent_->delivered(it.id);
  }
}

void NodeApp::serveClient(Client& c) {
  if (c.answered) return;
  auto frame = c.conn->next();
  if (!frame) return;
  c.answered = true;
  try {
    auto [args, payload] = decodeRequest(*frame);
    if (args[0] == "init" || args[0] == "run" || args[0] == "receive") throw UsageError("not a daemon command");
    const std::string out = execute(args, payload, true);
    c.conn->queue(encodeResponse(true, out));
  } catch (const std::exception& e) {
    commit();  // anything the failed command changed
    c.conn->queue(encodeResponse(false, e.what()));
  }
}

int NodeApp::run(const std::string& ready_file) {
  app::Signals& sig = app::Signals::install();
  open();
  net::Fd control = net::listenLocal(controlPath());
  log_.info("pqsm-node running; state " + cfg_.state_dir);
  for (Suite s : cfg_.agent.suites)
    for (const NodeId& k : agent_->node().ownNodeIds(s))
      if (agent_->node().keyUsable(k))
        log_.info("identity key " + hex(k) + " (suite 0x0" + std::to_string(u8(s)) + "), " +
                  std::to_string(agent_->node().relayList(k).size()) + " relay(s) in its list");
  if (!ready_file.empty()) {
    const std::string text = "pid " + std::to_string(os::processId()) + "\ncontrol " + controlPath() + "\n";
    std::filesystem::path p(ready_file);
    st::writeFileAtomic(p.parent_path().empty() ? "." : p.parent_path().string(), p.filename().string(),
                        ByteView(reinterpret_cast<const std::uint8_t*>(text.data()), text.size()));
  }
  const int cap_ms = app::testClock() ? 100 : 1000;
  int rc = 0;
  try {
    while (!sig.stopRequested()) {
      if (sig.takeHangup()) log_.reopen();
      if (auto d = agent_->nextDeadline(); d && clock_() >= *d) agent_->tick();
      manageLinks();
      commit();
      pumpOutgoing();
      deliverInbox();
      commit();
      logEvents();

      // Wait.
      std::vector<os::PollFd> pfds;
      std::vector<LinkId> link_names;
      for (auto& [id, l] : links_) {
        if (!l.conn) continue;
        short ev = os::kPollIn;
        if (l.conn->connecting || l.conn->queuedOutput()) ev |= os::kPollOut;
        pfds.push_back({l.conn->fd(), ev, 0});
        link_names.push_back(id);
      }
      const std::size_t ctl_index = pfds.size();
      pfds.push_back({control.get(), os::kPollIn, 0});
      std::vector<os::Socket> client_fds;
      for (auto& [fd, c] : clients_) {
        pfds.push_back({fd, static_cast<short>(os::kPollIn | (c.conn->queuedOutput() ? os::kPollOut : 0)), 0});
        client_fds.push_back(fd);
      }
      pfds.push_back({sig.fd(), os::kPollIn, 0});
      int timeout = cap_ms;
      if (auto d = agent_->nextDeadline()) {
        const std::uint64_t now = clock_();
        timeout = *d <= now ? 0 : static_cast<int>(std::min<std::uint64_t>(cap_ms, (*d - now) * 1000));
      }
      if (os::poll(pfds.data(), pfds.size(), timeout) < 0)
        throw std::runtime_error("poll failed: " + os::errorText(os::socketError()));
      sig.drain();

      for (std::size_t i = 0; i < link_names.size(); ++i) {
        if (!pfds[i].revents) continue;
        const LinkId name = link_names[i];
        auto lit = links_.find(name);
        if (lit == links_.end()) continue;
        Link& l = lit->second;
        if (!l.conn) continue;
        if (l.conn->connecting) {
          if (!(pfds[i].revents & (os::kPollOut | os::kPollErr | os::kPollHup))) continue;
          if (const int e = net::connectResult(l.conn->fd())) {
            closeLink(name, "connect failed: " + os::errorText(e));
            continue;
          }
          l.conn->connecting = false;
          l.up = true;
          l.backoff_ms = 500;
          l.last_activity = std::chrono::steady_clock::now();
          agent_->onConnected(name);
          continue;
        }
        bool open_ok = true;
        try {
          if (pfds[i].revents & (os::kPollIn | os::kPollHup | os::kPollErr)) {
            open_ok = l.conn->readSome();
            l.last_activity = std::chrono::steady_clock::now();
            while (auto m = l.conn->next()) {
              if (!agent_->onFrame(name, *m)) {
                open_ok = false;
                break;
              }
            }
          }
        } catch (const DecodeError& e) {
          log_.warn(linkText(name) + ": " + e.what());
          open_ok = false;
        }
        if (!open_ok) closeLink(name, "closed by the relay or a protocol error");
      }
      if (pfds[ctl_index].revents & os::kPollIn) {
        for (;;) {
          const os::Socket fd = os::acceptSocket(control.get(), nullptr, nullptr);
          if (fd == os::kInvalidSocket) break;
          net::Fd f(fd);
          if (!os::peerIsSameUser(fd)) {
            log_.warn("control connection from another user refused");
            continue;
          }
          Client c{std::make_unique<net::Connection>(std::move(f), "control", cfg_.agent.max_message_size + 65536), false};
          clients_.emplace(fd, std::move(c));
        }
      }
      for (std::size_t k = 0; k < client_fds.size(); ++k) {
        const os::PollFd& p = pfds[ctl_index + 1 + k];
        auto it = clients_.find(client_fds[k]);
        if (it == clients_.end()) continue;
        Client& c = it->second;
        bool keep = true;
        try {
          if (p.revents & (os::kPollIn | os::kPollHup | os::kPollErr)) {
            keep = c.conn->readSome();
            serveClient(c);
          }
        } catch (const DecodeError&) {
          keep = false;
        }
        if (!c.conn->flush()) keep = false;
        if (c.answered && c.conn->queuedOutput() == 0) keep = false;
        if (!keep) clients_.erase(it);
      }
      // Answers queued while serving are written on the next round.
      for (auto it = clients_.begin(); it != clients_.end();) {
        it->second.conn->flush();
        if (it->second.answered && it->second.conn->queuedOutput() == 0) it = clients_.erase(it);
        else ++it;
      }
    }
    log_.info("stopping");
  } catch (const st::StorageError& e) {
    log_.error(std::string("storage failure, stopping: ") + e.what());
    rc = 1;
  } catch (const std::exception& e) {
    log_.error(std::string("stopping on error: ") + e.what());
    rc = 1;
  }
  try {
    if (rc == 0) {
      commit();
      for (auto& [id, l] : links_)
        if (l.up) l.conn->flush();
    }
  } catch (const std::exception& e) {
    log_.error(std::string("final commit failed: ") + e.what());
    rc = 1;
  }
  logEvents();
  links_.clear();
  control.reset();
  os::removeLocal(controlPath());
  return rc;
}

// ---------------------------------------------------------------- client

std::optional<std::pair<bool, std::string>> callDaemon(const std::string& sock, const std::vector<std::string>& args,
                                                       ByteView payload) {
  net::Fd fd;
  try {
    fd = net::connectLocal(sock);
  } catch (const std::exception&) {
    return std::nullopt;
  }
  net::TcpStream s(std::move(fd));
  s.sendMessage(encodeRequest(args, payload));
  auto r = s.receiveMessage(600000);
  if (!r || r->empty()) throw std::runtime_error("no answer from the daemon");
  return std::make_pair((*r)[0] == 0, std::string(r->begin() + 1, r->end()));
}

Bytes readInput(const std::string& path) {
  if (path == "-") {
    Bytes b;
    std::uint8_t buf[65536];
    for (;;) {
      const std::size_t k = std::fread(buf, 1, sizeof buf, stdin);
      if (k == 0) break;
      b.insert(b.end(), buf, buf + k);
      if (b.size() > (1u << 30)) throw std::runtime_error("input too large");
    }
    return b;
  }
  std::string t = app::readTextFile(path);
  return Bytes(t.begin(), t.end());
}

// Moves received Data out of the inbox (no passphrase needed: the daemon
// writes received payloads there in the clear, README "Security notes").
int receive(const std::string& inbox, const std::string& dir, std::uint64_t wait_s) {
  const auto until = std::chrono::steady_clock::now() + std::chrono::seconds(wait_s);
  for (;;) {
    std::vector<std::string> metas;
    if (std::filesystem::exists(inbox))
      for (const std::string& n : st::listDir(inbox))
        if (n.size() == 21 && n.ends_with(".meta")) metas.push_back(n.substr(0, 16));
    std::sort(metas.begin(), metas.end());
    if (!metas.empty()) {
      if (!dir.empty()) st::ensurePrivateDir(dir);
      for (const std::string& id : metas) {
        auto meta = st::readPrivateFile(st::joinPath(inbox, id + ".meta"), 1 << 16);
        auto data = st::readPrivateFile(st::joinPath(inbox, id + ".data"), 1u << 30);
        if (!meta || !data) continue;
        std::string m(meta->begin(), meta->end());
        if (dir.empty()) {
          std::fwrite(m.data(), 1, m.size(), stderr);
          std::fwrite(data->data(), 1, data->size(), stdout);
          std::fflush(stdout);
        } else {
          const auto p = m.find("data_id ");
          std::string name = p == std::string::npos ? id : m.substr(p + 8, 64);
          if (std::filesystem::exists(st::joinPath(dir, name))) name += "-" + id;
          st::writeFileAtomic(dir, name, *data);
          st::writeFileAtomic(dir, name + ".meta", *meta);
          std::printf("%s\n", st::joinPath(dir, name).c_str());
        }
        st::removeFileDurable(inbox, id + ".meta");
        st::removeFileDurable(inbox, id + ".data");
        if (dir.empty()) return 0;
      }
      return 0;
    }
    if (std::chrono::steady_clock::now() >= until) {
      std::fprintf(stderr, "no received data\n");
      return 3;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
  }
}

int mainImpl(int argc, char** argv) {
  os::setBinaryStdio();
  std::vector<std::string> args(argv + 1, argv + argc);
  std::string cfg_path = defaultConfig();
  if (args.size() >= 2 && (args[0] == "-c" || args[0] == "--config")) {
    cfg_path = args[1];
    args.erase(args.begin(), args.begin() + 2);
  }
  if (args.empty() || args[0] == "-h" || args[0] == "--help" || args[0] == "help") {
    std::fputs(kUsage, args.empty() ? stderr : stdout);
    return args.empty() ? 2 : 0;
  }
  // Options of the command line.
  std::string ready_file, dir;
  std::optional<std::uint64_t> wait;
  std::optional<unsigned> log2n;
  std::optional<std::string> suite;
  std::vector<std::string> pos;
  for (std::size_t i = 0; i < args.size(); ++i) {
    auto value = [&]() -> std::string {
      if (i + 1 >= args.size()) throw UsageError(args[i] + " needs a value");
      return args[++i];
    };
    if (args[i] == "--ready-file") ready_file = value();
    else if (args[i] == "--dir") dir = value();
    else if (args[i] == "--wait") wait = config::parseDuration(value());
    else if (args[i] == "--kdf-log2n") log2n = static_cast<unsigned>(config::parseUint(value(), 24));
    else if (args[i] == "--suite") suite = value();
    else if (args[i].size() > 1 && args[i].rfind("--", 0) == 0) throw UsageError("unknown option " + args[i]);
    else pos.push_back(args[i]);
  }
  if (pos.empty()) throw UsageError("no command");
  const std::string cmd = pos[0];
  config::NodeConfig cfg = config::parseNodeConfig(app::readTextFile(cfg_path));
  app::Logger log;
  if (cmd == "run") log.open(cfg.log_file, app::Logger::parse(cfg.log_level));
  else log.open("", app::Logger::kWarn);

  if (cmd == "init") {
    NodeApp a(cfg, log);
    a.init(log2n.value_or(cfg.kdf_log2_n));
    std::printf("node state created in %s\n%s", cfg.state_dir.c_str(), a.execute({"id"}, {}, false).c_str());
    return 0;
  }
  if (cmd == "run") {
    if (pos.size() != 1) throw UsageError("run takes no arguments");
    NodeApp a(cfg, log);
    return a.run(ready_file);
  }
  if (cmd == "receive") {
    if (pos.size() != 1) throw UsageError("receive takes no arguments");
    return receive(st::joinPath(cfg.state_dir, "inbox"), dir, wait.value_or(0));
  }

  // Everything else: the daemon if it runs, otherwise the stored state.
  Bytes payload;
  std::vector<std::string> req = pos;
  if (cmd == "send") {
    if (pos.size() < 2 || pos.size() > 3) throw UsageError("send NODEID [FILE|-]");
    payload = readInput(pos.size() == 3 ? pos[2] : "-");
    req = {"send", pos[1]};
    if (suite) req.push_back(*suite);
  } else if (cmd == "offer") {
    if (pos.size() != 2) throw UsageError("offer FILE");
    payload = readInput(pos[1]);
    req = {"offer"};
  } else if (cmd == "request" && suite) {
    req.push_back(*suite);
  }
  const std::string sock = st::joinPath(cfg.state_dir, "control.sock");
  std::optional<std::pair<bool, std::string>> r = callDaemon(sock, req, payload);
  if (!r) {
    if (wait) throw UsageError("--wait needs the running daemon");
    NodeApp a(cfg, log);
    a.open();
    try {
      r = std::make_pair(true, a.execute(req, payload, false));
    } catch (const UsageError&) {
      throw;
    } catch (const std::exception& e) {
      r = std::make_pair(false, std::string(e.what()));
    }
  }
  if (!r->first) {
    std::fprintf(stderr, "pqsm-node: %s\n", r->second.c_str());
    return 1;
  }
  std::fputs(r->second.c_str(), stdout);
  std::fflush(stdout);
  // --wait: until the job is done or failed.
  if (wait && (cmd == "send" || cmd == "request")) {
    const std::string job = r->second.substr(4, r->second.find_first_of(" \n", 4) - 4);
    const auto until = std::chrono::steady_clock::now() + std::chrono::seconds(*wait);
    for (;;) {
      auto j = callDaemon(sock, {"job", job}, {});
      if (!j || !j->first) throw std::runtime_error("lost the daemon while waiting");
      if (j->second.find(" done ") != std::string::npos || j->second.find(" done\n") != std::string::npos) {
        std::fputs(j->second.c_str(), stdout);
        return 0;
      }
      if (j->second.find(" failed") != std::string::npos) {
        std::fputs(j->second.c_str(), stdout);
        return 1;
      }
      if (std::chrono::steady_clock::now() >= until) {
        std::fputs(j->second.c_str(), stdout);
        std::fprintf(stderr, "pqsm-node: timed out waiting for job %s\n", job.c_str());
        return 4;
      }
      std::this_thread::sleep_for(std::chrono::milliseconds(200));
    }
  }
  return 0;
}

}  // namespace

int main(int argc, char** argv) {
  try {
    return mainImpl(argc, argv);
  } catch (const UsageError& e) {
    std::fprintf(stderr, "pqsm-node: %s\n\n%s", e.what(), kUsage);
    return 2;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "pqsm-node: %s\n", e.what());
    return 1;
  }
}
