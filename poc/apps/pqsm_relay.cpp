// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// pqsm-relay: the PQSM relay daemon (README "pqsm-relay").
//
//   pqsm-relay [-c CONFIG] run [--ready-file FILE]
//   pqsm-relay [-c CONFIG] addresses
#include <algorithm>
#include <filesystem>

#include "daemon_util.hpp"
#include "pqsm/config.hpp"
#include "pqsm/net.hpp"
#include "pqsm/os.hpp"
#include "pqsm/relay.hpp"
#include "pqsm/relay_store.hpp"

using namespace pqsm;
namespace st = pqsm::storage;

namespace {

constexpr const char* kUsage =
    "usage: pqsm-relay [-c CONFIG] COMMAND\n"
    "\n"
    "  run [--ready-file FILE]   run the relay (creates its state directory on first use)\n"
    "  addresses                 print the relay's own addresses (for the relay lists of nodes)\n"
    "\n"
    "CONFIG defaults to $PQSM_RELAY_CONFIG, then /etc/pqsm/relay.conf\n"
    "(on Windows %ProgramData%\\pqsm\\relay.conf).\n";

// The relay's own addresses: the `address` lines, or else those of its
// listeners with their bound ports (ports: tcp then udp, in listener order).
RelayList ownAddresses(const config::RelayDaemonConfig& cfg, const std::vector<std::uint16_t>& tcp_ports,
                       const std::vector<std::uint16_t>& udp_ports) {
  if (!cfg.relay.addresses.empty()) return cfg.relay.addresses;
  RelayList out;
  auto add = [&](const std::vector<std::string>& listen, const std::vector<std::uint16_t>& ports, std::uint8_t t) {
    for (std::size_t i = 0; i < listen.size(); ++i) {
      const std::string host = config::parseHostPort(listen[i]).first;
      if (host.empty() || host == "0.0.0.0" || host == "::")
        throw std::runtime_error("listener " + listen[i] +
                                 " has no specific host: give the relay's own addresses with `address` lines");
      if (auto e = hostSyntaxError(host)) throw std::runtime_error("listener host " + host + ": " + *e);
      RelayAddress a{t, i < ports.size() ? ports[i] : config::parseHostPort(listen[i]).second, host};
      if (a.port == 0) throw std::runtime_error("listener " + listen[i] + " has port 0: give `address` lines");
      if (std::find(out.begin(), out.end(), a) == out.end()) out.push_back(a);
    }
  };
  add(cfg.listen_tcp, tcp_ports, kRelayTransportTcp);
  add(cfg.listen_udp, udp_ports, kRelayTransportUdp);
  return out;
}

int run(const config::RelayDaemonConfig& cfg, const std::string& ready_file) {
  app::Logger log;
  log.open(cfg.log_file, app::Logger::parse(cfg.log_level));
  app::Signals& sig = app::Signals::install();
  const Clock clock = app::makeClock();
  RelayFileStore store(cfg.state_dir, true);
  RelayOptions ro = cfg.relay;
  SuiteSet suites;
  for (Suite s : cfg.suites) suites.add(s);
  Relay relay(clock, suites, ro);
  store.load(relay);
  relay.setStorage(&store);
  net::RelayServerOptions so;
  so.listen_tcp = cfg.listen_tcp;
  so.listen_udp = cfg.listen_udp;
  so.max_connections = cfg.max_connections;
  so.max_output_buffer = cfg.max_output_buffer;
  so.idle_timeout = cfg.idle_timeout;
  so.max_message_size = cfg.max_message_size;
  net::RelayServer server(relay, so, clock);
  server.log = [&log](const std::string& line) { log.debug(line); };
  const RelayList own = ownAddresses(cfg, server.tcpPorts(), server.udpPorts());
  relay.setAddresses(own);
  std::string addrs;
  for (const RelayAddress& a : own) addrs += " " + relayAddressText(a);
  log.info("pqsm-relay running; addresses" + addrs + "; " + std::to_string(relay.nodeCount()) + " node(s), " +
           std::to_string(relay.retirementCount()) + " retirement status(es) loaded");
  if (!ready_file.empty()) {
    std::string text = "pid " + std::to_string(os::processId()) + "\n";
    for (const RelayAddress& a : own) text += "address " + relayAddressText(a) + "\n";
    for (auto p : server.tcpPorts()) text += "tcp " + std::to_string(p) + "\n";
    for (auto p : server.udpPorts()) text += "udp " + std::to_string(p) + "\n";
    std::filesystem::path p(ready_file);
    st::writeFileAtomic(p.parent_path().empty() ? "." : p.parent_path().string(), p.filename().string(),
                        ByteView(reinterpret_cast<const std::uint8_t*>(text.data()), text.size()));
  }
  const int cap_ms = app::testClock() ? 100 : 1000;
  int rc = 0;
  try {
    while (!sig.stopRequested()) {
      if (sig.takeHangup()) log.reopen();
      int timeout = cap_ms;
      if (auto d = relay.nextDeadline()) {
        const std::uint64_t now = clock();
        if (now >= *d) {
          relay.tick();
          timeout = 0;
        } else {
          timeout = static_cast<int>(std::min<std::uint64_t>(cap_ms, (*d - now) * 1000));
        }
      }
      server.pollOnce(timeout, sig.fd());
      sig.drain();
    }
    log.info("stopping");
  } catch (const st::StorageError& e) {
    // The relay's memory is ahead of its disk: stop rather than serve it.
    log.error(std::string("storage failure, stopping: ") + e.what());
    rc = 1;
  } catch (const std::exception& e) {
    log.error(std::string("stopping on error: ") + e.what());
    rc = 1;
  }
  server.shutdown();
  return rc;
}

int mainImpl(int argc, char** argv) {
  os::setBinaryStdio();
  std::vector<std::string> args(argv + 1, argv + argc);
  std::string cfg_path;
  if (const char* e = std::getenv("PQSM_RELAY_CONFIG"); e && *e) cfg_path = e;
  else cfg_path = os::defaultRelayConfig();
  if (args.size() >= 2 && (args[0] == "-c" || args[0] == "--config")) {
    cfg_path = args[1];
    args.erase(args.begin(), args.begin() + 2);
  }
  if (args.empty() || args[0] == "-h" || args[0] == "--help" || args[0] == "help") {
    std::fputs(kUsage, args.empty() ? stderr : stdout);
    return args.empty() ? 2 : 0;
  }
  const config::RelayDaemonConfig cfg = config::parseRelayConfig(app::readTextFile(cfg_path));
  if (args[0] == "addresses" && args.size() == 1) {
    for (const RelayAddress& a : ownAddresses(cfg, {}, {})) std::printf("%s\n", relayAddressText(a).c_str());
    return 0;
  }
  if (args[0] == "run") {
    std::string ready;
    if (args.size() == 3 && args[1] == "--ready-file") ready = args[2];
    else if (args.size() != 1) {
      std::fputs(kUsage, stderr);
      return 2;
    }
    return run(cfg, ready);
  }
  std::fprintf(stderr, "pqsm-relay: unknown command '%s'\n\n%s", args[0].c_str(), kUsage);
  return 2;
}

}  // namespace

int main(int argc, char** argv) {
  try {
    return mainImpl(argc, argv);
  } catch (const std::exception& e) {
    std::fprintf(stderr, "pqsm-relay: %s\n", e.what());
    return 1;
  }
}
