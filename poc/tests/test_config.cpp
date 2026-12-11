// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Configuration files: strict syntax and values.
#include <cstdlib>
#include <fstream>
#include <sstream>

#include "harness.hpp"
#include "pqsm/config.hpp"

using namespace pqsm;
using namespace pqsm::config;

namespace {
std::string errorOf(const std::function<void()>& f) {
  try {
    f();
  } catch (const ConfigError& e) {
    return e.what();
  }
  return "";
}
}  // namespace

TEST("config: values") {
  CHECK(parseDuration("90") == 90);
  CHECK(parseDuration("15m") == 900);
  CHECK(parseDuration("7d") == 7 * 86400);
  CHECK(parseDuration("2h") == 7200);
  CHECK_THROWS(parseDuration("-1"));
  CHECK_THROWS(parseDuration("1y"));
  CHECK_THROWS(parseDuration("d"));
  CHECK_THROWS(parseDuration("99999999999999999999999"));
  CHECK(parseSize("64K") == 65536);
  CHECK(parseSize("1M") == 1u << 20);
  CHECK_THROWS(parseSize("1.5M"));
  CHECK(parseBool("yes") && !parseBool("off"));
  CHECK_THROWS(parseBool("maybe"));
  CHECK(parseHostPort("127.0.0.1:7000") == std::make_pair(std::string("127.0.0.1"), std::uint16_t{7000}));
  CHECK(parseHostPort("[::1]:7000") == std::make_pair(std::string("::1"), std::uint16_t{7000}));
  CHECK_THROWS(parseHostPort("::1:7000"));
  CHECK_THROWS(parseHostPort("host:70000"));
  CHECK_THROWS(parseHostPort(":1"));
  CHECK(parseSuites("1, 0x02") == (std::vector<Suite>{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing}));
  CHECK_THROWS(parseSuites("3"));
  CHECK_THROWS(parseSuites("1,1"));
  CHECK_THROWS(parseNodeId(std::string(64, '0')));
  CHECK_THROWS(parseNodeId(std::string(63, 'a')));
  CHECK_THROWS(parseNodeId(std::string(64, 'g')));
  const RelayAddress r = parseRelayAddress("udp:relay.example:7001");
  CHECK(r.transport == kRelayTransportUdp && r.host == "relay.example" && r.port == 7001);
  CHECK(parseRelayAddress("tcp:[2001:db8::1]:7000").host == "2001:db8::1");
  CHECK_THROWS(parseRelayAddress("tcp:relay.example:0"));
  CHECK_THROWS(parseRelayAddress("relay.example:7000"));
  CHECK_THROWS(parseRelayAddress("sctp:relay.example:7000"));
  CHECK_THROWS(parseRelayAddress("tcp:[2001:DB8::1]:7000"));  // not the RFC 5952 text form
  CHECK_THROWS(parseRelayAddress("tcp:-bad-.example:7000"));
}

TEST("config: a node configuration") {
  const NodeConfig c = parseNodeConfig(
      "# a comment\n"
      "state_dir = /var/lib/pqsm\n"
      "\n"
      "relay = tcp:10.0.0.1:7000\n"
      "relay = tcp:[2001:db8::1]:7000\n"
      "relay = udp:[2001:db8::1]:7001\n"
      "retrieval_interval = 2h\n"
      "suites = 2\n"
      "transport = udp\n"
      "rotation_interval = 30d\n"
      "one_time_prekeys = 50\n"
      "max_new_peers = 10\n"
      "new_peer_window = 1h\r\n");
  CHECK(c.state_dir == "/var/lib/pqsm" && c.presigned_dir == "/var/lib/pqsm/presigned");
  CHECK(c.agent.default_relays.size() == 3 && c.agent.default_relays[2].host == "2001:db8::1" &&
        c.agent.default_relays[2].transport == kRelayTransportUdp && c.agent.retrieval_interval == 7200);
  CHECK(c.agent.suites == std::vector<Suite>{Suite::kMlDsa65Ed25519_XWing});
  CHECK(c.agent.use_datagrams && c.agent.rotation_interval == 30 * 86400 && c.agent.one_time_prekeys == 50);
  CHECK(c.agent.max_new_peers == 10 && c.agent.new_peer_window == 3600);
}

TEST("config: errors name the line") {
  CHECK(errorOf([] { parseNodeConfig("state_dir = /x\nbogus = 1\n"); }).find("line 2: unknown key 'bogus'") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir = /x\nstate_dir = /y\n"); }).find("line 2") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir /x\n"); }).find("line 1") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir =\n"); }).find("empty value") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("relay = tcp:h:1\n"); }).find("state_dir is required") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir = /x\nrelay = tcp:h:1\nrelay = tcp:h:1\n"); }).find("listed twice") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir = /x\nrelay = udp:h:1\n"); }).find("tcp") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir = /x\nretrieval_interval = 2d\n"); }).find("day") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("state_dir = /x\nsigned_prekey_lifetime = 30d\n"); }).find("29 days") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig(std::string("state_dir = /x\x01\n")); }).find("control character") != std::string::npos);
  CHECK(errorOf([] { parseNodeConfig("State_Dir = /x\n"); }).find("invalid character") != std::string::npos);
  CHECK(!errorOf([] { parseNodeConfig("state_dir = /x\n" + std::string(5000, '#') + "\n"); }).empty());
}

TEST("config: a relay configuration") {
  const RelayDaemonConfig c = parseRelayConfig(
      "state_dir = /var/lib/pqsm-relay\n"
      "listen_tcp = 0.0.0.0:7000\n"
      "listen_tcp = [::]:7000\n"
      "listen_udp = 0.0.0.0:7001\n"
      "limit.node_max_messages = 5\n"
      "limit.total_max_message_bytes = 1G\n"
      "address = tcp:relay.example:7000\n"
      "address = udp:relay.example:7001\n");
  CHECK(c.listen_tcp.size() == 2 && c.listen_udp.size() == 1);
  CHECK(c.relay.limits.node_max_messages == 5 && c.relay.limits.total_max_message_bytes == 1ull << 30);
  CHECK(c.relay.addresses.size() == 2 && c.relay.addresses[1] == (RelayAddress{kRelayTransportUdp, 7001, "relay.example"}));
  CHECK(c.relay.mail_max_age == 0);  // kept until retrieved
  CHECK(c.relay.limits.source_messages_per_minute > 0);  // daemon defaults
  CHECK(!errorOf([] { parseRelayConfig("state_dir = /x\n"); }).empty());
  CHECK(!errorOf([] { parseRelayConfig("state_dir = /x\nlisten_tcp = a:1\nlimit.bogus = 1\n"); }).empty());
  CHECK(!errorOf([] { parseRelayConfig("state_dir = /x\nlisten_tcp = a:1\nmax_message_size = 1K\n"); }).empty());
}

TEST("config: the example files in examples/ parse") {
  const char* dir = std::getenv("PQSM_EXAMPLES_DIR");
  CHECK(dir != nullptr);
  if (!dir) return;
  auto read = [](const std::string& p) {
    std::ifstream in(p);
    std::ostringstream o;
    o << in.rdbuf();
    return o.str();
  };
  const NodeConfig n = parseNodeConfig(read(std::string(dir) + "/pqsm-node.conf"));
  CHECK(n.agent.default_relays.size() == 2 && n.agent.rotation_interval == 90 * 86400);
  const RelayDaemonConfig r = parseRelayConfig(read(std::string(dir) + "/pqsm-relay.conf"));
  CHECK(r.listen_tcp.size() == 2 && r.relay.limits.total_max_message_bytes == 8ull << 30 && r.relay.addresses.size() == 2);
}

TEST_MAIN()
