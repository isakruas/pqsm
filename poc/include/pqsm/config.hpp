// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Configuration files of pqsm-node and pqsm-relay (README "Configuration").
//
//   # comment
//   key = value
//
// Strict: an unknown key, a repeated key (other than the list keys `relay`,
// `address`, `listen_tcp` and `listen_udp`), a malformed value or line, a control
// character or a line over 4096 bytes is an error that names the line.
#pragma once

#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "pqsm/agent.hpp"
#include "pqsm/relay.hpp"

namespace pqsm::config {

struct ConfigError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

struct Entry {
  std::string key, value;
  int line = 0;
};
// Syntax only.
std::vector<Entry> parseLines(std::string_view text);

// Values. Durations: an integer with an optional unit s, m, h or d
// (seconds if none). Sizes: an integer with an optional K, M or G (powers
// of 1024). Booleans: yes/no, true/false, on/off.
std::uint64_t parseDuration(const std::string& v);
std::uint64_t parseSize(const std::string& v);
std::uint64_t parseUint(const std::string& v, std::uint64_t max);
bool parseBool(const std::string& v);
// "host:port" or "[ipv6]:port"; the port is 0..65535 (0 = any, listeners only).
std::pair<std::string, std::uint16_t> parseHostPort(const std::string& v);
std::vector<Suite> parseSuites(const std::string& v);  // "1,2" or "0x01, 0x02"
NodeId parseNodeId(const std::string& hex);            // 64 hex digits
// "tcp:HOST:PORT" or "udp:HOST:PORT" (an IPv6 host in brackets).
RelayAddress parseRelayAddress(const std::string& v);

struct NodeConfig {
  std::string state_dir;
  std::string presigned_dir;    // default <state_dir>/presigned
  std::string passphrase_file;  // passphrase or key file; else $PQSM_PASSPHRASE, else the terminal
  std::string log_file;         // default: standard error
  std::string log_level = "info";
  unsigned kdf_log2_n = 15;     // scrypt cost at init
  AgentOptions agent;           // `relay` lines: agent.default_relays
};
NodeConfig parseNodeConfig(std::string_view text);

struct RelayDaemonConfig {
  std::string state_dir;
  std::string log_file;
  std::string log_level = "info";
  std::vector<std::string> listen_tcp, listen_udp;
  // `address` lines go to relay.addresses: the relay's own addresses, as
  // nodes put them in their relay lists. Without any, the daemon uses
  // tcp:HOST:PORT and udp:HOST:PORT of its listeners (with the bound ports),
  // which requires listeners on specific hosts.
  std::vector<Suite> suites{Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing};
  RelayOptions relay;
  std::size_t max_message_size = 1u << 20;
  std::size_t max_connections = 1024;
  std::size_t max_output_buffer = 64u << 20;  // per connection; a slower reader is disconnected
  std::uint64_t idle_timeout = 3600;          // seconds without input before a connection is closed
};
RelayDaemonConfig parseRelayConfig(std::string_view text);

}  // namespace pqsm::config
