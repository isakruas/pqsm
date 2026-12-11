// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/config.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <set>

namespace pqsm::config {

namespace {

std::string trim(std::string_view s) {
  std::size_t b = 0, e = s.size();
  while (b < e && (s[b] == ' ' || s[b] == '\t')) ++b;
  while (e > b && (s[e - 1] == ' ' || s[e - 1] == '\t')) --e;
  return std::string(s.substr(b, e - b));
}

bool keyChar(char c) { return (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '.'; }

[[noreturn]] void bad(const std::string& what) { throw ConfigError(what); }


// Applies typed setters to entries; rejects unknown and repeated keys.
class Applier {
 public:
  using Setter = std::function<void(const std::string&)>;
  void scalar(const std::string& key, Setter s) { scalars_[key] = std::move(s); }
  void list(const std::string& key, Setter s) { lists_[key] = std::move(s); }
  void apply(const std::vector<Entry>& entries) {
    std::set<std::string> seen;
    for (const Entry& e : entries) {
      try {
        if (auto it = scalars_.find(e.key); it != scalars_.end()) {
          if (!seen.insert(e.key).second) bad("'" + e.key + "' is given more than once");
          it->second(e.value);
        } else if (auto lt = lists_.find(e.key); lt != lists_.end()) {
          lt->second(e.value);
        } else {
          bad("unknown key '" + e.key + "'");
        }
      } catch (const ConfigError& err) {
        throw ConfigError("line " + std::to_string(e.line) + ": " + err.what());
      } catch (const std::invalid_argument& err) {
        throw ConfigError("line " + std::to_string(e.line) + ": " + err.what());
      }
    }
  }

 private:
  std::map<std::string, Setter> scalars_, lists_;
};

std::string pathValue(const std::string& v) {
  if (v.empty()) bad("empty path");
  return v;
}

}  // namespace

std::vector<Entry> parseLines(std::string_view text) {
  if (text.size() > (1u << 20)) bad("configuration file larger than 1 MiB");
  std::vector<Entry> out;
  int line = 0;
  std::size_t pos = 0;
  while (pos <= text.size()) {
    std::size_t nl = text.find('\n', pos);
    if (nl == std::string_view::npos) nl = text.size();
    std::string_view raw = text.substr(pos, nl - pos);
    pos = nl + 1;
    ++line;
    if (!raw.empty() && raw.back() == '\r') raw.remove_suffix(1);
    auto err = [&](const std::string& m) { throw ConfigError("line " + std::to_string(line) + ": " + m); };
    if (raw.size() > 4096) err("line longer than 4096 bytes");
    for (char c : raw)
      if ((static_cast<unsigned char>(c) < 0x20 && c != '\t') || c == 0x7f) err("control character");
    std::string l = trim(raw);
    if (l.empty() || l[0] == '#') {
      if (nl == text.size()) break;
      continue;
    }
    const std::size_t eq = l.find('=');
    if (eq == std::string::npos) err("expected 'key = value'");
    std::string key = trim(std::string_view(l).substr(0, eq));
    std::string value = trim(std::string_view(l).substr(eq + 1));
    if (key.empty()) err("empty key");
    for (char c : key)
      if (!keyChar(c)) err("invalid character in key '" + key + "'");
    if (value.empty()) err("empty value for '" + key + "'");
    out.push_back({key, value, line});
    if (nl == text.size()) break;
  }
  return out;
}

std::uint64_t parseUint(const std::string& v, std::uint64_t max) {
  if (v.empty() || v.size() > 20) bad("invalid number '" + v + "'");
  std::uint64_t n = 0;
  for (char c : v) {
    if (c < '0' || c > '9') bad("invalid number '" + v + "'");
    const std::uint64_t d = static_cast<std::uint64_t>(c - '0');
    if (n > (UINT64_MAX - d) / 10) bad("number too large '" + v + "'");
    n = n * 10 + d;
  }
  if (n > max) bad("value " + v + " is larger than " + std::to_string(max));
  return n;
}

namespace {
std::uint64_t withUnit(const std::string& v, const std::map<char, std::uint64_t>& units, std::uint64_t max) {
  if (v.empty()) bad("empty value");
  std::uint64_t mul = 1;
  std::string num = v;
  if (auto it = units.find(v.back()); it != units.end()) {
    mul = it->second;
    num.pop_back();
  }
  const std::uint64_t n = parseUint(num, max);
  if (n != 0 && mul > max / n) bad("value '" + v + "' too large");
  return n * mul;
}
}  // namespace

std::uint64_t parseDuration(const std::string& v) {
  return withUnit(v, {{'s', 1}, {'m', 60}, {'h', 3600}, {'d', 86400}}, 100ull * 365 * 86400);
}
std::uint64_t parseSize(const std::string& v) {
  return withUnit(v, {{'K', 1ull << 10}, {'M', 1ull << 20}, {'G', 1ull << 30}}, 1ull << 50);
}
bool parseBool(const std::string& v) {
  if (v == "yes" || v == "true" || v == "on") return true;
  if (v == "no" || v == "false" || v == "off") return false;
  bad("expected yes or no, got '" + v + "'");
}

std::pair<std::string, std::uint16_t> parseHostPort(const std::string& v) {
  std::string host, port;
  if (!v.empty() && v[0] == '[') {
    const std::size_t close = v.find(']');
    if (close == std::string::npos || close + 1 >= v.size() || v[close + 1] != ':') bad("expected [address]:port, got '" + v + "'");
    host = v.substr(1, close - 1);
    port = v.substr(close + 2);
  } else {
    const std::size_t colon = v.rfind(':');
    if (colon == std::string::npos || v.find(':') != colon) bad("expected host:port, got '" + v + "'");
    host = v.substr(0, colon);
    port = v.substr(colon + 1);
  }
  if (host.empty()) bad("empty host in '" + v + "'");
  for (char c : host)
    if (c == ' ' || c == '/' || c == '\\') bad("invalid host '" + host + "'");
  return {host, static_cast<std::uint16_t>(parseUint(port, 65535))};
}

std::vector<Suite> parseSuites(const std::string& v) {
  std::vector<Suite> out;
  std::string cur;
  auto flush = [&] {
    std::string t = trim(cur);
    cur.clear();
    if (t.rfind("0x", 0) == 0) t = t.substr(2);
    while (t.size() > 1 && t[0] == '0') t = t.substr(1);
    const std::uint64_t n = parseUint(t, 255);
    if (!suiteParams(static_cast<std::uint8_t>(n))) bad("unknown suite " + std::to_string(n));
    const Suite s = static_cast<Suite>(n);
    for (Suite x : out)
      if (x == s) bad("suite listed twice");
    out.push_back(s);
  };
  for (char c : v) {
    if (c == ',') flush();
    else cur.push_back(c);
  }
  flush();
  std::sort(out.begin(), out.end());
  return out;
}

NodeId parseNodeId(const std::string& h) {
  if (h.size() != 64) bad("a Node Identifier is 64 hexadecimal digits");
  Bytes b;
  try {
    b = fromHex(h);
  } catch (const std::invalid_argument&) {
    bad("invalid hexadecimal Node Identifier");
  }
  NodeId n;
  std::copy(b.begin(), b.end(), n.begin());
  if (n == kZeroId) bad("ZERO_ID is not a Node Identifier");
  return n;
}

RelayAddress parseRelayAddress(const std::string& v) {
  try {
    return parseRelayAddressText(v);
  } catch (const std::invalid_argument& e) {
    bad(std::string("relay address '") + v + "': " + e.what() + " (expected tcp:HOST:PORT or udp:HOST:PORT)");
  }
}

NodeConfig parseNodeConfig(std::string_view text) {
  NodeConfig c;
  AgentOptions& a = c.agent;
  Applier ap;
  ap.scalar("state_dir", [&](const std::string& v) { c.state_dir = pathValue(v); });
  ap.scalar("presigned_dir", [&](const std::string& v) { c.presigned_dir = pathValue(v); });
  ap.scalar("passphrase_file", [&](const std::string& v) { c.passphrase_file = pathValue(v); });
  ap.scalar("log_file", [&](const std::string& v) { c.log_file = pathValue(v); });
  ap.scalar("log_level", [&](const std::string& v) {
    if (v != "debug" && v != "info" && v != "warn" && v != "error") bad("log_level is debug, info, warn or error");
    c.log_level = v;
  });
  ap.scalar("kdf_log2_n", [&](const std::string& v) {
    c.kdf_log2_n = static_cast<unsigned>(parseUint(v, 24));
    if (c.kdf_log2_n < 10) bad("kdf_log2_n must be 10..24");
  });
  ap.list("relay", [&](const std::string& v) {
    RelayAddress r = parseRelayAddress(v);
    if (std::find(a.default_relays.begin(), a.default_relays.end(), r) != a.default_relays.end())
      bad("relay " + v + " listed twice");
    if (a.default_relays.size() >= kMaxRelays) bad("at most 16 relays");
    a.default_relays.push_back(std::move(r));
  });
  ap.scalar("suites", [&](const std::string& v) { a.suites = parseSuites(v); });
  ap.scalar("transport", [&](const std::string& v) {
    if (v != "tcp" && v != "udp") bad("transport is tcp or udp");
    a.use_datagrams = v == "udp";
  });
  ap.scalar("max_datagram", [&](const std::string& v) { a.max_datagram = parseSize(v); });
  ap.scalar("max_message_size", [&](const std::string& v) { a.max_message_size = parseSize(v); });
  ap.scalar("signed_prekey_interval", [&](const std::string& v) { a.signed_prekey_interval = parseDuration(v); });
  ap.scalar("signed_prekey_lifetime", [&](const std::string& v) { a.signed_prekey_lifetime = parseDuration(v); });
  ap.scalar("one_time_prekeys", [&](const std::string& v) { a.one_time_prekeys = static_cast<std::uint32_t>(parseUint(v, 100000)); });
  ap.scalar("one_time_prekeys_low", [&](const std::string& v) { a.one_time_prekeys_low = static_cast<std::uint32_t>(parseUint(v, 100000)); });
  ap.scalar("one_time_prekey_lifetime", [&](const std::string& v) { a.one_time_prekey_lifetime = parseDuration(v); });
  ap.scalar("rotation_interval", [&](const std::string& v) { a.rotation_interval = parseDuration(v); });
  ap.scalar("rotation_to_relays", [&](const std::string& v) { a.rotation_to_relays = parseBool(v); });
  ap.scalar("presign_revocation", [&](const std::string& v) { a.presign_revocation = parseBool(v); });
  ap.scalar("replace_retired_keys", [&](const std::string& v) { a.replace_retired_keys = parseBool(v); });
  ap.scalar("retired_key_grace", [&](const std::string& v) { a.retired_key_grace = parseDuration(v); });
  ap.scalar("follow_successors", [&](const std::string& v) { a.follow_successors = parseBool(v); });
  ap.scalar("max_rotations_followed", [&](const std::string& v) { a.max_rotations_followed = static_cast<std::uint32_t>(parseUint(v, 64)); });
  ap.scalar("acknowledge_data", [&](const std::string& v) { a.acknowledge_data = parseBool(v); });
  ap.scalar("reliable_delivery", [&](const std::string& v) { a.reliable_delivery = parseBool(v); });
  ap.scalar("resend_interval", [&](const std::string& v) { a.resend_interval = parseDuration(v); });
  ap.scalar("max_send_attempts", [&](const std::string& v) { a.max_send_attempts = static_cast<std::uint32_t>(parseUint(v, 1000)); });
  ap.scalar("answer_data_requests", [&](const std::string& v) { a.answer_data_requests = parseBool(v); });
  ap.scalar("dedup_window", [&](const std::string& v) { a.dedup_window = parseDuration(v); });
  ap.scalar("fetch_timeout", [&](const std::string& v) { a.fetch_timeout = parseDuration(v); });
  ap.scalar("self_check_interval", [&](const std::string& v) { a.self_check_interval = parseDuration(v); });
  ap.scalar("retrieval_interval", [&](const std::string& v) { a.retrieval_interval = parseDuration(v); });
  ap.scalar("max_new_peers", [&](const std::string& v) { a.max_new_peers = parseUint(v, 1u << 30); });
  ap.scalar("new_peer_window", [&](const std::string& v) { a.new_peer_window = parseDuration(v); });
  ap.apply(parseLines(text));
  if (c.state_dir.empty()) bad("state_dir is required");
  if (c.presigned_dir.empty()) c.presigned_dir = c.state_dir + "/presigned";
  try {
    a.validate();
  } catch (const std::invalid_argument& e) {
    bad(e.what());
  }
  return c;
}

RelayDaemonConfig parseRelayConfig(std::string_view text) {
  RelayDaemonConfig c;
  RelayLimits& L = c.relay.limits;
  // Defaults of the daemon (the library default is unlimited).
  L.source_messages_per_minute = 6000;
  L.source_bytes_per_minute = 256ull << 20;
  L.node_publish_per_minute = 60;
  L.node_fetch_per_minute = 600;
  L.node_sealed_per_minute = 6000;
  L.node_max_one_time_prekeys = 2000;
  L.node_max_messages = 10000;
  L.node_max_message_bytes = 256ull << 20;
  L.source_max_nodes = 1000;
  L.source_max_message_bytes = 1ull << 30;
  L.total_max_message_bytes = 8ull << 30;
  L.source_challenges_per_minute = 600;
  Applier ap;
  ap.scalar("state_dir", [&](const std::string& v) { c.state_dir = pathValue(v); });
  ap.scalar("log_file", [&](const std::string& v) { c.log_file = pathValue(v); });
  ap.scalar("log_level", [&](const std::string& v) {
    if (v != "debug" && v != "info" && v != "warn" && v != "error") bad("log_level is debug, info, warn or error");
    c.log_level = v;
  });
  ap.list("listen_tcp", [&](const std::string& v) {
    (void)parseHostPort(v);
    c.listen_tcp.push_back(v);
  });
  ap.list("listen_udp", [&](const std::string& v) {
    (void)parseHostPort(v);
    c.listen_udp.push_back(v);
  });
  ap.scalar("suites", [&](const std::string& v) { c.suites = parseSuites(v); });
  ap.scalar("max_message_size", [&](const std::string& v) {
    c.max_message_size = parseSize(v);
    if (c.max_message_size < 65535 + 8 || c.max_message_size > (1u << 30))
      bad("max_message_size must be 65543 (body_length 65535) to 1G");
  });
  ap.scalar("max_connections", [&](const std::string& v) { c.max_connections = parseUint(v, 1u << 20); });
  ap.scalar("max_output_buffer", [&](const std::string& v) { c.max_output_buffer = parseSize(v); });
  ap.scalar("idle_timeout", [&](const std::string& v) { c.idle_timeout = parseDuration(v); });
  ap.list("address", [&](const std::string& v) {
    RelayAddress r = parseRelayAddress(v);
    if (std::find(c.relay.addresses.begin(), c.relay.addresses.end(), r) != c.relay.addresses.end())
      bad("address " + v + " listed twice");
    c.relay.addresses.push_back(std::move(r));
  });
  ap.scalar("mail_max_age", [&](const std::string& v) { c.relay.mail_max_age = parseDuration(v); });
  auto lim = [&](const char* key, std::uint64_t& field, bool size) {
    ap.scalar(std::string("limit.") + key, [&field, size](const std::string& v) { field = size ? parseSize(v) : parseUint(v, 1ull << 40); });
  };
  lim("source_messages_per_minute", L.source_messages_per_minute, false);
  lim("source_bytes_per_minute", L.source_bytes_per_minute, true);
  lim("node_publish_per_minute", L.node_publish_per_minute, false);
  lim("node_fetch_per_minute", L.node_fetch_per_minute, false);
  lim("node_sealed_per_minute", L.node_sealed_per_minute, false);
  lim("node_max_one_time_prekeys", L.node_max_one_time_prekeys, false);
  lim("node_max_messages", L.node_max_messages, false);
  lim("node_max_message_bytes", L.node_max_message_bytes, true);
  lim("source_max_nodes", L.source_max_nodes, false);
  lim("source_max_message_bytes", L.source_max_message_bytes, true);
  lim("total_max_message_bytes", L.total_max_message_bytes, true);
  lim("source_challenges_per_minute", L.source_challenges_per_minute, false);
  ap.apply(parseLines(text));
  if (c.state_dir.empty()) bad("state_dir is required");
  if (c.listen_tcp.empty()) bad("at least one listen_tcp address is required");
  return c;
}

}  // namespace pqsm::config
