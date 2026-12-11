// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/relay_store.hpp"

#include <cstring>

#include "pqsm/crypto.hpp"
#include "pqsm/os.hpp"

namespace pqsm {

namespace {

using storage::ErrorKind;
using storage::StorageError;
using storage::joinPath;

constexpr char kRecMagic[8] = {'P', 'Q', 'S', 'M', 'R', 'R', 'E', 'C'};
constexpr std::uint16_t kRelayStoreVersion = 1;
constexpr std::size_t kMaxRecord = 16u << 20;

enum RecordType : std::uint8_t { kMeta = 1, kEntry = 2, kSeen = 3, kOneTime = 4, kRetired = 5, kMail = 6, kPublished = 7 };

std::string suiteName(Suite s) { return std::string("0") + std::to_string(u8(s)); }
std::string otpName(std::uint32_t id) {
  Writer w;
  w.u32(id);
  return "otp-" + toHex(w.out);
}
std::string mailName(std::uint64_t id) {
  Writer w;
  w.u64(id);
  return toHex(w.out);
}

// Parses "<2 hex>-<64 hex>".
std::optional<std::pair<Suite, NodeId>> parseNodeName(const std::string& name) {
  if (name.size() != 2 + 1 + 64 || name[2] != '-') return std::nullopt;
  try {
    Bytes s = fromHex(name.substr(0, 2));
    Bytes id = fromHex(name.substr(3));
    if (toHex(s) + "-" + toHex(id) != name || !suiteParams(s[0])) return std::nullopt;
    NodeId n;
    std::copy(id.begin(), id.end(), n.begin());
    return std::make_pair(static_cast<Suite>(s[0]), n);
  } catch (const std::invalid_argument&) {
    return std::nullopt;
  }
}
std::optional<Bytes> parseHexName(const std::string& name, std::size_t bytes) {
  if (name.size() != 2 * bytes) return std::nullopt;
  try {
    Bytes b = fromHex(name);
    if (toHex(b) != name) return std::nullopt;
    return b;
  } catch (const std::invalid_argument&) {
    return std::nullopt;
  }
}

[[noreturn]] void corrupted(const std::string& path, const std::string& why) {
  throw StorageError(ErrorKind::kCorrupted, path + ": " + why + " (corrupted relay state; refusing to start)");
}

void putString(Writer& w, const std::string& s) {
  if (s.size() > 0xFFFF) throw std::length_error("string too long");
  w.u16(static_cast<std::uint16_t>(s.size())).str(s);
}
std::string getString(Reader& r) {
  const std::uint16_t n = r.u16("string length");
  ByteView v = r.take(n, "string");
  return std::string(v.begin(), v.end());
}

bool exists(const std::string& path) {
  try {
    return os::pathKind(path) != os::Kind::kNone;
  } catch (const os::Error& e) {
    throw StorageError(ErrorKind::kIo, e.what());
  }
}

void removeTree(const std::string& path) {
  try {
    for (const std::string& n : storage::listDir(path)) os::removeFile(joinPath(path, n));
    os::removeDir(path);
  } catch (const os::Error& e) {
    throw StorageError(ErrorKind::kIo, e.what());
  }
}

std::string parentOf(const std::string& path) {
  auto pos = path.find_last_of("/\\");
  return pos == std::string::npos ? "." : (pos == 0 ? "/" : path.substr(0, pos));
}

}  // namespace

Bytes RelayFileStore::makeRecord(std::uint8_t type, ByteView payload) {
  Writer w;
  w.raw(ByteView(reinterpret_cast<const std::uint8_t*>(kRecMagic), 8)).u16(kRelayStoreVersion).u8(type).raw(payload);
  Bytes h = sha256(w.out);
  w.raw(h);
  return w.out;
}

Bytes RelayFileStore::parseRecord(ByteView file, std::uint8_t type) {
  if (file.size() < 8 + 2 + 1 + 32) throw DecodeError("record too short");
  if (!std::equal(file.begin(), file.begin() + 8, kRecMagic)) throw DecodeError("bad record magic");
  ByteView body = file.first(file.size() - 32);
  if (!constantTimeEqual(sha256(body), file.last(32))) throw DecodeError("record checksum mismatch");
  Reader r(body.subspan(8));
  const std::uint16_t v = r.u16("version");
  if (v != kRelayStoreVersion) throw DecodeError("unsupported relay record version " + std::to_string(v));
  if (r.u8("type") != type) throw DecodeError("record of another type");
  ByteView rest = r.take(r.remaining(), "payload");
  return Bytes(rest.begin(), rest.end());
}

RelayFileStore::RelayFileStore(const std::string& dir, bool create)
    : dir_(dir), lock_([&] {
        storage::ensurePrivateDir(dir);
        return storage::DirLock(dir);
      }()) {
  storage::removeStaleTemps(dir_);
  for (const char* sub : {"retired", "nodes", "mail", "published"}) storage::ensurePrivateDir(joinPath(dir_, sub));
  const std::string meta = joinPath(dir_, "relay.meta");
  auto file = storage::readPrivateFile(meta, 4096);
  if (!file) {
    if (!create) throw StorageError(ErrorKind::kMissing, meta + " does not exist");
    storage::writeFileAtomic(dir_, "relay.meta", makeRecord(kMeta, {}));
    return;
  }
  try {
    Bytes p = parseRecord(*file, kMeta);
    Reader r(p);
    r.expectEnd("relay.meta");
  } catch (const DecodeError& e) {
    if (std::string(e.what()).find("version") != std::string::npos)
      throw StorageError(ErrorKind::kUnsupportedVersion, meta + ": " + e.what());
    corrupted(meta, e.what());
  }
}

std::string RelayFileStore::nodeDir(Suite s, const NodeId& n) const {
  return joinPath(joinPath(dir_, "nodes"), suiteName(s) + "-" + toHex(view(n)));
}

void RelayFileStore::ensureDir(const std::string& path) {
  if (exists(path)) return;
  storage::ensurePrivateDir(path);
  storage::syncDir(parentOf(path));  // the new directory entry is durable
}

void RelayFileStore::putEntry(Suite s, const NodeId& n, const Bytes& ik, const std::optional<PrekeyRecord>& spk,
                              const std::string& source) {
  const std::string d = nodeDir(s, n);
  ensureDir(d);
  Writer w;
  w.u8(u8(s)).raw(view(n)).raw(ik).u8(spk ? 1 : 0);
  if (spk) encodePrekeyRecord(w, params(s), *spk);
  putString(w, source);
  storage::writeFileAtomic(d, "entry", makeRecord(kEntry, w.out));
}

void RelayFileStore::putSeen(Suite s, const NodeId& n, const std::map<std::uint32_t, std::uint64_t>& seen) {
  const std::string d = nodeDir(s, n);
  ensureDir(d);
  Writer w;
  w.u8(u8(s)).raw(view(n)).u32(static_cast<std::uint32_t>(seen.size()));
  for (const auto& [id, t] : seen) w.u32(id).u64(t);
  storage::writeFileAtomic(d, "seen", makeRecord(kSeen, w.out));
}

void RelayFileStore::putOneTime(Suite s, const NodeId& n, const PrekeyRecord& r) {
  const std::string d = nodeDir(s, n);
  ensureDir(d);
  Writer w;
  w.u8(u8(s)).raw(view(n));
  encodePrekeyRecord(w, params(s), r);
  storage::writeFileAtomic(d, otpName(r.prekey_id), makeRecord(kOneTime, w.out));
}

void RelayFileStore::eraseOneTime(Suite s, const NodeId& n, std::uint32_t prekey_id) {
  storage::removeFileDurable(nodeDir(s, n), otpName(prekey_id));
}

void RelayFileStore::eraseEntry(Suite s, const NodeId& n) {
  const std::string d = nodeDir(s, n);
  if (!exists(d)) return;
  removeTree(d);
  storage::syncDir(parentOf(d));
}

void RelayFileStore::putRetired(Suite s, const NodeId& n, const RetirementStatus& st, const std::vector<Bytes>& ev) {
  Writer w;
  w.u8(u8(s)).raw(view(n));
  w.u8(static_cast<std::uint8_t>(st.state)).u8(st.new_suite).raw(view(st.new_node_id)).raw(st.successor_hash);
  w.u32(static_cast<std::uint32_t>(ev.size()));
  for (const Bytes& m : ev) w.u32(static_cast<std::uint32_t>(m.size())).raw(m);
  storage::writeFileAtomic(joinPath(dir_, "retired"), suiteName(s) + "-" + toHex(view(n)), makeRecord(kRetired, w.out));
}

void RelayFileStore::putMail(const NodeId& to, std::uint64_t id, std::uint64_t stored_at, const std::string& source,
                             ByteView msg) {
  const std::string d = joinPath(joinPath(dir_, "mail"), toHex(view(to)));
  ensureDir(d);
  Writer w;
  w.raw(view(to)).u64(id).u64(stored_at);
  putString(w, source);
  w.u32(static_cast<std::uint32_t>(msg.size())).raw(msg);
  storage::writeFileAtomic(d, mailName(id), makeRecord(kMail, w.out));
}

void RelayFileStore::eraseMail(const NodeId& to, std::uint64_t id) {
  storage::removeFileDurable(joinPath(joinPath(dir_, "mail"), toHex(view(to))), mailName(id));
}

void RelayFileStore::putPublished(Suite s, const NodeId& n, std::uint64_t at) {
  Writer w;
  w.u8(u8(s)).raw(view(n)).u64(at);
  storage::writeFileAtomic(joinPath(dir_, "published"), suiteName(s) + "-" + toHex(view(n)), makeRecord(kPublished, w.out));
}

void RelayFileStore::erasePublished(Suite s, const NodeId& n) {
  storage::removeFileDurable(joinPath(dir_, "published"), suiteName(s) + "-" + toHex(view(n)));
}

// ------------------------------------------------------- record payloads

namespace {
void expectNode(Reader& r, Suite s, const NodeId& n) {
  if (r.u8("suite") != u8(s) || r.id("node") != n) throw DecodeError("record of another Node Identifier");
}
}  // namespace

RelayFileStore::RecordEntry RelayFileStore::parseEntry(ByteView p, Suite s, const NodeId& n) {
  const SuiteParams& prm = params(s);
  Reader r(p);
  expectNode(r, s, n);
  RecordEntry e;
  e.ik = r.bytes(prm.Nik, "ik");
  const std::uint8_t has = r.u8("has signed");
  if (has > 1) throw DecodeError("bad flag");
  if (has) e.signed_prekey = decodePrekeyRecord(r, prm);
  e.source = getString(r);
  r.expectEnd("entry");
  return e;
}

std::map<std::uint32_t, std::uint64_t> RelayFileStore::parseSeen(ByteView p, Suite s, const NodeId& n) {
  Reader r(p);
  expectNode(r, s, n);
  std::map<std::uint32_t, std::uint64_t> seen;
  const std::uint32_t count = r.u32("count");
  if (count > r.remaining() / 12) throw DecodeError("count exceeds the record");
  for (std::uint32_t i = 0; i < count; ++i) {
    const std::uint32_t id = r.u32("id");
    if (!seen.empty() && id <= seen.rbegin()->first) throw DecodeError("ids out of order");
    seen.emplace(id, r.u64("not_after"));
  }
  r.expectEnd("seen");
  return seen;
}

PrekeyRecord RelayFileStore::parseOneTime(ByteView p, Suite s, const NodeId& n) {
  Reader r(p);
  expectNode(r, s, n);
  PrekeyRecord rec = decodePrekeyRecord(r, params(s));
  r.expectEnd("one-time prekey");
  return rec;
}

std::pair<RetirementStatus, std::vector<Bytes>> RelayFileStore::parseRetired(ByteView p, Suite s, const NodeId& n) {
  Reader r(p);
  expectNode(r, s, n);
  RetirementStatus st;
  const std::uint8_t state = r.u8("state");
  if (state != 1 && state != 2) throw DecodeError("bad state");
  st.state = static_cast<RetirementState>(state);
  st.new_suite = r.u8("new_suite");
  st.new_node_id = r.id("new_node_id");
  st.successor_hash = r.id("successor hash");
  const std::uint32_t count = r.u32("count");
  if (count == 0 || count > 2) throw DecodeError("bad evidence count");
  std::vector<Bytes> ev;
  for (std::uint32_t i = 0; i < count; ++i) {
    const std::uint32_t len = r.u32("message length");
    ev.push_back(r.bytes(len, "message"));
  }
  r.expectEnd("retired record");
  return {st, std::move(ev)};
}

std::uint64_t RelayFileStore::parsePublished(ByteView p, Suite s, const NodeId& n) {
  Reader r(p);
  expectNode(r, s, n);
  const std::uint64_t at = r.u64("published at");
  r.expectEnd("published");
  return at;
}

RelayFileStore::RecordMail RelayFileStore::parseMail(ByteView p) {
  Reader r(p);
  RecordMail m;
  m.to = r.id("receiver");
  m.id = r.u64("id");
  m.stored_at = r.u64("stored_at");
  m.source = getString(r);
  const std::uint32_t len = r.u32("length");
  m.msg = r.bytes(len, "message");
  r.expectEnd("mail");
  return m;
}

void RelayFileStore::load(Relay& relay) {
  auto read = [&](const std::string& path, std::uint8_t type) {
    auto f = storage::readPrivateFile(path, kMaxRecord);
    if (!f) corrupted(path, "vanished");
    try {
      return parseRecord(*f, type);
    } catch (const DecodeError& e) {
      corrupted(path, e.what());
    }
  };
  auto guard = [&](const std::string& path, auto&& fn) {
    try {
      fn();
    } catch (const DecodeError& e) {
      corrupted(path, e.what());
    } catch (const std::invalid_argument& e) {
      corrupted(path, e.what());
    }
  };
  // Retirement statuses first: prekeys of a retired N are a leftover.
  std::set<std::pair<Suite, NodeId>> retired;
  const std::string rdir = joinPath(dir_, "retired");
  storage::removeStaleTemps(rdir);
  for (const std::string& name : storage::listDir(rdir)) {
    const std::string path = joinPath(rdir, name);
    auto key = parseNodeName(name);
    if (!key) corrupted(path, "unexpected file name");
    Bytes p = read(path, kRetired);
    guard(path, [&] {
      auto [st, ev] = parseRetired(p, key->first, key->second);
      relay.restoreRetired(key->first, key->second, st, std::move(ev));
    });
    retired.insert(*key);
  }
  const std::string ndir = joinPath(dir_, "nodes");
  storage::removeStaleTemps(ndir);
  for (const std::string& name : storage::listDir(ndir)) {
    const std::string d = joinPath(ndir, name);
    auto key = parseNodeName(name);
    if (!key) corrupted(d, "unexpected directory name");
    storage::ensurePrivateDir(d);
    storage::removeStaleTemps(d);
    const std::vector<std::string> files = storage::listDir(d);
    const bool has_entry = std::find(files.begin(), files.end(), "entry") != files.end();
    if (retired.count(*key) || !has_entry) {
      // A deletion (retirement) or a first Publish interrupted by a crash:
      // complete the deletion. No record of it ever took effect.
      removeTree(d);
      storage::syncDir(ndir);
      continue;
    }
    Bytes ik;
    std::optional<PrekeyRecord> spk;
    std::string source;
    std::map<std::uint32_t, PrekeyRecord> otps;
    std::map<std::uint32_t, std::uint64_t> seen;
    for (const std::string& f : files) {
      const std::string path = joinPath(d, f);
      if (f == "entry") {
        Bytes p = read(path, kEntry);
        guard(path, [&] {
          RecordEntry e = parseEntry(p, key->first, key->second);
          ik = std::move(e.ik);
          spk = std::move(e.signed_prekey);
          source = std::move(e.source);
        });
      } else if (f == "seen") {
        Bytes p = read(path, kSeen);
        guard(path, [&] { seen = parseSeen(p, key->first, key->second); });
      } else if (f.rfind("otp-", 0) == 0) {
        auto idb = parseHexName(f.substr(4), 4);
        if (!idb) corrupted(path, "unexpected file name");
        Bytes p = read(path, kOneTime);
        guard(path, [&] {
          PrekeyRecord rec = parseOneTime(p, key->first, key->second);
          Reader ir(*idb);
          if (rec.prekey_id != ir.u32("id")) throw DecodeError("prekey_id does not match the file name");
          otps.emplace(rec.prekey_id, std::move(rec));
        });
      } else {
        corrupted(path, "unexpected file");
      }
    }
    guard(d, [&] { relay.restoreEntry(key->first, key->second, ik, spk, otps, seen, source); });
  }
  const std::string pdir = joinPath(dir_, "published");
  storage::removeStaleTemps(pdir);
  for (const std::string& name : storage::listDir(pdir)) {
    const std::string path = joinPath(pdir, name);
    auto key = parseNodeName(name);
    if (!key) corrupted(path, "unexpected file name");
    Bytes p = read(path, kPublished);
    guard(path, [&] { relay.restorePublished(key->first, key->second, parsePublished(p, key->first, key->second)); });
  }
  const std::string mdir = joinPath(dir_, "mail");
  storage::removeStaleTemps(mdir);
  for (const std::string& name : storage::listDir(mdir)) {
    const std::string d = joinPath(mdir, name);
    auto idb = parseHexName(name, 32);
    if (!idb) corrupted(d, "unexpected directory name");
    NodeId to;
    std::copy(idb->begin(), idb->end(), to.begin());
    storage::ensurePrivateDir(d);
    storage::removeStaleTemps(d);
    const std::vector<std::string> files = storage::listDir(d);
    if (files.empty()) {
      try {
        os::removeDir(d);  // an empty leftover; failing to remove it is harmless
      } catch (const os::Error&) {
      }
      continue;
    }
    for (const std::string& f : files) {
      const std::string path = joinPath(d, f);
      auto mid = parseHexName(f, 8);
      if (!mid) corrupted(path, "unexpected file name");
      Bytes p = read(path, kMail);
      guard(path, [&] {
        RecordMail m = parseMail(p);
        if (m.to != to) throw DecodeError("record of another receiver");
        Reader ir(*mid);
        if (m.id != ir.u64("id")) throw DecodeError("id does not match the file name");
        const std::uint64_t id = m.id, at = m.stored_at;
        std::string src = std::move(m.source);
        Bytes msg = std::move(m.msg);
        if (!relay.restoreMail(to, id, at, std::move(src), std::move(msg))) {
          // To a Node Identifier revoked before a crash completed the deletion.
          storage::removeFileDurable(d, f);
        }
      });
    }
  }
}

}  // namespace pqsm
