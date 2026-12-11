// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Durable state (README "On-disk format"): sealed containers, atomic
// commits, crash between write and rename, wrong passphrase, corrupted,
// downgraded and rolled back files, permissions, the lock, and the relay's
// record store.
#include <cstdlib>
#include <filesystem>
#include <fstream>

#include "fixture.hpp"
#include "pqsm/crypto.hpp"
#include "pqsm/os.hpp"
#include "pqsm/relay_store.hpp"
#include "pqsm/storage.hpp"

using namespace pqsm;
using namespace pqsm::storage;
using namespace fx;
namespace fs = std::filesystem;

namespace {

// A fresh private directory under TMPDIR, removed at the end of the test.
struct TempDir {
  std::string path;
  TempDir() {
    path = os::makeTempDir("pqsm-test");
  }
  ~TempDir() {
    std::error_code ec;
    fs::remove_all(path, ec);
  }
  std::string operator/(const std::string& n) const { return path + "/" + n; }
};

ByteView bv(const std::string& s) { return ByteView(reinterpret_cast<const std::uint8_t*>(s.data()), s.size()); }
const std::string kPass = "correct horse battery staple";

ErrorKind kindOf(const std::function<void()>& f) {
  try {
    f();
  } catch (const StorageError& e) {
    return e.kind;
  }
  return static_cast<ErrorKind>(-1);
}

Bytes readAll(const std::string& p) {
  std::ifstream in(p, std::ios::binary);
  return Bytes(std::istreambuf_iterator<char>(in), {});
}
void writeAll(const std::string& p, ByteView b) {
  std::ofstream out(p, std::ios::binary | std::ios::trunc);
  out.write(reinterpret_cast<const char*>(b.data()), static_cast<std::streamsize>(b.size()));
}
// Owned by the user and accessible by nobody else (mode 0700/0600 on POSIX).
bool isPrivate(const std::string& p) {
  const os::Privacy v = os::privacyOf(p);
  return v.owned_by_user && !v.open_to_others;
}

NodeStore::Paths pathsIn(const TempDir& t) { return {t / "state", t / "presigned"}; }

// A store with one committed state "s1" and pre-signed data "p1".
NodeStore fresh(const TempDir& t) {
  NodeStore s = NodeStore::create(pathsIn(t), bv(kPass), kMinLog2N);
  s.commitPresigned(bv("p1"));
  s.commit(bv("s1"));
  return s;
}

}  // namespace

TEST("containers: seal and open; header is authenticated; key check detects a wrong passphrase") {
  const KdfParams kdf = KdfParams::fresh(kMinLog2N);
  const MasterKey k = MasterKey::derive(bv(kPass), kdf);
  const Bytes c = sealContainer(k, ContainerKind::kNodeState, 7, bv("secret state"));
  CHECK(c.size() == kContainerHeaderLen + 12 + kAeadTagLen);
  std::uint64_t gen = 0;
  SecretBytes pt = openContainer(k, ContainerKind::kNodeState, c, &gen);
  CHECK(gen == 7 && std::string(pt.view().begin(), pt.view().end()) == "secret state");
  // The plaintext is not in the file.
  const std::string cs(c.begin(), c.end());
  CHECK(cs.find("secret state") == std::string::npos);
  // Wrong passphrase: refused by the key check.
  const MasterKey wrong = MasterKey::derive(bv("wrong"), kdf);
  CHECK(kindOf([&] { openContainer(wrong, ContainerKind::kNodeState, c, &gen); }) == ErrorKind::kWrongPassphrase);
  // Another kind is refused.
  CHECK(kindOf([&] { openContainer(k, ContainerKind::kAnchor, c, &gen); }) == ErrorKind::kCorrupted);
  // Every single-byte change is refused (header bytes are AAD, the rest is the AEAD).
  for (std::size_t i = 0; i < c.size(); ++i) {
    Bytes bad = c;
    bad[i] ^= 0x01;
    const ErrorKind e = kindOf([&] { openContainer(k, ContainerKind::kNodeState, bad, &gen); });
    CHECK_MSG(e == ErrorKind::kCorrupted || e == ErrorKind::kWrongPassphrase || e == ErrorKind::kUnsupportedVersion,
              "byte " + std::to_string(i));
  }
  // Truncated and extended.
  CHECK(kindOf([&] { openContainer(k, ContainerKind::kNodeState, ByteView(c).first(c.size() - 1), &gen); }) == ErrorKind::kCorrupted);
  Bytes longer = c;
  longer.push_back(0);
  CHECK(kindOf([&] { openContainer(k, ContainerKind::kNodeState, longer, &gen); }) == ErrorKind::kCorrupted);
}

TEST("containers: a newer format version and a downgraded scrypt cost are refused") {
  const MasterKey k = MasterKey::derive(bv(kPass), KdfParams::fresh(kMinLog2N));
  const Bytes c = sealContainer(k, ContainerKind::kNodeState, 1, bv("x"));
  Bytes v2 = c;
  v2[9] = 2;  // version (after the 8-byte magic)
  CHECK(kindOf([&] { parseContainerHeader(v2); }) == ErrorKind::kUnsupportedVersion);
  Bytes v0 = c;
  v0[9] = 0;
  CHECK(kindOf([&] { parseContainerHeader(v0); }) == ErrorKind::kUnsupportedVersion);
  const ContainerHeader h = parseContainerHeader(c);
  CHECK(h.kdf.log2_n == kMinLog2N);
  // Find the log2_n byte and lower it below the minimum.
  bool found = false;
  for (std::size_t i = 8; i < kContainerHeaderLen && !found; ++i) {
    Bytes d = c;
    if (d[i] != kMinLog2N) continue;
    d[i] = kMinLog2N - 1;
    try {
      parseContainerHeader(d);
    } catch (const StorageError& e) {
      found = e.kind == ErrorKind::kUnsupportedVersion;
    }
  }
  CHECK(found);
  CHECK_THROWS(MasterKey::derive(bv(kPass), KdfParams::fresh(kMinLog2N - 1)));
  CHECK_THROWS(MasterKey::derive(bv(kPass), KdfParams::fresh(kMaxLog2N + 1)));
}

TEST("node store: commit and load; files 0600 in 0700 directories; pre-signed data apart") {
  TempDir t;
  {
    NodeStore s = fresh(t);
    s.commit(bv("s2"));
    CHECK(s.generation() == 2);
  }
  CHECK(isPrivate(t / "state") && isPrivate(t / "presigned"));
  CHECK(isPrivate(t / "state/node.state") && isPrivate(t / "state/node.anchor"));
  CHECK(isPrivate(t / "presigned/revocations"));
  CHECK(!fs::exists(t / "state/revocations"));
  NodeStore s = NodeStore::open(pathsIn(t), bv(kPass));
  NodeStore::Loaded l = s.load();
  CHECK(std::string(l.state.view().begin(), l.state.view().end()) == "s2");
  CHECK(std::string(l.presigned.view().begin(), l.presigned.view().end()) == "p1");
}

TEST("node store: init refuses an existing state; a second process is locked out") {
  TempDir t;
  NodeStore s = fresh(t);
  CHECK(kindOf([&] { NodeStore::create(pathsIn(t), bv(kPass), kMinLog2N); }) == ErrorKind::kLocked);
  CHECK(kindOf([&] { NodeStore::open(pathsIn(t), bv(kPass)); }) == ErrorKind::kLocked);
}

TEST("node store: wrong passphrase") {
  TempDir t;
  { fresh(t); }
  CHECK(kindOf([&] { NodeStore::open(pathsIn(t), bv("not the passphrase")); }) == ErrorKind::kWrongPassphrase);
  CHECK(kindOf([&] { NodeStore::create(pathsIn(t), bv(kPass), kMinLog2N); }) == ErrorKind::kExists);
}

TEST("node store: corrupted state, anchor or pre-signed file is refused") {
  for (const char* f : {"state/node.state", "state/node.anchor", "presigned/revocations"}) {
    TempDir t;
    { fresh(t); }
    Bytes b = readAll(t / f);
    b[b.size() - 3] ^= 0x40;
    writeAll(t / f, b);
    NodeStore s = NodeStore::open(pathsIn(t), bv(kPass));
    CHECK_MSG(kindOf([&] { s.load(); }) == ErrorKind::kCorrupted, f);
  }
  TempDir t;
  { fresh(t); }
  fs::remove(t / "state/node.anchor");
  NodeStore s = NodeStore::open(pathsIn(t), bv(kPass));
  CHECK(kindOf([&] { s.load(); }) == ErrorKind::kMissing);
}

TEST("node store: a rolled back state or pre-signed file is refused") {
  TempDir t;
  Bytes old_state, old_presigned;
  {
    NodeStore s = fresh(t);
    old_state = readAll(t / "state/node.state");
    old_presigned = readAll(t / "presigned/revocations");
    s.commitPresigned(bv("p2"));
    s.commit(bv("s2"));
  }
  writeAll(t / "state/node.state", old_state);
  {
    NodeStore s = NodeStore::open(pathsIn(t), bv(kPass));
    CHECK(kindOf([&] { s.load(); }) == ErrorKind::kRollback);
  }
  TempDir u;
  {
    NodeStore s = fresh(u);
    old_presigned = readAll(u / "presigned/revocations");
    s.commitPresigned(bv("p2"));
    s.commit(bv("s2"));
  }
  writeAll(u / "presigned/revocations", old_presigned);
  NodeStore s = NodeStore::open(pathsIn(u), bv(kPass));
  CHECK(kindOf([&] { s.load(); }) == ErrorKind::kRollback);
}

TEST("node store: a crash between write and rename keeps the previous state; after rename, the new one") {
  // Crash after the temporary file is written and synced, before rename.
  TempDir t;
  {
    NodeStore s = fresh(t);
    setFaultHook([](FaultPoint p, const std::string& name) {
      if (p == FaultPoint::kTempWritten && name == kStateFile) throw std::runtime_error("crash");
    });
    CHECK_THROWS(s.commit(bv("s2")));
    setFaultHook(nullptr);
  }
  bool temp_left = false;
  for (const std::string& n : listDir(t / "state")) temp_left = temp_left || isTempName(n);
  CHECK(temp_left);
  {
    NodeStore s = NodeStore::open(pathsIn(t), bv(kPass));
    NodeStore::Loaded l = s.load();
    CHECK(std::string(l.state.view().begin(), l.state.view().end()) == "s1");
    for (const std::string& n : listDir(t / "state")) CHECK(!isTempName(n));
    // The store goes on from there.
    s.commit(bv("s3"));
  }
  {
    NodeStore s = NodeStore::open(pathsIn(t), bv(kPass));
    NodeStore::Loaded l = s.load();
    CHECK(std::string(l.state.view().begin(), l.state.view().end()) == "s3");
  }
  // Crash after the state is renamed, before the anchor is written: the
  // state is one generation ahead of its anchor and is accepted.
  TempDir u;
  {
    NodeStore s = fresh(u);
    setFaultHook([](FaultPoint p, const std::string& name) {
      if (p == FaultPoint::kTempWritten && name == kAnchorFile) throw std::runtime_error("crash");
    });
    CHECK_THROWS(s.commit(bv("s2")));
    setFaultHook(nullptr);
  }
  NodeStore s = NodeStore::open(pathsIn(u), bv(kPass));
  NodeStore::Loaded l = s.load();
  CHECK(std::string(l.state.view().begin(), l.state.view().end()) == "s2");
}

TEST("files: readable by others or in a directory open to others is refused") {
  TempDir t;
  { fresh(t); }
  os::setOpenToOthers(t / "state/node.state", true);
  CHECK(kindOf([&] { NodeStore::open(pathsIn(t), bv(kPass)); }) == ErrorKind::kPermissions);
  os::setOpenToOthers(t / "state/node.state", false);
  os::setOpenToOthers(t / "state", true);
  CHECK(kindOf([&] { NodeStore::open(pathsIn(t), bv(kPass)); }) == ErrorKind::kPermissions);
  os::setOpenToOthers(t / "state", false);
  CHECK(kindOf([&] { NodeStore::open(pathsIn(t), bv(kPass)).load(); }) == static_cast<ErrorKind>(-1));
}

// ------------------------------------------------------------ relay store

namespace {
struct RelayWorld {
  std::shared_ptr<std::uint64_t> now = std::make_shared<std::uint64_t>(vectors::kNow);
  Clock clock() { return [n = now] { return *n; }; }
};
}  // namespace

TEST("relay store: everything a relay stores survives a restart") {
  TempDir t;
  RelayWorld rw;
  World w;
  w.now = rw.now;
  auto alice = w.node("alice"), bob = w.node("bob"), carol = w.node("carol");
  const Suite s = Suite::kEd25519_XWing;
  Bytes stored_msg, rotation;
  {
    RelayFileStore store(t / "relay", true);
    Relay relay(rw.clock(), SuiteSet::all(), RelayOptions{});
    store.load(relay);
    relay.setStorage(&store);
    bob->addOneTimePrekeys(s, 3);
    for (const Bytes& m : bob->makePublish(s)) CHECK(!relay.handle(m, Transport::kStream, "10.0.0.2").rejected);
    for (const Bytes& m : carol->makePublish(s)) CHECK(!relay.handle(m).rejected);
    auto r = relay.handle(alice->makeFetch(s, bob->nodeId(s)));
    auto vb = std::get<ValidBundle>(alice->processBundle(*r.reply));
    stored_msg = alice->send(ContentType::kData, dataContent("kept"), vb);
    CHECK(!relay.handle(stored_msg, Transport::kStream, "10.0.0.1").rejected);
    // Carol rotates: the status and its Rotation are stored.
    const NodeId succ = carol->addIdentityKey(s);
    rotation = carol->makeRotation(carol->nodeId(s), s, carol->identityKey(succ),
                                   carol->signSuccessorConsent(succ, s, carol->nodeId(s)));
    CHECK(!relay.handle(rotation).rejected);
    CHECK(relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 2);
  }
  CHECK(isPrivate(t / "relay"));
  RelayFileStore store(t / "relay", false);
  Relay relay(rw.clock(), SuiteSet::all(), RelayOptions{});
  store.load(relay);
  relay.setStorage(&store);
  CHECK(relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 2);
  CHECK(relay.storedPrekeyRecords(s, bob->nodeId(s)) == 3);
  CHECK(relay.storedMessages(bob->nodeId(s)) == 1);
  CHECK(relay.storedMessageList(bob->nodeId(s)) == std::vector<Bytes>{stored_msg});
  // The time of the last Publish with a valid signed prekey survives too
  // (a Sealed Message for bob is still accepted, for carol not).
  CHECK(relay.lastPublish(s, bob->nodeId(s)) == *rw.now);
  CHECK(relay.lastPublish(s, carol->nodeId(s)).has_value());
  CHECK(relay.retirementStatus(s, carol->nodeId(s)).state == RetirementState::kRotated);
  CHECK(relay.storedPrekeyRecords(s, carol->nodeId(s)) == 0);
  // The used one-time prekey_ids are remembered: the same records are not stored again.
  for (const Bytes& m : bob->makePublish(s)) relay.handle(m);
  CHECK(relay.storedOneTimePrekeys(s, bob->nodeId(s)) == 2);
  // The Rotation is still the answer to a Fetch for carol.
  auto f = relay.handle(encodeFetch(s, carol->nodeId(s)));
  CHECK(f.retirement == std::vector<Bytes>{rotation});
}

TEST("relay store: a corrupted record is refused; an unexpected file is refused") {
  RelayWorld rw;
  World w;
  w.now = rw.now;
  auto bob = w.node("bob");
  const Suite s = Suite::kEd25519_XWing;
  TempDir t;
  {
    RelayFileStore store(t / "relay", true);
    Relay relay(rw.clock());
    store.load(relay);
    relay.setStorage(&store);
    bob->addOneTimePrekeys(s, 1);
    for (const Bytes& m : bob->makePublish(s)) relay.handle(m);
  }
  std::string entry;
  for (const auto& d : fs::recursive_directory_iterator(t / "relay/nodes"))
    if (d.path().filename() == "entry") entry = d.path().string();
  CHECK(!entry.empty());
  Bytes b = readAll(entry);
  b[b.size() / 2] ^= 1;
  writeAll(entry, b);
  {
    RelayFileStore store(t / "relay", false);
    Relay relay(rw.clock());
    CHECK(kindOf([&] { store.load(relay); }) == ErrorKind::kCorrupted);
  }
  b[b.size() / 2] ^= 1;
  writeAll(entry, b);
  {
    RelayFileStore store(t / "relay", false);
    Relay relay(rw.clock());
    store.load(relay);
    CHECK(relay.storedPrekeyRecords(s, bob->nodeId(s)) == 2);
  }
  writeAll(t / "relay/nodes/unexpected", bv("x"));
  os::setOpenToOthers(t / "relay/nodes/unexpected", false);
  RelayFileStore store(t / "relay", false);
  Relay relay(rw.clock());
  CHECK(kindOf([&] { store.load(relay); }) == ErrorKind::kCorrupted);
}

TEST("relay store: a revocation interrupted before the deletions completed is completed at load") {
  RelayWorld rw;
  World w;
  w.now = rw.now;
  auto alice = w.node("alice"), bob = w.node("bob");
  const Suite s = Suite::kEd25519_XWing;
  TempDir t;
  {
    RelayFileStore store(t / "relay", true);
    Relay relay(rw.clock());
    store.load(relay);
    relay.setStorage(&store);
    bob->addOneTimePrekeys(s, 2);
    for (const Bytes& m : bob->makePublish(s)) relay.handle(m);
    auto r = relay.handle(alice->makeFetch(s, bob->nodeId(s)));
    auto vb = std::get<ValidBundle>(alice->processBundle(*r.reply));
    relay.handle(alice->send(ContentType::kData, dataContent("x"), vb));
    // The crash: the status is written, the deletions are not.
    store.putRetired(s, bob->nodeId(s), RetirementStatus{RetirementState::kRevoked, 0, {}, {}},
                     {bob->signRevocation(bob->nodeId(s))});
  }
  RelayFileStore store(t / "relay", false);
  Relay relay(rw.clock());
  store.load(relay);
  CHECK(relay.retirementStatus(s, bob->nodeId(s)).state == RetirementState::kRevoked);
  CHECK(relay.storedPrekeyRecords(s, bob->nodeId(s)) == 0);
  CHECK(relay.storedMessages(bob->nodeId(s)) == 0);
  CHECK(!fs::exists(t / "relay/nodes/01-" + toHex(view(bob->nodeId(s)))));
}

TEST_MAIN()
