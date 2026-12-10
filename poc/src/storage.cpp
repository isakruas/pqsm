#include "pqsm/storage.hpp"

#include <dirent.h>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <cstring>

#include "pqsm/crypto.hpp"

namespace pqsm::storage {

namespace {

[[noreturn]] void ioError(const std::string& what) {
  throw StorageError(ErrorKind::kIo, what + ": " + std::strerror(errno));
}

std::function<void(FaultPoint, const std::string&)>& faultHook() {
  static std::function<void(FaultPoint, const std::string&)> h;
  return h;
}

}  // namespace

void syncDir(const std::string& dir) {
  int fd = ::open(dir.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  if (fd < 0) ioError("open directory " + dir);
  int r = ::fsync(fd);
  int e = errno;
  ::close(fd);
  errno = e;
  if (r != 0) ioError("fsync directory " + dir);
}

namespace {
void fsyncDir(const std::string& dir) { syncDir(dir); }

void checkPrivate(const struct stat& st, const std::string& path, bool dir) {
  if (dir ? !S_ISDIR(st.st_mode) : !S_ISREG(st.st_mode))
    throw StorageError(ErrorKind::kPermissions, path + ": not a " + (dir ? "directory" : "regular file"));
  if (st.st_uid != ::geteuid()) throw StorageError(ErrorKind::kPermissions, path + ": not owned by this user");
  if (st.st_mode & 077)
    throw StorageError(ErrorKind::kPermissions,
                       path + ": accessible by group or others (" + (dir ? "chmod 700" : "chmod 600") + ")");
}

constexpr char kMagic[8] = {'P', 'Q', 'S', 'M', 'S', 'E', 'A', 'L'};

}  // namespace

std::string joinPath(const std::string& dir, const std::string& name) {
  if (dir.empty()) return name;
  return dir.back() == '/' ? dir + name : dir + "/" + name;
}

void ensurePrivateDir(const std::string& path) {
  struct stat st {};
  if (::lstat(path.c_str(), &st) != 0) {
    if (errno != ENOENT) ioError("stat " + path);
    if (::mkdir(path.c_str(), 0700) != 0 && errno != EEXIST) ioError("mkdir " + path);
    if (::lstat(path.c_str(), &st) != 0) ioError("stat " + path);
  }
  checkPrivate(st, path, true);
}

std::optional<Bytes> readPrivateFile(const std::string& path, std::size_t max_size) {
  int fd = ::open(path.c_str(), O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
  if (fd < 0) {
    if (errno == ENOENT) return std::nullopt;
    ioError("open " + path);
  }
  struct Closer {
    int fd;
    ~Closer() { ::close(fd); }
  } closer{fd};
  struct stat st {};
  if (::fstat(fd, &st) != 0) ioError("stat " + path);
  checkPrivate(st, path, false);
  if (static_cast<std::uint64_t>(st.st_size) > max_size)
    throw StorageError(ErrorKind::kCorrupted, path + ": file larger than allowed");
  Bytes out(static_cast<std::size_t>(st.st_size));
  std::size_t got = 0;
  while (got < out.size()) {
    ssize_t k = ::read(fd, out.data() + got, out.size() - got);
    if (k < 0 && errno == EINTR) continue;
    if (k < 0) ioError("read " + path);
    if (k == 0) throw StorageError(ErrorKind::kCorrupted, path + ": file changed while reading");
    got += static_cast<std::size_t>(k);
  }
  return out;
}

bool isTempName(const std::string& name) { return !name.empty() && name[0] == '.' && name.find(".tmp-") != std::string::npos; }

void writeFileAtomic(const std::string& dir, const std::string& name, ByteView data) {
  std::uint8_t rnd[8];
  randomBytes(rnd, sizeof rnd);
  const std::string tmp_name = "." + name + ".tmp-" + std::to_string(::getpid()) + "-" + toHex(ByteView(rnd, 8));
  const std::string tmp = joinPath(dir, tmp_name);
  int fd = ::open(tmp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
  if (fd < 0) ioError("create " + tmp);
  bool ok = false;
  struct Cleanup {
    int& fd;
    const std::string& tmp;
    bool& ok;
    ~Cleanup() {
      if (fd >= 0) ::close(fd);
      if (!ok) ::unlink(tmp.c_str());
    }
  } cleanup{fd, tmp, ok};
  std::size_t off = 0;
  while (off < data.size()) {
    ssize_t k = ::write(fd, data.data() + off, data.size() - off);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) ioError("write " + tmp);
    off += static_cast<std::size_t>(k);
  }
  if (::fsync(fd) != 0) ioError("fsync " + tmp);
  if (::close(fd) != 0) {
    fd = -1;
    ioError("close " + tmp);
  }
  fd = -1;
  if (faultHook()) {
    ok = true;  // a simulated crash leaves the temporary file behind
    faultHook()(FaultPoint::kTempWritten, name);
    ok = false;
  }
  if (::rename(tmp.c_str(), joinPath(dir, name).c_str()) != 0) ioError("rename " + tmp);
  ok = true;
  if (faultHook()) faultHook()(FaultPoint::kRenamed, name);
  fsyncDir(dir);
}

void removeFileDurable(const std::string& dir, const std::string& name) {
  if (::unlink(joinPath(dir, name).c_str()) != 0) {
    if (errno == ENOENT) return;
    ioError("unlink " + joinPath(dir, name));
  }
  fsyncDir(dir);
}

std::vector<std::string> listDir(const std::string& dir) {
  DIR* d = ::opendir(dir.c_str());
  if (!d) ioError("opendir " + dir);
  std::vector<std::string> out;
  while (struct dirent* e = ::readdir(d)) {
    std::string n = e->d_name;
    if (n != "." && n != "..") out.push_back(n);
  }
  ::closedir(d);
  std::sort(out.begin(), out.end());
  return out;
}

void removeStaleTemps(const std::string& dir) {
  bool removed = false;
  for (const std::string& n : listDir(dir)) {
    if (!isTempName(n)) continue;
    if (::unlink(joinPath(dir, n).c_str()) != 0 && errno != ENOENT) ioError("unlink " + joinPath(dir, n));
    removed = true;
  }
  if (removed) fsyncDir(dir);
}

void setFaultHook(std::function<void(FaultPoint, const std::string&)> hook) { faultHook() = std::move(hook); }

DirLock::DirLock(const std::string& dir) {
  const std::string path = joinPath(dir, "lock");
  fd_ = ::open(path.c_str(), O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC, 0600);
  if (fd_ < 0) ioError("open " + path);
  if (::flock(fd_, LOCK_EX | LOCK_NB) != 0) {
    ::close(fd_);
    fd_ = -1;
    throw StorageError(ErrorKind::kLocked, dir + " is in use by another process");
  }
}
DirLock::~DirLock() {
  if (fd_ >= 0) ::close(fd_);  // releases the lock
}

// ------------------------------------------------------- sealed containers

KdfParams KdfParams::fresh(unsigned log2_n) {
  if (log2_n < kMinLog2N || log2_n > kMaxLog2N) throw std::invalid_argument("scrypt cost log2(N) must be 10..24");
  KdfParams k;
  k.log2_n = static_cast<std::uint8_t>(log2_n);
  randomBytes(k.salt.data(), k.salt.size());
  return k;
}

MasterKey MasterKey::derive(ByteView passphrase, const KdfParams& kdf) {
  MasterKey m;
  m.kdf_ = kdf;
  m.master_ = scrypt(passphrase, kdf.salt, kdf.log2_n, kdf.r, kdf.p, 32);
  SecretBytes c = hkdfSha256(m.master_.view(), {}, view("PQSM-impl-storage-v1 key check"), 16);
  m.check_.assign(c.data(), c.data() + c.size());
  return m;
}

SecretBytes MasterKey::fileKey(ContainerKind kind) const {
  Writer w;
  w.str("PQSM-impl-storage-v1 file key").u8(0).u8(static_cast<std::uint8_t>(kind));
  return hkdfSha256(master_.view(), {}, w.out, kAeadKeyLen);
}

namespace {
Bytes headerBytes(ContainerKind kind, const KdfParams& kdf, ByteView check, std::uint64_t gen, ByteView nonce,
                  std::uint32_t ct_len) {
  Writer w;
  w.raw(ByteView(reinterpret_cast<const std::uint8_t*>(kMagic), 8))
      .u16(kContainerVersion)
      .u8(static_cast<std::uint8_t>(kind))
      .u8(1)  // KDF: scrypt
      .u8(kdf.log2_n)
      .u32(kdf.r)
      .u32(kdf.p)
      .raw(kdf.salt)
      .raw(check)
      .u64(gen)
      .raw(nonce)
      .u32(ct_len);
  return w.out;
}
}  // namespace

ContainerHeader parseContainerHeader(ByteView file) {
  if (file.size() < kContainerHeaderLen) throw StorageError(ErrorKind::kCorrupted, "container shorter than its header");
  if (!std::equal(file.begin(), file.begin() + 8, kMagic))
    throw StorageError(ErrorKind::kCorrupted, "not a PQSM state container (bad magic)");
  Reader r(file.subspan(8));
  ContainerHeader h;
  h.version = r.u16("version");
  if (h.version != kContainerVersion)
    throw StorageError(ErrorKind::kUnsupportedVersion, "container format version " + std::to_string(h.version) +
                                                           " is not supported (this build reads version " +
                                                           std::to_string(kContainerVersion) + " only)");
  const std::uint8_t kind = r.u8("kind");
  if (kind < 1 || kind > 3) throw StorageError(ErrorKind::kCorrupted, "unknown container kind");
  h.kind = static_cast<ContainerKind>(kind);
  if (r.u8("kdf") != 1) throw StorageError(ErrorKind::kUnsupportedVersion, "unknown key derivation function");
  h.kdf.log2_n = r.u8("log2_n");
  h.kdf.r = r.u32("r");
  h.kdf.p = r.u32("p");
  if (h.kdf.log2_n < kMinLog2N)
    throw StorageError(ErrorKind::kUnsupportedVersion, "scrypt cost below the minimum (downgraded container)");
  if (h.kdf.log2_n > kMaxLog2N || h.kdf.r < 1 || h.kdf.r > 32 || h.kdf.p < 1 || h.kdf.p > 16)
    throw StorageError(ErrorKind::kCorrupted, "scrypt parameters out of range");
  ByteView salt = r.take(32, "salt");
  std::copy(salt.begin(), salt.end(), h.kdf.salt.begin());
  h.key_check = r.bytes(16, "key check");
  h.generation = r.u64("generation");
  (void)r.take(kAeadNonceLen, "nonce");
  const std::uint32_t ct_len = r.u32("ciphertext length");
  if (ct_len < kAeadTagLen || r.remaining() != ct_len)
    throw StorageError(ErrorKind::kCorrupted, "container length does not match its header");
  return h;
}

Bytes sealContainer(const MasterKey& key, ContainerKind kind, std::uint64_t generation, ByteView plaintext) {
  if (plaintext.size() > kMaxStateFile) throw std::length_error("state too large");
  std::uint8_t nonce[kAeadNonceLen];
  randomBytes(nonce, sizeof nonce);
  Bytes out = headerBytes(kind, key.params(), key.keyCheck(), generation, ByteView(nonce, sizeof nonce),
                          static_cast<std::uint32_t>(plaintext.size() + kAeadTagLen));
  SecretBytes fk = key.fileKey(kind);
  Bytes ct = aeadSeal(fk.view(), ByteView(nonce, sizeof nonce), out, plaintext);
  out.insert(out.end(), ct.begin(), ct.end());
  return out;
}

SecretBytes openContainer(const MasterKey& key, ContainerKind kind, ByteView file, std::uint64_t* generation) {
  ContainerHeader h = parseContainerHeader(file);
  if (h.kind != kind) throw StorageError(ErrorKind::kCorrupted, "container of another kind");
  if (!(h.kdf == key.params())) throw StorageError(ErrorKind::kCorrupted, "container of another store (salt or KDF cost)");
  if (!constantTimeEqual(h.key_check, key.keyCheck())) throw StorageError(ErrorKind::kWrongPassphrase, "wrong passphrase");
  ByteView aad = file.first(kContainerHeaderLen);
  ByteView nonce = file.subspan(kContainerHeaderLen - 4 - kAeadNonceLen, kAeadNonceLen);
  SecretBytes fk = key.fileKey(kind);
  auto pt = aeadOpen(fk.view(), nonce, aad, file.subspan(kContainerHeaderLen));
  if (!pt) throw StorageError(ErrorKind::kCorrupted, "container does not authenticate (corrupted)");
  if (generation) *generation = h.generation;
  return std::move(*pt);
}

// ------------------------------------------------------------- node store

bool NodeStore::exists(const Paths& paths) {
  struct stat st {};
  return ::lstat(joinPath(paths.state_dir, kStateFile).c_str(), &st) == 0;
}

NodeStore NodeStore::create(const Paths& paths, ByteView passphrase, unsigned log2_n) {
  ensurePrivateDir(paths.state_dir);
  ensurePrivateDir(paths.presigned_dir);
  DirLock lock(paths.state_dir);
  if (exists(paths)) throw StorageError(ErrorKind::kExists, paths.state_dir + " already holds a node state");
  removeStaleTemps(paths.state_dir);
  removeStaleTemps(paths.presigned_dir);
  return NodeStore(paths, std::move(lock), MasterKey::derive(passphrase, KdfParams::fresh(log2_n)));
}

NodeStore NodeStore::open(const Paths& paths, ByteView passphrase) {
  ensurePrivateDir(paths.state_dir);
  ensurePrivateDir(paths.presigned_dir);
  DirLock lock(paths.state_dir);
  removeStaleTemps(paths.state_dir);
  removeStaleTemps(paths.presigned_dir);
  auto file = readPrivateFile(joinPath(paths.state_dir, kStateFile), kMaxStateFile);
  if (!file) throw StorageError(ErrorKind::kMissing, joinPath(paths.state_dir, kStateFile) + " does not exist (run init)");
  ContainerHeader h = parseContainerHeader(*file);
  MasterKey key = MasterKey::derive(passphrase, h.kdf);
  if (!constantTimeEqual(h.key_check, key.keyCheck())) throw StorageError(ErrorKind::kWrongPassphrase, "wrong passphrase");
  return NodeStore(paths, std::move(lock), std::move(key));
}

NodeStore::Loaded NodeStore::load() {
  const std::string sp = joinPath(paths_.state_dir, kStateFile);
  const std::string ap = joinPath(paths_.state_dir, kAnchorFile);
  const std::string pp = joinPath(paths_.presigned_dir, kPresignedFile);
  auto sf = readPrivateFile(sp, kMaxStateFile);
  if (!sf) throw StorageError(ErrorKind::kMissing, sp + " does not exist");
  auto af = readPrivateFile(ap, 4096);
  if (!af) throw StorageError(ErrorKind::kMissing, ap + " does not exist (state cannot be checked for rollback)");
  auto pf = readPrivateFile(pp, kMaxStateFile);
  if (!pf) throw StorageError(ErrorKind::kMissing, pp + " does not exist (pre-signed Revocations)");
  std::uint64_t sgen = 0, agen = 0, pgen = 0;
  SecretBytes state = [&] {
    try {
      return openContainer(key_, ContainerKind::kNodeState, *sf, &sgen);
    } catch (StorageError& e) {
      throw StorageError(e.kind, sp + ": " + e.what());
    }
  }();
  try {
    SecretBytes anchor = openContainer(key_, ContainerKind::kAnchor, *af, &agen);
    if (anchor.size() != 0) throw StorageError(ErrorKind::kCorrupted, "anchor is not empty");
  } catch (StorageError& e) {
    throw StorageError(e.kind, ap + ": " + e.what());
  }
  // The state is written before its anchor: after a crash between the two
  // writes the state is one generation ahead. A state older than its
  // anchor was rolled back (for example restored from a copy).
  if (sgen < agen)
    throw StorageError(ErrorKind::kRollback, sp + ": generation " + std::to_string(sgen) +
                                                 " is older than the committed generation " + std::to_string(agen) +
                                                 " (rolled back state)");
  SecretBytes presigned = [&] {
    try {
      return openContainer(key_, ContainerKind::kPresigned, *pf, &pgen);
    } catch (StorageError& e) {
      throw StorageError(e.kind, pp + ": " + e.what());
    }
  }();
  // The state records the generation of the pre-signed file it refers to.
  if (state.size() < 8) throw StorageError(ErrorKind::kCorrupted, sp + ": state too short");
  Reader r(state.view().first(8));
  const std::uint64_t expected_pgen = r.u64("presigned generation");
  if (pgen < expected_pgen)
    throw StorageError(ErrorKind::kRollback, pp + ": older than the state that refers to it (rolled back)");
  generation_ = sgen;
  presigned_generation_ = pgen;
  if (sgen > agen) writeFileAtomic(paths_.state_dir, kAnchorFile, sealContainer(key_, ContainerKind::kAnchor, sgen, {}));
  Loaded out;
  out.state = SecretBytes(state.view().subspan(8));
  out.presigned = std::move(presigned);
  return out;
}

void NodeStore::commit(ByteView state) {
  SecretBytes pt(8 + state.size());
  Writer w;
  w.u64(presigned_generation_);
  std::copy(w.out.begin(), w.out.end(), pt.data());
  std::copy(state.begin(), state.end(), pt.data() + 8);
  const std::uint64_t gen = generation_ + 1;
  writeFileAtomic(paths_.state_dir, kStateFile, sealContainer(key_, ContainerKind::kNodeState, gen, pt.view()));
  writeFileAtomic(paths_.state_dir, kAnchorFile, sealContainer(key_, ContainerKind::kAnchor, gen, {}));
  generation_ = gen;
}

void NodeStore::commitPresigned(ByteView presigned) {
  const std::uint64_t gen = presigned_generation_ + 1;
  writeFileAtomic(paths_.presigned_dir, kPresignedFile, sealContainer(key_, ContainerKind::kPresigned, gen, presigned));
  presigned_generation_ = gen;
}

}  // namespace pqsm::storage
