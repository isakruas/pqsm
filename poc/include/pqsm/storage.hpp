// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// State at rest (implementation-specific, not part of the specification).
//
// * Files: private directories (0700, owned by the user) and files (0600;
//   on Windows the equivalent access control lists, see pqsm/os.hpp);
//   atomic, crash-safe replacement (write a temporary file, fsync, rename,
//   fsync the directory); an exclusive lock per state directory.
// * Sealed containers: a versioned header and an XChaCha20-Poly1305
//   ciphertext under a key derived from a passphrase (or key file) with
//   scrypt and HKDF-SHA256, all from BoringSSL.
// * NodeStore: the node's state file, its generation anchor (rollback
//   detection) and the file of pre-signed Revocations, which is kept apart
//   from the identity private keys.
//
// The on-disk format is documented in README.md ("On-disk format").
#pragma once

#include <array>
#include <functional>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "pqsm/bytes.hpp"
#include "pqsm/os.hpp"

namespace pqsm::storage {

enum class ErrorKind {
  kIo,                  // a system call failed
  kPermissions,         // a directory or file is accessible by others, or not owned by the user
  kLocked,              // another process uses the state directory
  kMissing,             // a required file does not exist
  kCorrupted,           // a file does not parse or does not authenticate
  kWrongPassphrase,     // the key check of a container does not match
  kUnsupportedVersion,  // a format version this build does not support (older or newer)
  kRollback,            // a state file is older than its generation anchor
  kExists,              // init on a directory that already holds a state
};

struct StorageError : std::runtime_error {
  StorageError(ErrorKind k, const std::string& what) : std::runtime_error(what), kind(k) {}
  ErrorKind kind;
};

// ------------------------------------------------------------------ files

std::string joinPath(const std::string& dir, const std::string& name);
// Creates `path` with mode 0700 if it does not exist (its parent must
// exist). An existing `path` must be a directory owned by the effective
// user with no permission for group or others; otherwise kPermissions.
void ensurePrivateDir(const std::string& path);
// Reads a whole file. nullopt if it does not exist. The file must be a
// regular file owned by the effective user, without permission for group
// or others (kPermissions), and at most `max_size` bytes (kCorrupted).
std::optional<Bytes> readPrivateFile(const std::string& path, std::size_t max_size);
// Atomically replaces dir/name with `data`: writes a new temporary file
// (created 0600 with O_EXCL), fsyncs it, renames it over dir/name and
// fsyncs the directory. After a crash, dir/name holds the old or the new
// content, never a mix.
void writeFileAtomic(const std::string& dir, const std::string& name, ByteView data);
// Removes dir/name (if present) and fsyncs the directory.
void removeFileDurable(const std::string& dir, const std::string& name);
// fsync of a directory (makes created, renamed or removed entries durable).
void syncDir(const std::string& dir);
// Removes temporary files that a crash left in `dir`.
void removeStaleTemps(const std::string& dir);
// Entries of a directory (without "." and ".."), sorted.
std::vector<std::string> listDir(const std::string& dir);
bool isTempName(const std::string& name);

// Fault injection for tests: called at the named points of writeFileAtomic.
// A hook that throws simulates a crash at that point.
enum class FaultPoint { kTempWritten, kRenamed };
void setFaultHook(std::function<void(FaultPoint, const std::string& name)> hook);

// An exclusive lock on dir/lock (flock on POSIX, LockFileEx on Windows),
// held for the lifetime of the object. Throws kLocked if another process
// holds it.
class DirLock {
 public:
  explicit DirLock(const std::string& dir);
  DirLock(DirLock&& o) noexcept = default;
  DirLock& operator=(DirLock&&) = delete;
  DirLock(const DirLock&) = delete;
  ~DirLock();

 private:
  os::File file_;
};

// ------------------------------------------------------- sealed containers

inline constexpr std::uint16_t kContainerVersion = 1;
inline constexpr std::size_t kContainerHeaderLen = 105;
// Smallest scrypt cost accepted when opening: a container with a lower
// cost is refused as downgraded.
inline constexpr unsigned kMinLog2N = 10;
inline constexpr unsigned kMaxLog2N = 24;
inline constexpr unsigned kDefaultLog2N = 15;

enum class ContainerKind : std::uint8_t {
  kNodeState = 1,
  kPresigned = 2,  // pre-signed Revocations
  kAnchor = 3,     // generation anchor of the node state
};

struct KdfParams {
  std::uint8_t log2_n = kDefaultLog2N;
  std::uint32_t r = 8, p = 1;
  std::array<std::uint8_t, 32> salt{};
  static KdfParams fresh(unsigned log2_n = kDefaultLog2N);  // random salt
  bool operator==(const KdfParams&) const = default;
};

// The key derived from a passphrase: master = scrypt(passphrase, salt, N, r, p).
class MasterKey {
 public:
  static MasterKey derive(ByteView passphrase, const KdfParams& kdf);
  const KdfParams& params() const { return kdf_; }
  // HKDF-SHA256(master, "", "PQSM-impl-storage-v1 file key" || 0x00 || kind)
  SecretBytes fileKey(ContainerKind kind) const;
  // First 16 bytes of HKDF-SHA256(master, "", "PQSM-impl-storage-v1 key check")
  const Bytes& keyCheck() const { return check_; }

 private:
  KdfParams kdf_;
  SecretBytes master_;
  Bytes check_;
};

struct ContainerHeader {
  std::uint16_t version = 0;
  ContainerKind kind{};
  KdfParams kdf;
  Bytes key_check;  // 16 bytes
  std::uint64_t generation = 0;
};
// Parses and checks a container's header (magic, version, kind, KDF id and
// bounds, exact length). Throws StorageError.
ContainerHeader parseContainerHeader(ByteView file);
Bytes sealContainer(const MasterKey& key, ContainerKind kind, std::uint64_t generation, ByteView plaintext);
// Opens a container of `kind` sealed with `key`: kWrongPassphrase if the
// key check differs, kCorrupted if it does not authenticate.
SecretBytes openContainer(const MasterKey& key, ContainerKind kind, ByteView file, std::uint64_t* generation);

// ------------------------------------------------------------- node store

// Files of a node: <state_dir>/node.state (kNodeState), <state_dir>/node.anchor
// (kAnchor: the generation of the last committed state) and
// <presigned_dir>/revocations (kPresigned). All share one salt and KDF cost.
class NodeStore {
 public:
  struct Paths {
    std::string state_dir;
    std::string presigned_dir;  // apart from the identity private keys
  };
  // Creates the directories and an empty store (no state written yet).
  // kExists if a state is already present.
  static NodeStore create(const Paths& paths, ByteView passphrase, unsigned log2_n = kDefaultLog2N);
  // Opens an existing store: takes the lock, derives the key from the
  // state file's header and checks the passphrase.
  static NodeStore open(const Paths& paths, ByteView passphrase);
  static bool exists(const Paths& paths);

  struct Loaded {
    SecretBytes state;
    SecretBytes presigned;
  };
  // Reads and authenticates everything. Refuses (StorageError) a missing,
  // corrupted, downgraded or rolled back file.
  Loaded load();
  // Commits a new state: generation + 1, written to node.state and then to
  // node.anchor, each atomically. Must be called before any effect of the
  // state change leaves the process.
  void commit(ByteView state);
  // Commits the pre-signed Revocations (before the state that refers to them).
  void commitPresigned(ByteView presigned);
  std::uint64_t generation() const { return generation_; }
  const Paths& paths() const { return paths_; }

 private:
  NodeStore(Paths p, DirLock lock, MasterKey key) : paths_(std::move(p)), lock_(std::move(lock)), key_(std::move(key)) {}
  Paths paths_;
  DirLock lock_;
  MasterKey key_;
  std::uint64_t generation_ = 0;
  std::uint64_t presigned_generation_ = 0;
};

inline constexpr const char* kStateFile = "node.state";
inline constexpr const char* kAnchorFile = "node.anchor";
inline constexpr const char* kPresignedFile = "revocations";
// Largest state file read (a node with very many peers stays far below).
inline constexpr std::size_t kMaxStateFile = 256u << 20;

}  // namespace pqsm::storage
