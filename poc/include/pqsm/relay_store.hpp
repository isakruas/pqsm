// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Durable relay state (implementation-specific; README "On-disk format").
// One small file per record, each replaced atomically and checksummed, so
// that a Fetch or a stored Sealed Message rewrites only what it changes:
//
//   <dir>/relay.meta                      format version
//   <dir>/retired/<suite>-<N>             retirement status and its messages
//   <dir>/nodes/<suite>-<N>/entry         identity key, signed prekey, source
//   <dir>/nodes/<suite>-<N>/seen          one-time prekey_ids ever stored
//   <dir>/nodes/<suite>-<N>/otp-<id>      one stored one-time Prekey Record
//   <dir>/mail/<N>/<id>                   one stored Sealed Message
//   <dir>/published/<suite>-<N>           last Publish with a valid signed prekey
//
// Relay data is public or encrypted end to end, so these files are not
// encrypted; they are 0600 in 0700 directories.
#pragma once

#include <string>

#include "pqsm/relay.hpp"
#include "pqsm/storage.hpp"

namespace pqsm {

class RelayFileStore : public RelayStorage {
 public:
  // Opens (creating it if `create`) the store in `dir` and takes its lock.
  RelayFileStore(const std::string& dir, bool create);
  // Loads every record into `relay` (which must be empty). Refuses
  // (storage::StorageError kCorrupted) a record that does not parse, whose
  // checksum or name does not match, or that is inconsistent. Completes a
  // deletion that a crash interrupted.
  void load(Relay& relay);

  void putEntry(Suite s, const NodeId& n, const Bytes& ik, const std::optional<PrekeyRecord>& signed_prekey,
                const std::string& source) override;
  void putSeen(Suite s, const NodeId& n, const std::map<std::uint32_t, std::uint64_t>& seen) override;
  void putOneTime(Suite s, const NodeId& n, const PrekeyRecord& r) override;
  void eraseOneTime(Suite s, const NodeId& n, std::uint32_t prekey_id) override;
  void eraseEntry(Suite s, const NodeId& n) override;
  void putRetired(Suite s, const NodeId& n, const RetirementStatus& st, const std::vector<Bytes>& evidence) override;
  void putMail(const NodeId& to, std::uint64_t id, std::uint64_t stored_at, const std::string& source,
               ByteView msg) override;
  void eraseMail(const NodeId& to, std::uint64_t id) override;
  void putPublished(Suite s, const NodeId& n, std::uint64_t at) override;
  void erasePublished(Suite s, const NodeId& n) override;

  // Record codec (exposed for tests and the fuzz target). parseRecord
  // checks magic, version, type and checksum and returns the payload.
  static Bytes makeRecord(std::uint8_t type, ByteView payload);
  static Bytes parseRecord(ByteView file, std::uint8_t type);
  // Strict parsers of the record payloads (DecodeError); load() applies
  // them, the fuzz target runs them on arbitrary input.
  struct RecordEntry {
    Bytes ik;
    std::optional<PrekeyRecord> signed_prekey;
    std::string source;
  };
  static RecordEntry parseEntry(ByteView payload, Suite s, const NodeId& n);
  static std::map<std::uint32_t, std::uint64_t> parseSeen(ByteView payload, Suite s, const NodeId& n);
  static PrekeyRecord parseOneTime(ByteView payload, Suite s, const NodeId& n);
  static std::pair<RetirementStatus, std::vector<Bytes>> parseRetired(ByteView payload, Suite s, const NodeId& n);
  struct RecordMail {
    NodeId to{};
    std::uint64_t id = 0, stored_at = 0;
    std::string source;
    Bytes msg;
  };
  static RecordMail parseMail(ByteView payload);
  static std::uint64_t parsePublished(ByteView payload, Suite s, const NodeId& n);

 private:
  std::string nodeDir(Suite s, const NodeId& n) const;
  void ensureDir(const std::string& path);
  std::string dir_;
  storage::DirLock lock_;
};

}  // namespace pqsm
