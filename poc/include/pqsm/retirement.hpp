// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Retirement status of a Node Identifier ("Retirement Status"), shared by
// nodes and relays.
#pragma once

#include <optional>
#include <string>
#include <variant>

#include "pqsm/wire.hpp"

namespace pqsm {

enum class RetirementState : std::uint8_t { kActive, kRotated, kRevoked };

using Hash = std::array<std::uint8_t, 32>;

// The status recorded for a Node Identifier N of one suite. A Node
// Identifier with no recorded status is active.
struct RetirementStatus {
  RetirementState state = RetirementState::kActive;
  // Rotated only: the new_suite, new_node_id and SHA256(successor) of the
  // accepted Rotation. Two Rotations agree iff these three are equal.
  std::uint8_t new_suite = 0;
  NodeId new_node_id{};
  Hash successor_hash{};

  bool retired() const { return state != RetirementState::kActive; }
  bool operator==(const RetirementStatus&) const = default;
};

inline RetirementStatus revokedStatus() { return {RetirementState::kRevoked, 0, {}, {}}; }
inline RetirementStatus rotatedStatus(std::uint8_t new_suite, const NodeId& new_node_id, const Hash& successor_hash) {
  return {RetirementState::kRotated, new_suite, new_node_id, successor_hash};
}
// The status "rotated, by this Rotation".
RetirementStatus rotatedStatus(const RotationBody& r);

// The table "Changes of Retirement Status": the status of N after the
// Retirement message `m` for N (assumed valid), or nullopt when `m` does not
// change the status. A status never goes back.
//   Revocation | active                                    -> revoked
//   Revocation | rotated                                   -> revoked
//   Rotation   | active                                    -> rotated, by this Rotation
//   Rotation   | rotated, by a Rotation that conflicts with it -> revoked
std::optional<RetirementStatus> nextRetirementStatus(const RetirementStatus& current, const RetirementMessage& m);

// An accepted Retirement message: N and its new status.
struct RetirementAccepted {
  Suite suite{};
  NodeId node_id{};  // N
  RetirementStatus status;
  // Nodes only: N is one of the node's own Node Identifiers. A node applies
  // every Retirement message that it sends to its own state first, so such a
  // message was not sent by the node: it treats the key as exposed
  // ("Processing a Retirement Message").
  bool own_key_exposed = false;
  // Nodes only, for a Rotation: whether the successor is verified by this
  // node ("Rotation (0x06)"). It does not affect the status.
  bool successor_verified = false;
};

// A rejected Retirement message. `rule` is the rule of "Processing a
// Retirement Message" that failed: 1 (not valid), 2 (does not concern the
// node; nodes only) or 3 (does not change the status); 0 if the bytes are
// not a well-formed Revocation or Rotation message.
struct RetirementRejected {
  int rule = 0;
  std::string reason;
};
using RetirementResult = std::variant<RetirementAccepted, RetirementRejected>;

}  // namespace pqsm
