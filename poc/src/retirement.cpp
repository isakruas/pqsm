// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/retirement.hpp"

#include "pqsm/crypto.hpp"

namespace pqsm {

RetirementStatus rotatedStatus(const RotationBody& r) {
  Hash h{};
  const Bytes d = sha256(r.successor);
  std::copy(d.begin(), d.end(), h.begin());
  return rotatedStatus(r.new_suite, r.new_node_id, h);
}

std::optional<RetirementStatus> nextRetirementStatus(const RetirementStatus& current, const RetirementMessage& m) {
  // A revoked Node Identifier stays revoked.
  if (current.state == RetirementState::kRevoked) return std::nullopt;
  const RotationBody* rot = m.rotation();
  // A Revocation applies to an active and to a rotated Node Identifier.
  if (!rot) return revokedStatus();
  const RetirementStatus named = rotatedStatus(*rot);
  if (current.state == RetirementState::kActive) return named;
  // Rotated: a Rotation that agrees changes nothing; one that conflicts revokes.
  if (current == named) return std::nullopt;
  return revokedStatus();
}

}  // namespace pqsm
