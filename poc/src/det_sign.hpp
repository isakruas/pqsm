// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Deterministic ML-DSA-65 signing (FIPS 204 Algorithm 2 with rnd = 0^32).
// Used ONLY to generate reproducible test vectors. BoringSSL's public API
// offers hedged signing only, so this calls its exported internal
// BCM_mldsa65_sign_internal() (crypto/fipsmodule/bcm_interface.h).
#pragma once

#include "pqsm/bytes.hpp"

struct MLDSA65_private_key;

namespace pqsm::detail {
int mldsa65SignDeterministic(std::uint8_t* out_sig, const MLDSA65_private_key* sk, ByteView msg,
                             ByteView ctx);
}
