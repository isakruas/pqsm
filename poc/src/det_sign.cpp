// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "det_sign.hpp"

#include <openssl/mldsa.h>

#include "crypto/fipsmodule/bcm_interface.h"

namespace pqsm::detail {

int mldsa65SignDeterministic(std::uint8_t* out_sig, const MLDSA65_private_key* sk, ByteView msg,
                             ByteView ctx) {
  if (ctx.size() > 255) return 0;
  // M' = IntegerToBytes(0, 1) || IntegerToBytes(|ctx|, 1) || ctx || M
  const std::uint8_t prefix[2] = {0x00, static_cast<std::uint8_t>(ctx.size())};
  const std::uint8_t zero_rnd[BCM_MLDSA_SIGNATURE_RANDOMIZER_BYTES] = {};
  return bssl::bcm_success(bssl::BCM_mldsa65_sign_internal(out_sig, sk, msg.data(), msg.size(), prefix,
                                                           sizeof(prefix), ctx.data(), ctx.size(), zero_rnd))
             ? 1
             : 0;
}

}  // namespace pqsm::detail
