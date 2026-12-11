// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/transport.hpp"

#include <limits>
#include <stdexcept>

namespace pqsm {

Bytes encodeFrame(ByteView msg) {
  if (msg.size() > std::numeric_limits<std::uint32_t>::max()) throw std::length_error("message too large for a frame");
  Writer w;
  w.u32(static_cast<std::uint32_t>(msg.size())).raw(msg);
  return w.out;
}

void FrameDecoder::feed(ByteView bytes) {
  // Drop what was consumed before adding more.
  if (pos_ > 0) {
    buf_.erase(buf_.begin(), buf_.begin() + static_cast<std::ptrdiff_t>(pos_));
    pos_ = 0;
  }
  buf_.insert(buf_.end(), bytes.begin(), bytes.end());
  if (buf_.size() >= 4) {
    Reader r(ByteView(buf_).first(4));
    if (r.u32("frame length") > max_) throw DecodeError("frame longer than the limit");
  }
}

std::optional<Bytes> FrameDecoder::next() {
  if (buffered() < 4) return std::nullopt;
  Reader r(ByteView(buf_).subspan(pos_, 4));
  const std::uint32_t n = r.u32("frame length");
  if (n > max_) throw DecodeError("frame longer than the limit");
  if (buffered() < 4 + static_cast<std::size_t>(n)) return std::nullopt;
  Bytes msg(buf_.begin() + static_cast<std::ptrdiff_t>(pos_ + 4),
            buf_.begin() + static_cast<std::ptrdiff_t>(pos_ + 4 + n));
  pos_ += 4 + n;
  // The next frame's length, if already buffered, is checked on the next call.
  return msg;
}

}  // namespace pqsm
