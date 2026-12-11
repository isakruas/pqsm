// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// "Transport": stream framing and datagrams. Over a stream transport such as
// TCP each PQSM message is preceded by its length as a uint32; over a
// datagram transport such as UDP each datagram carries exactly one message,
// and a message that does not fit in one datagram is sent over a stream.
#pragma once

#include <optional>

#include "pqsm/bytes.hpp"

namespace pqsm {

// How a message reached a relay. A datagram transport that does not verify
// source addresses (UDP) is kDatagram; kVerifiedDatagram is one that does.
enum class Transport : std::uint8_t { kStream, kDatagram, kVerifiedDatagram };

// Largest UDP payload over IPv4 (65535 - 20 - 8).
inline constexpr std::size_t kMaxUdpPayload = 65507;
// Largest frame a stream reader accepts (implementations MUST accept a
// body_length up to 65535 and MAY accept larger ones).
inline constexpr std::size_t kMaxFrameLength = 1u << 20;

// uint32(length) || message.
Bytes encodeFrame(ByteView msg);

// Incremental decoder of a byte stream of frames.
class FrameDecoder {
 public:
  explicit FrameDecoder(std::size_t max_frame = kMaxFrameLength) : max_(max_frame) {}
  // Appends received bytes. Throws DecodeError once a length prefix exceeds
  // the limit (the stream is then unusable).
  void feed(ByteView bytes);
  // The next complete message, if any.
  std::optional<Bytes> next();
  std::size_t buffered() const { return buf_.size() - pos_; }

 private:
  std::size_t max_;
  Bytes buf_;
  std::size_t pos_ = 0;
};

// Whether a message can be sent as one datagram of at most `max_payload` bytes.
inline bool fitsInDatagram(std::size_t msg_len, std::size_t max_payload = kMaxUdpPayload) {
  return msg_len <= max_payload;
}

}  // namespace pqsm
