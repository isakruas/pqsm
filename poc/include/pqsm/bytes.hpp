// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Byte strings, big-endian codecs and secret-holding buffers.
#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace pqsm {

using Bytes = std::vector<std::uint8_t>;
using ByteView = std::span<const std::uint8_t>;
using NodeId = std::array<std::uint8_t, 32>;

inline constexpr NodeId kZeroId{};

// Overwrites memory so that the compiler cannot elide it.
void cleanse(void* p, std::size_t n) noexcept;

// A byte buffer for secret material: wiped on destruction and on move-from.
class SecretBytes {
 public:
  SecretBytes() = default;
  explicit SecretBytes(std::size_t n) : v_(n) {}
  explicit SecretBytes(ByteView b) : v_(b.begin(), b.end()) {}
  SecretBytes(const SecretBytes&) = delete;
  SecretBytes& operator=(const SecretBytes&) = delete;
  SecretBytes(SecretBytes&& o) noexcept : v_(std::move(o.v_)) { o.v_.clear(); }
  SecretBytes& operator=(SecretBytes&& o) noexcept {
    if (this != &o) {
      wipe();
      v_ = std::move(o.v_);
      o.v_.clear();
    }
    return *this;
  }
  ~SecretBytes() { wipe(); }

  std::uint8_t* data() noexcept { return v_.data(); }
  const std::uint8_t* data() const noexcept { return v_.data(); }
  std::size_t size() const noexcept { return v_.size(); }
  void resize(std::size_t n) {  // only shrinks in practice; wipes the tail
    if (n < v_.size()) cleanse(v_.data() + n, v_.size() - n);
    v_.resize(n);
  }
  ByteView view() const noexcept { return {v_.data(), v_.size()}; }
  void wipe() noexcept {
    if (!v_.empty()) cleanse(v_.data(), v_.size());
    v_.clear();
  }

 private:
  std::vector<std::uint8_t> v_;
};

// Error raised by every decoder; the message names the violated rule.
struct DecodeError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

// Appends big-endian fields.
class Writer {
 public:
  Bytes out;
  Writer& u8(std::uint8_t v) {
    out.push_back(v);
    return *this;
  }
  Writer& u16(std::uint16_t v) { return be(v, 2); }
  Writer& u32(std::uint32_t v) { return be(v, 4); }
  Writer& u64(std::uint64_t v) { return be(v, 8); }
  Writer& raw(ByteView b) {
    out.insert(out.end(), b.begin(), b.end());
    return *this;
  }
  Writer& str(std::string_view s) {
    out.insert(out.end(), s.begin(), s.end());
    return *this;
  }

 private:
  Writer& be(std::uint64_t v, int n) {
    for (int i = n - 1; i >= 0; --i) out.push_back(static_cast<std::uint8_t>(v >> (8 * i)));
    return *this;
  }
};

// Reads big-endian fields; every read is bounds checked.
class Reader {
 public:
  explicit Reader(ByteView b) : b_(b) {}
  std::size_t remaining() const noexcept { return b_.size() - pos_; }
  std::size_t position() const noexcept { return pos_; }
  std::uint8_t u8(const char* what) { return static_cast<std::uint8_t>(be(1, what)); }
  std::uint16_t u16(const char* what) { return static_cast<std::uint16_t>(be(2, what)); }
  std::uint32_t u32(const char* what) { return static_cast<std::uint32_t>(be(4, what)); }
  std::uint64_t u64(const char* what) { return be(8, what); }
  ByteView take(std::size_t n, const char* what) {
    need(n, what);
    ByteView r = b_.subspan(pos_, n);
    pos_ += n;
    return r;
  }
  Bytes bytes(std::size_t n, const char* what) {
    ByteView v = take(n, what);
    return Bytes(v.begin(), v.end());
  }
  NodeId id(const char* what) {
    NodeId r;
    ByteView v = take(32, what);
    std::copy(v.begin(), v.end(), r.begin());
    return r;
  }
  void expectEnd(const char* what) const {
    if (remaining() != 0) throw DecodeError(std::string("trailing bytes after ") + what);
  }

 private:
  void need(std::size_t n, const char* what) const {
    if (remaining() < n) throw DecodeError(std::string("truncated ") + what);
  }
  std::uint64_t be(int n, const char* what) {
    need(static_cast<std::size_t>(n), what);
    std::uint64_t v = 0;
    for (int i = 0; i < n; ++i) v = (v << 8) | b_[pos_++];
    return v;
  }
  ByteView b_;
  std::size_t pos_ = 0;
};

std::string toHex(ByteView b);
Bytes fromHex(std::string_view h);  // throws std::invalid_argument
inline ByteView view(const NodeId& id) { return {id.data(), id.size()}; }
inline ByteView view(std::string_view s) {
  return {reinterpret_cast<const std::uint8_t*>(s.data()), s.size()};
}

}  // namespace pqsm
