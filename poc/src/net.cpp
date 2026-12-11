// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
#include "pqsm/net.hpp"

#include <cstring>
#include <stdexcept>
#include <vector>

#include "pqsm/crypto.hpp"

namespace pqsm::net {

namespace {
sockaddr_in loopback(std::uint16_t port) {
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(port);
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  return a;
}
std::uint16_t boundPort(os::Socket fd) {
  sockaddr_storage a{};
  socklen_t len = sizeof a;
  if (::getsockname(fd, reinterpret_cast<sockaddr*>(&a), &len) != 0) throw std::runtime_error("getsockname failed");
  if (a.ss_family == AF_INET6) return ntohs(reinterpret_cast<sockaddr_in6*>(&a)->sin6_port);
  return ntohs(reinterpret_cast<sockaddr_in*>(&a)->sin_port);
}
bool waitReadable(os::Socket fd, int timeout_ms) {
  os::PollFd p{fd, os::kPollIn, 0};
  return os::poll(&p, 1, timeout_ms) > 0;
}
std::string lastError() { return os::errorText(os::socketError()); }
std::string hex8(const NodeId& id) { return toHex(ByteView(id).first(8)); }
}  // namespace

Fd& Fd::operator=(Fd&& o) noexcept {
  if (this != &o) {
    reset();
    fd_ = o.fd_;
    o.fd_ = os::kInvalidSocket;
  }
  return *this;
}
void Fd::reset() noexcept {
  os::closeSocket(fd_);
  fd_ = os::kInvalidSocket;
}

std::vector<SockAddr> resolve(const std::string& host, std::uint16_t port, int socktype, bool passive) {
  addrinfo hints{};
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = socktype;
  hints.ai_flags = passive ? AI_PASSIVE : 0;
  addrinfo* res = nullptr;
  const std::string p = std::to_string(port);
  os::initSockets();
  const int rc = ::getaddrinfo(host.c_str(), p.c_str(), &hints, &res);
  if (rc != 0) throw std::runtime_error("cannot resolve " + host + ": " + ::gai_strerror(rc));
  std::vector<SockAddr> out;
  for (addrinfo* a = res; a; a = a->ai_next) {
    SockAddr s;
    std::memcpy(&s.addr, a->ai_addr, a->ai_addrlen);
    s.len = static_cast<socklen_t>(a->ai_addrlen);
    out.push_back(s);
  }
  ::freeaddrinfo(res);
  if (out.empty()) throw std::runtime_error("no address for " + host);
  return out;
}

std::string addressText(const sockaddr* a) { return os::addressText(a); }
std::string addressPortText(const sockaddr* a) {
  std::uint16_t port = a->sa_family == AF_INET6 ? ntohs(reinterpret_cast<const sockaddr_in6*>(a)->sin6_port)
                                                : ntohs(reinterpret_cast<const sockaddr_in*>(a)->sin_port);
  return (a->sa_family == AF_INET6 ? "[" + addressText(a) + "]" : addressText(a)) + ":" + std::to_string(port);
}

// -------------------------------------------------------------------- TCP

TcpStream TcpStream::connect(std::uint16_t port, int attempts) {
  for (int i = 0; i < attempts; ++i) {
    Fd fd(os::openSocket(AF_INET, SOCK_STREAM));
    if (!fd.valid()) throw std::runtime_error("socket failed: " + lastError());
    sockaddr_in a = loopback(port);
    if (::connect(fd.get(), reinterpret_cast<sockaddr*>(&a), sizeof a) == 0) return TcpStream(std::move(fd));
    os::sleepMs(100);
  }
  throw std::runtime_error("cannot connect to 127.0.0.1:" + std::to_string(port));
}

TcpStream TcpStream::connectTo(const std::string& host, std::uint16_t port) {
  for (const SockAddr& a : resolve(host, port, SOCK_STREAM)) {
    Fd fd(os::openSocket(a.addr.ss_family, SOCK_STREAM));
    if (!fd.valid()) continue;
    if (::connect(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) == 0) return TcpStream(std::move(fd));
  }
  throw std::runtime_error("cannot connect to " + host + ":" + std::to_string(port));
}

void TcpStream::sendMessage(ByteView msg) {
  const Bytes frame = encodeFrame(msg);
  const std::uint8_t* p = frame.data();
  std::size_t n = frame.size();
  while (n) {
    const std::ptrdiff_t k = os::sendSome(fd_.get(), p, n);
    if (k < 0 && os::isInterrupted(os::socketError())) continue;
    if (k <= 0) throw std::runtime_error("send failed: " + lastError());
    p += k;
    n -= static_cast<std::size_t>(k);
  }
}

std::optional<Bytes> TcpStream::receiveMessage(int timeout_ms) {
  for (;;) {
    if (auto m = dec_.next()) return m;
    if (!waitReadable(fd_.get(), timeout_ms)) return std::nullopt;
    std::uint8_t tmp[65536];
    const std::ptrdiff_t k = os::recvSome(fd_.get(), tmp, sizeof tmp);
    if (k < 0 && os::isInterrupted(os::socketError())) continue;
    if (k <= 0) return std::nullopt;
    dec_.feed(ByteView(tmp, static_cast<std::size_t>(k)));
  }
}

TcpListener TcpListener::bind(std::uint16_t port) { return bindTo("127.0.0.1", port); }

TcpListener TcpListener::bindTo(const std::string& host, std::uint16_t port) {
  std::string err = "no address";
  for (const SockAddr& a : resolve(host, port, SOCK_STREAM, true)) {
    Fd fd(os::openSocket(a.addr.ss_family, SOCK_STREAM));
    if (!fd.valid()) continue;
    os::setReuseAddress(fd.get());
    if (a.addr.ss_family == AF_INET6) os::setIntOption(fd.get(), IPPROTO_IPV6, IPV6_V6ONLY, 1);
    if (::bind(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) != 0 || ::listen(fd.get(), 128) != 0) {
      err = lastError();
      continue;
    }
    const std::uint16_t p = boundPort(fd.get());
    return TcpListener(std::move(fd), p);
  }
  throw std::runtime_error("TCP bind/listen failed on " + host + ":" + std::to_string(port) + ": " + err);
}

std::optional<std::pair<Fd, std::string>> TcpListener::acceptFd() {
  sockaddr_storage a{};
  socklen_t len = sizeof a;
  const os::Socket fd = os::acceptSocket(fd_.get(), reinterpret_cast<sockaddr*>(&a), &len);
  if (fd == os::kInvalidSocket) return std::nullopt;
  os::setKeepAlive(fd, os::kTcpKeepAlive);
  return std::make_pair(Fd(fd), addressText(reinterpret_cast<sockaddr*>(&a)));
}

std::optional<TcpStream> TcpListener::accept() {
  auto r = acceptFd();
  if (!r) return std::nullopt;
  return TcpStream(std::move(r->first));
}

// -------------------------------------------------------------------- UDP

UdpSocket UdpSocket::bind(std::uint16_t port) { return bindTo("127.0.0.1", port); }

UdpSocket UdpSocket::bindTo(const std::string& host, std::uint16_t port) {
  for (const SockAddr& a : resolve(host, port, SOCK_DGRAM, true)) {
    Fd fd(os::openSocket(a.addr.ss_family, SOCK_DGRAM));
    if (!fd.valid()) continue;
    os::setIntOption(fd.get(), SOL_SOCKET, SO_RCVBUF, 4 << 20);  // room for several large datagrams
    os::setIntOption(fd.get(), SOL_SOCKET, SO_SNDBUF, 4 << 20);
    if (a.addr.ss_family == AF_INET6) os::setIntOption(fd.get(), IPPROTO_IPV6, IPV6_V6ONLY, 1);
    if (::bind(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) != 0) continue;
    const std::uint16_t p = boundPort(fd.get());
    return UdpSocket(std::move(fd), p);
  }
  throw std::runtime_error("UDP bind failed on " + host + ":" + std::to_string(port));
}

UdpSocket UdpSocket::forFamily(int family) {
  Fd fd(os::openSocket(family, SOCK_DGRAM));
  if (!fd.valid()) throw std::runtime_error("socket failed: " + lastError());
  os::setIntOption(fd.get(), SOL_SOCKET, SO_SNDBUF, 4 << 20);
  return UdpSocket(std::move(fd), 0);
}

void UdpSocket::sendTo(ByteView msg, std::uint16_t port) {
  sockaddr_in a = loopback(port);
  SockAddr s;
  std::memcpy(&s.addr, &a, sizeof a);
  s.len = sizeof a;
  sendTo(msg, s);
}

void UdpSocket::sendTo(ByteView msg, const SockAddr& to) {
  // Each datagram carries exactly one PQSM message.
  if (!fitsInDatagram(msg.size())) throw std::length_error("message does not fit in one datagram");
  std::ptrdiff_t k;
  do {
    k = os::sendTo(fd_.get(), msg.data(), msg.size(), reinterpret_cast<const sockaddr*>(&to.addr), to.len);
  } while (k < 0 && os::isInterrupted(os::socketError()));
  if (k != static_cast<std::ptrdiff_t>(msg.size())) throw std::runtime_error("sendto failed: " + lastError());
}

std::optional<std::pair<Bytes, std::uint16_t>> UdpSocket::receive(int timeout_ms) {
  if (!waitReadable(fd_.get(), timeout_ms)) return std::nullopt;
  Bytes buf(65536);
  sockaddr_in from{};
  socklen_t len = sizeof from;
  const std::ptrdiff_t k = os::recvFrom(fd_.get(), buf.data(), buf.size(), reinterpret_cast<sockaddr*>(&from), &len, true);
  if (k < 0) return std::nullopt;
  buf.resize(static_cast<std::size_t>(k));
  return std::make_pair(std::move(buf), ntohs(from.sin_port));
}

std::optional<std::pair<Bytes, std::string>> UdpSocket::receiveFrom() {
  Bytes buf(65536);
  sockaddr_storage from{};
  socklen_t len = sizeof from;
  const std::ptrdiff_t k = os::recvFrom(fd_.get(), buf.data(), buf.size(), reinterpret_cast<sockaddr*>(&from), &len, true);
  if (k < 0) return std::nullopt;
  buf.resize(static_cast<std::size_t>(k));
  return std::make_pair(std::move(buf), addressText(reinterpret_cast<sockaddr*>(&from)));
}

Transport sendToRelay(UdpSocket& udp, std::uint16_t relay_udp_port, TcpStream& tcp, ByteView msg,
                      std::size_t max_datagram) {
  if (fitsInDatagram(msg.size(), max_datagram)) {
    udp.sendTo(msg, relay_udp_port);
    return Transport::kDatagram;
  }
  tcp.sendMessage(msg);
  return Transport::kStream;
}

// ------------------------------------------------------------- Connection

Connection::Connection(Fd fd, std::string peer, std::size_t max_frame)
    : fd_(std::move(fd)), peer_(std::move(peer)), dec_(max_frame) {
  os::setNonBlocking(fd_.get());
}

bool Connection::readSome() {
  std::uint8_t tmp[65536];
  for (int i = 0; i < 16; ++i) {
    const std::ptrdiff_t k = os::recvSome(fd_.get(), tmp, sizeof tmp);
    if (k == 0) return false;
    if (k < 0) {
      const int e = os::socketError();
      if (os::isInterrupted(e)) continue;
      return os::isWouldBlock(e);
    }
    dec_.feed(ByteView(tmp, static_cast<std::size_t>(k)));
    if (static_cast<std::size_t>(k) < sizeof tmp) break;
  }
  return true;
}

void Connection::queue(ByteView msg) {
  if (out_pos_ > 0 && out_pos_ == out_.size()) {
    out_.clear();
    out_pos_ = 0;
  }
  const Bytes f = encodeFrame(msg);
  out_.insert(out_.end(), f.begin(), f.end());
}

bool Connection::flush() {
  while (out_pos_ < out_.size()) {
    const std::ptrdiff_t k = os::sendSome(fd_.get(), out_.data() + out_pos_, out_.size() - out_pos_);
    if (k < 0) {
      const int e = os::socketError();
      if (os::isInterrupted(e)) continue;
      return os::isWouldBlock(e);
    }
    out_pos_ += static_cast<std::size_t>(k);
  }
  out_.clear();
  out_pos_ = 0;
  return true;
}

Fd connectNonBlocking(const std::string& host, std::uint16_t port) {
  std::string err = "no address";
  for (const SockAddr& a : resolve(host, port, SOCK_STREAM)) {
    Fd fd(os::openSocket(a.addr.ss_family, SOCK_STREAM));
    if (!fd.valid()) continue;
    os::setNonBlocking(fd.get());
    os::setKeepAlive(fd.get(), os::kTcpKeepAlive);
    if (::connect(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) == 0 ||
        os::isInProgress(os::socketError()))
      return fd;
    err = lastError();
  }
  throw std::runtime_error("cannot connect to " + host + ":" + std::to_string(port) + ": " + err);
}

int connectResult(os::Socket fd) { return os::pendingError(fd); }

// ------------------------------------------------------------ RelayServer

RelayServer::RelayServer(Relay& relay, RelayServerOptions opts, Clock clock)
    : relay_(relay), opts_(std::move(opts)), clock_(std::move(clock)) {
  for (const std::string& a : opts_.listen_tcp) {
    auto colon = a.rfind(':');
    if (colon == std::string::npos) throw std::invalid_argument("listen address without port: " + a);
    std::string host = a.substr(0, colon);
    if (host.size() >= 2 && host.front() == '[') host = host.substr(1, host.size() - 2);
    tcp_.push_back(TcpListener::bindTo(host, static_cast<std::uint16_t>(std::stoul(a.substr(colon + 1)))));
    os::setNonBlocking(tcp_.back().fd());
  }
  for (const std::string& a : opts_.listen_udp) {
    auto colon = a.rfind(':');
    if (colon == std::string::npos) throw std::invalid_argument("listen address without port: " + a);
    std::string host = a.substr(0, colon);
    if (host.size() >= 2 && host.front() == '[') host = host.substr(1, host.size() - 2);
    udp_.push_back(UdpSocket::bindTo(host, static_cast<std::uint16_t>(std::stoul(a.substr(colon + 1)))));
  }
}

RelayServer::RelayServer(Relay& relay, std::uint16_t tcp_port, std::uint16_t udp_port)
    : RelayServer(relay, RelayServerOptions{{"127.0.0.1:" + std::to_string(tcp_port)},
                                            {"127.0.0.1:" + std::to_string(udp_port)}, 1024, 64u << 20, 3600,
                                            kMaxFrameLength}) {}

std::vector<std::uint16_t> RelayServer::tcpPorts() const {
  std::vector<std::uint16_t> out;
  for (const TcpListener& l : tcp_) out.push_back(l.port());
  return out;
}
std::vector<std::uint16_t> RelayServer::udpPorts() const {
  std::vector<std::uint16_t> out;
  for (const UdpSocket& u : udp_) out.push_back(u.port());
  return out;
}

void RelayServer::deliver(const Relay::Result& res) {
  if (!res.stored_for) return;
  // Connections retrieving for the receiver get the message in a later
  // batch, once the previous batch is acknowledged.
  for (auto& [fd, c] : conns_) {
    if (!c.session.retrieving || c.session.node_id != *res.stored_for || c.close_after_flush) continue;
    std::vector<Bytes> frames = relay_.pollRetrieval(c.session);
    for (const Bytes& f : frames) c.c->queue(f);
    if (log && !frames.empty())
      log("  batch of " + std::to_string(frames.size() - 1) + " message(s) to " + hex8(*res.stored_for) + " on " +
          c.c->peer());
  }
}

void RelayServer::process(ByteView msg, Transport t, const std::string& source, Conn* from) {
  if (from && Relay::isRetrievalMessage(msg)) {
    Relay::RetrievalOutput out = relay_.handleRetrieval(from->session, msg);
    if (log)
      log("tcp " + source + " retrieval message type 0x" + toHex(msg.subspan(1, 1)) + ": " + out.reason + " (" +
          std::to_string(out.frames.size()) + " message(s) back" + (out.close ? ", closing" : "") + ")");
    for (const Bytes& f : out.frames) from->c->queue(f);
    if (out.close) from->close_after_flush = true;
    return;
  }
  Relay::Result res = relay_.handle(msg, t, source);
  if (log) {
    auto byteAt = [&](std::size_t i) { return i < msg.size() ? toHex(msg.subspan(i, 1)) : std::string("--"); };
    log(std::string(t == Transport::kStream ? "tcp " : "udp ") + source + " type 0x" + byteAt(1) + " suite 0x" +
        byteAt(2) + ", " + std::to_string(msg.size()) + " bytes: " + (res.rejected ? "REJECTED " : "") + res.reason);
  }
  // Only a Fetch has an answer to where the message came from, and the relay
  // accepts a Fetch only over the stream.
  if (from) {
    if (res.reply) from->c->queue(*res.reply);
    for (const Bytes& m : res.retirement) from->c->queue(m);
  }
  deliver(res);
}

void RelayServer::closeConn(os::Socket fd) { conns_.erase(fd); }

bool RelayServer::pollOnce(int timeout_ms, os::Socket wake_fd) {
  std::vector<os::PollFd> pfds;
  for (const TcpListener& l : tcp_) pfds.push_back({l.fd(), os::kPollIn, 0});
  for (const UdpSocket& u : udp_) pfds.push_back({u.fd(), os::kPollIn, 0});
  const std::size_t first_conn = pfds.size();
  for (auto& [fd, c] : conns_)
    pfds.push_back({fd, static_cast<short>(os::kPollIn | (c.c->queuedOutput() ? os::kPollOut : 0)), 0});
  const std::size_t wake_index = pfds.size();
  const bool has_wake = wake_fd != os::kInvalidSocket;
  if (has_wake) pfds.push_back({wake_fd, os::kPollIn, 0});
  const int r = os::poll(pfds.data(), pfds.size(), timeout_ms);
  if (r < 0) throw std::runtime_error("poll failed: " + lastError());
  const std::uint64_t now = clock_();
  bool woke = false;
  if (r > 0) {
    std::size_t i = 0;
    for (TcpListener& l : tcp_) {
      if (pfds[i++].revents & os::kPollIn) {
        while (auto a = l.acceptFd()) {
          if (conns_.size() >= opts_.max_connections) {
            if (log) log("connection from " + a->second + " refused: too many connections");
            continue;
          }
          const os::Socket fd = a->first.get();
          Conn c{std::make_unique<Connection>(std::move(a->first), a->second, opts_.max_message_size), {}, false};
          c.session.source = c.c->peer();
          c.c->last_input = now;
          conns_.emplace(fd, std::move(c));
        }
      }
    }
    for (UdpSocket& u : udp_) {
      if (pfds[i++].revents & os::kPollIn)
        for (int n = 0; n < 256; ++n) {
          auto d = u.receiveFrom();
          if (!d) break;
          process(d->first, Transport::kDatagram, d->second, nullptr);
        }
    }
    for (std::size_t k = first_conn; k < wake_index; ++k) {
      if (!pfds[k].revents) continue;
      const os::Socket fd = pfds[k].fd;
      auto it = conns_.find(fd);
      if (it == conns_.end()) continue;
      Conn& c = it->second;
      bool open = true;
      try {
        if (pfds[k].revents & (os::kPollIn | os::kPollHup | os::kPollErr)) {
          open = c.c->readSome();
          c.c->last_input = now;
          // Nothing more is read from a connection that is being closed.
          while (!c.close_after_flush) {
            auto m = c.c->next();
            if (!m) break;
            process(*m, Transport::kStream, c.c->peer(), &c);
          }
        }
      } catch (const DecodeError& e) {
        if (log) log("tcp " + c.c->peer() + ": closing the connection: " + e.what());
        open = false;
      }
      if (!open) closeConn(fd);
    }
    if (has_wake && (pfds[wake_index].revents & os::kPollIn)) woke = true;
  }
  // Writes, slow readers and idle connections.
  std::vector<os::Socket> drop;
  for (auto& [fd, c] : conns_) {
    if (!c.c->flush() || c.c->queuedOutput() > opts_.max_output_buffer ||
        (c.close_after_flush && c.c->queuedOutput() == 0) ||
        (opts_.idle_timeout && now >= c.c->last_input + opts_.idle_timeout))
      drop.push_back(fd);
  }
  for (os::Socket fd : drop) {
    if (log) log("closing connection to " + conns_.at(fd).c->peer());
    closeConn(fd);
  }
  return woke;
}

void RelayServer::run(const std::atomic<bool>& stop) {
  while (!stop.load()) pollOnce(50);
}

void RelayServer::shutdown() {
  for (auto& [fd, c] : conns_) c.c->flush();
  conns_.clear();
}

// ----------------------------------------------------------- local sockets

Fd listenLocal(const std::string& path) { return Fd(os::listenLocal(path)); }
Fd connectLocal(const std::string& path) { return Fd(os::connectLocal(path)); }

}  // namespace pqsm::net
