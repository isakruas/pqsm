#include "pqsm/net.hpp"

#include <arpa/inet.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>

#include <cerrno>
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
std::uint16_t boundPort(int fd) {
  sockaddr_storage a{};
  socklen_t len = sizeof a;
  if (::getsockname(fd, reinterpret_cast<sockaddr*>(&a), &len) != 0) throw std::runtime_error("getsockname failed");
  if (a.ss_family == AF_INET6) return ntohs(reinterpret_cast<sockaddr_in6*>(&a)->sin6_port);
  return ntohs(reinterpret_cast<sockaddr_in*>(&a)->sin_port);
}
bool waitReadable(int fd, int timeout_ms) {
  pollfd p{fd, POLLIN, 0};
  int r;
  do {
    r = ::poll(&p, 1, timeout_ms);
  } while (r < 0 && errno == EINTR);
  return r > 0;
}
std::string hex8(const NodeId& id) { return toHex(ByteView(id).first(8)); }
}  // namespace

Fd& Fd::operator=(Fd&& o) noexcept {
  if (this != &o) {
    reset();
    fd_ = o.fd_;
    o.fd_ = -1;
  }
  return *this;
}
void Fd::reset() noexcept {
  if (fd_ >= 0) ::close(fd_);
  fd_ = -1;
}

std::vector<SockAddr> resolve(const std::string& host, std::uint16_t port, int socktype, bool passive) {
  addrinfo hints{};
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = socktype;
  hints.ai_flags = passive ? AI_PASSIVE : 0;
  addrinfo* res = nullptr;
  const std::string p = std::to_string(port);
  const int rc = ::getaddrinfo(host.c_str(), p.c_str(), &hints, &res);
  if (rc != 0) throw std::runtime_error("cannot resolve " + host + ": " + ::gai_strerror(rc));
  std::vector<SockAddr> out;
  for (addrinfo* a = res; a; a = a->ai_next) {
    SockAddr s;
    std::memcpy(&s.addr, a->ai_addr, a->ai_addrlen);
    s.len = a->ai_addrlen;
    out.push_back(s);
  }
  ::freeaddrinfo(res);
  if (out.empty()) throw std::runtime_error("no address for " + host);
  return out;
}

std::string addressText(const sockaddr* a) {
  char buf[INET6_ADDRSTRLEN] = "?";
  if (a->sa_family == AF_INET)
    ::inet_ntop(AF_INET, &reinterpret_cast<const sockaddr_in*>(a)->sin_addr, buf, sizeof buf);
  else if (a->sa_family == AF_INET6)
    ::inet_ntop(AF_INET6, &reinterpret_cast<const sockaddr_in6*>(a)->sin6_addr, buf, sizeof buf);
  return buf;
}
std::string addressPortText(const sockaddr* a) {
  std::uint16_t port = a->sa_family == AF_INET6 ? ntohs(reinterpret_cast<const sockaddr_in6*>(a)->sin6_port)
                                                : ntohs(reinterpret_cast<const sockaddr_in*>(a)->sin_port);
  return (a->sa_family == AF_INET6 ? "[" + addressText(a) + "]" : addressText(a)) + ":" + std::to_string(port);
}

void setNonBlocking(int fd) {
  const int fl = ::fcntl(fd, F_GETFL, 0);
  if (fl < 0 || ::fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) throw std::runtime_error("fcntl O_NONBLOCK failed");
}

// -------------------------------------------------------------------- TCP

TcpStream TcpStream::connect(std::uint16_t port, int attempts) {
  for (int i = 0; i < attempts; ++i) {
    Fd fd(::socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0));
    if (fd.get() < 0) throw std::runtime_error("socket failed");
    sockaddr_in a = loopback(port);
    if (::connect(fd.get(), reinterpret_cast<sockaddr*>(&a), sizeof a) == 0) return TcpStream(std::move(fd));
    ::usleep(100000);
  }
  throw std::runtime_error("cannot connect to 127.0.0.1:" + std::to_string(port));
}

TcpStream TcpStream::connectTo(const std::string& host, std::uint16_t port) {
  for (const SockAddr& a : resolve(host, port, SOCK_STREAM)) {
    Fd fd(::socket(a.addr.ss_family, SOCK_STREAM | SOCK_CLOEXEC, 0));
    if (fd.get() < 0) continue;
    if (::connect(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) == 0) return TcpStream(std::move(fd));
  }
  throw std::runtime_error("cannot connect to " + host + ":" + std::to_string(port));
}

void TcpStream::sendMessage(ByteView msg) {
  const Bytes frame = encodeFrame(msg);
  const std::uint8_t* p = frame.data();
  std::size_t n = frame.size();
  while (n) {
    ssize_t k = ::send(fd_.get(), p, n, MSG_NOSIGNAL);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) throw std::runtime_error("send failed");
    p += k;
    n -= static_cast<std::size_t>(k);
  }
}

std::optional<Bytes> TcpStream::receiveMessage(int timeout_ms) {
  for (;;) {
    if (auto m = dec_.next()) return m;
    if (!waitReadable(fd_.get(), timeout_ms)) return std::nullopt;
    std::uint8_t tmp[65536];
    ssize_t k = ::recv(fd_.get(), tmp, sizeof tmp, 0);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) return std::nullopt;
    dec_.feed(ByteView(tmp, static_cast<std::size_t>(k)));
  }
}

TcpListener TcpListener::bind(std::uint16_t port) { return bindTo("127.0.0.1", port); }

TcpListener TcpListener::bindTo(const std::string& host, std::uint16_t port) {
  std::string err = "no address";
  for (const SockAddr& a : resolve(host, port, SOCK_STREAM, true)) {
    Fd fd(::socket(a.addr.ss_family, SOCK_STREAM | SOCK_CLOEXEC, 0));
    if (fd.get() < 0) continue;
    int one = 1;
    ::setsockopt(fd.get(), SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    if (a.addr.ss_family == AF_INET6) ::setsockopt(fd.get(), IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
    if (::bind(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) != 0 || ::listen(fd.get(), 128) != 0) {
      err = std::strerror(errno);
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
  int fd = ::accept4(fd_.get(), reinterpret_cast<sockaddr*>(&a), &len, SOCK_CLOEXEC);
  if (fd < 0) return std::nullopt;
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
    Fd fd(::socket(a.addr.ss_family, SOCK_DGRAM | SOCK_CLOEXEC, 0));
    if (fd.get() < 0) continue;
    int buf = 4 << 20;  // room for several large datagrams
    ::setsockopt(fd.get(), SOL_SOCKET, SO_RCVBUF, &buf, sizeof buf);
    ::setsockopt(fd.get(), SOL_SOCKET, SO_SNDBUF, &buf, sizeof buf);
    int one = 1;
    if (a.addr.ss_family == AF_INET6) ::setsockopt(fd.get(), IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
    if (::bind(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) != 0) continue;
    const std::uint16_t p = boundPort(fd.get());
    return UdpSocket(std::move(fd), p);
  }
  throw std::runtime_error("UDP bind failed on " + host + ":" + std::to_string(port));
}

UdpSocket UdpSocket::forFamily(int family) {
  Fd fd(::socket(family, SOCK_DGRAM | SOCK_CLOEXEC, 0));
  if (fd.get() < 0) throw std::runtime_error("socket failed");
  int buf = 4 << 20;
  ::setsockopt(fd.get(), SOL_SOCKET, SO_SNDBUF, &buf, sizeof buf);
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
  ssize_t k;
  do {
    k = ::sendto(fd_.get(), msg.data(), msg.size(), 0, reinterpret_cast<const sockaddr*>(&to.addr), to.len);
  } while (k < 0 && errno == EINTR);
  if (k != static_cast<ssize_t>(msg.size())) throw std::runtime_error(std::string("sendto failed: ") + std::strerror(errno));
}

std::optional<std::pair<Bytes, std::uint16_t>> UdpSocket::receive(int timeout_ms) {
  if (!waitReadable(fd_.get(), timeout_ms)) return std::nullopt;
  Bytes buf(65536);
  sockaddr_in from{};
  socklen_t len = sizeof from;
  ssize_t k = ::recvfrom(fd_.get(), buf.data(), buf.size(), MSG_DONTWAIT, reinterpret_cast<sockaddr*>(&from), &len);
  if (k < 0) return std::nullopt;
  buf.resize(static_cast<std::size_t>(k));
  return std::make_pair(std::move(buf), ntohs(from.sin_port));
}

std::optional<std::pair<Bytes, std::string>> UdpSocket::receiveFrom() {
  Bytes buf(65536);
  sockaddr_storage from{};
  socklen_t len = sizeof from;
  ssize_t k = ::recvfrom(fd_.get(), buf.data(), buf.size(), MSG_DONTWAIT, reinterpret_cast<sockaddr*>(&from), &len);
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
  setNonBlocking(fd_.get());
}

bool Connection::readSome() {
  std::uint8_t tmp[65536];
  for (int i = 0; i < 16; ++i) {
    ssize_t k = ::recv(fd_.get(), tmp, sizeof tmp, 0);
    if (k == 0) return false;
    if (k < 0) {
      if (errno == EINTR) continue;
      return errno == EAGAIN || errno == EWOULDBLOCK;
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
    ssize_t k = ::send(fd_.get(), out_.data() + out_pos_, out_.size() - out_pos_, MSG_NOSIGNAL);
    if (k < 0) {
      if (errno == EINTR) continue;
      return errno == EAGAIN || errno == EWOULDBLOCK;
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
    Fd fd(::socket(a.addr.ss_family, SOCK_STREAM | SOCK_CLOEXEC, 0));
    if (fd.get() < 0) continue;
    setNonBlocking(fd.get());
    if (::connect(fd.get(), reinterpret_cast<const sockaddr*>(&a.addr), a.len) == 0 || errno == EINPROGRESS) return fd;
    err = std::strerror(errno);
  }
  throw std::runtime_error("cannot connect to " + host + ":" + std::to_string(port) + ": " + err);
}

int connectResult(int fd) {
  int e = 0;
  socklen_t len = sizeof e;
  if (::getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &len) != 0) return errno;
  return e;
}

// ------------------------------------------------------------ RelayServer

RelayServer::RelayServer(Relay& relay, RelayServerOptions opts, Clock clock)
    : relay_(relay), opts_(std::move(opts)), clock_(std::move(clock)) {
  for (const std::string& a : opts_.listen_tcp) {
    auto colon = a.rfind(':');
    if (colon == std::string::npos) throw std::invalid_argument("listen address without port: " + a);
    std::string host = a.substr(0, colon);
    if (host.size() >= 2 && host.front() == '[') host = host.substr(1, host.size() - 2);
    tcp_.push_back(TcpListener::bindTo(host, static_cast<std::uint16_t>(std::stoul(a.substr(colon + 1)))));
    setNonBlocking(tcp_.back().fd());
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

void RelayServer::closeConn(int fd) { conns_.erase(fd); }

bool RelayServer::pollOnce(int timeout_ms, int wake_fd) {
  std::vector<pollfd> pfds;
  for (const TcpListener& l : tcp_) pfds.push_back({l.fd(), POLLIN, 0});
  for (const UdpSocket& u : udp_) pfds.push_back({u.fd(), POLLIN, 0});
  const std::size_t first_conn = pfds.size();
  for (auto& [fd, c] : conns_)
    pfds.push_back({fd, static_cast<short>(POLLIN | (c.c->queuedOutput() ? POLLOUT : 0)), 0});
  const std::size_t wake_index = pfds.size();
  if (wake_fd >= 0) pfds.push_back({wake_fd, POLLIN, 0});
  int r = ::poll(pfds.data(), pfds.size(), timeout_ms);
  if (r < 0 && errno != EINTR) throw std::runtime_error(std::string("poll failed: ") + std::strerror(errno));
  const std::uint64_t now = clock_();
  bool woke = false;
  if (r > 0) {
    std::size_t i = 0;
    for (TcpListener& l : tcp_) {
      if (pfds[i++].revents & POLLIN) {
        while (auto a = l.acceptFd()) {
          if (conns_.size() >= opts_.max_connections) {
            if (log) log("connection from " + a->second + " refused: too many connections");
            continue;
          }
          const int fd = a->first.get();
          Conn c{std::make_unique<Connection>(std::move(a->first), a->second, opts_.max_message_size), {}, false};
          c.session.source = c.c->peer();
          c.c->last_input = now;
          conns_.emplace(fd, std::move(c));
        }
      }
    }
    for (UdpSocket& u : udp_) {
      if (pfds[i++].revents & POLLIN)
        for (int n = 0; n < 256; ++n) {
          auto d = u.receiveFrom();
          if (!d) break;
          process(d->first, Transport::kDatagram, d->second, nullptr);
        }
    }
    for (std::size_t k = first_conn; k < wake_index; ++k) {
      if (!pfds[k].revents) continue;
      const int fd = pfds[k].fd;
      auto it = conns_.find(fd);
      if (it == conns_.end()) continue;
      Conn& c = it->second;
      bool open = true;
      try {
        if (pfds[k].revents & (POLLIN | POLLHUP | POLLERR)) {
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
    if (wake_fd >= 0 && (pfds[wake_index].revents & POLLIN)) woke = true;
  }
  // Writes, slow readers and idle connections.
  std::vector<int> drop;
  for (auto& [fd, c] : conns_) {
    if (!c.c->flush() || c.c->queuedOutput() > opts_.max_output_buffer ||
        (c.close_after_flush && c.c->queuedOutput() == 0) ||
        (opts_.idle_timeout && now >= c.c->last_input + opts_.idle_timeout))
      drop.push_back(fd);
  }
  for (int fd : drop) {
    if (log) log("closing connection " + std::to_string(fd));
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

// ------------------------------------------------------------ unix sockets

Fd listenUnix(const std::string& path) {
  sockaddr_un a{};
  if (path.size() >= sizeof a.sun_path) throw std::runtime_error("control socket path too long: " + path);
  a.sun_family = AF_UNIX;
  std::memcpy(a.sun_path, path.c_str(), path.size() + 1);
  Fd fd(::socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0));
  if (fd.get() < 0) throw std::runtime_error("socket failed");
  ::unlink(path.c_str());  // a stale socket of a previous run (the state lock is held)
  const mode_t old = ::umask(0177);
  const int rc = ::bind(fd.get(), reinterpret_cast<sockaddr*>(&a), sizeof a);
  ::umask(old);
  if (rc != 0 || ::chmod(path.c_str(), 0600) != 0 || ::listen(fd.get(), 16) != 0)
    throw std::runtime_error("cannot listen on " + path + ": " + std::strerror(errno));
  setNonBlocking(fd.get());
  return fd;
}

Fd connectUnix(const std::string& path) {
  sockaddr_un a{};
  if (path.size() >= sizeof a.sun_path) throw std::runtime_error("control socket path too long: " + path);
  a.sun_family = AF_UNIX;
  std::memcpy(a.sun_path, path.c_str(), path.size() + 1);
  Fd fd(::socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0));
  if (fd.get() < 0) throw std::runtime_error("socket failed");
  if (::connect(fd.get(), reinterpret_cast<sockaddr*>(&a), sizeof a) != 0)
    throw std::runtime_error("cannot connect to " + path + " (is the daemon running?): " + std::strerror(errno));
  return fd;
}

long peerUid(int fd) {
  ucred cr{};
  socklen_t len = sizeof cr;
  if (::getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &cr, &len) != 0) return -1;
  return static_cast<long>(cr.uid);
}

}  // namespace pqsm::net
