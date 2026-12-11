// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Sockets for the "Transport" section: TCP with uint32 length framing,
// UDP with one message per datagram, over IPv4 and IPv6.
#pragma once

#include <atomic>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>

#include "pqsm/os.hpp"
#include "pqsm/relay.hpp"
#include "pqsm/transport.hpp"

namespace pqsm::net {

// An owning socket.
class Fd {
 public:
  explicit Fd(os::Socket fd = os::kInvalidSocket) : fd_(fd) {}
  Fd(Fd&& o) noexcept : fd_(o.fd_) { o.fd_ = os::kInvalidSocket; }
  Fd& operator=(Fd&& o) noexcept;
  Fd(const Fd&) = delete;
  Fd& operator=(const Fd&) = delete;
  ~Fd() { reset(); }
  os::Socket get() const { return fd_; }
  bool valid() const { return fd_ != os::kInvalidSocket; }
  void reset() noexcept;

 private:
  os::Socket fd_;
};

struct SockAddr {
  sockaddr_storage addr{};
  socklen_t len = 0;
};
// getaddrinfo for host:port; throws std::runtime_error if it cannot resolve.
std::vector<SockAddr> resolve(const std::string& host, std::uint16_t port, int socktype, bool passive = false);
// The numeric address of a socket address (without port), for limits and logs.
std::string addressText(const sockaddr* a);
std::string addressPortText(const sockaddr* a);

// ------------------------------------------- blocking helpers (tests, CLI)

// A TCP connection carrying framed PQSM messages.
class TcpStream {
 public:
  // Connects to 127.0.0.1:port, retrying while the listener is not up.
  static TcpStream connect(std::uint16_t port, int attempts = 100);
  static TcpStream connectTo(const std::string& host, std::uint16_t port);
  explicit TcpStream(Fd fd) : fd_(std::move(fd)) {}
  // Sends uint32(length) || msg.
  void sendMessage(ByteView msg);
  // The next message; nullopt when the peer closed the connection or when
  // `timeout_ms` (>= 0) passed. Throws DecodeError on an oversized frame.
  std::optional<Bytes> receiveMessage(int timeout_ms = -1);
  os::Socket fd() const { return fd_.get(); }

 private:
  Fd fd_;
  FrameDecoder dec_;
};

class TcpListener {
 public:
  // Listens on 127.0.0.1:port (0 = any free port).
  static TcpListener bind(std::uint16_t port = 0);
  // Listens on host:port (IPv4 or IPv6; port 0 = any free port).
  static TcpListener bindTo(const std::string& host, std::uint16_t port);
  std::uint16_t port() const { return port_; }
  // Accepts one connection, with TCP keepalive (os::kTcpKeepAlive); nullopt
  // if none is waiting (non-blocking listeners).
  std::optional<std::pair<Fd, std::string>> acceptFd();
  std::optional<TcpStream> accept();
  os::Socket fd() const { return fd_.get(); }

 private:
  TcpListener(Fd fd, std::uint16_t port) : fd_(std::move(fd)), port_(port) {}
  Fd fd_;
  std::uint16_t port_;
};

// A UDP socket; each datagram is exactly one PQSM message.
class UdpSocket {
 public:
  static UdpSocket bind(std::uint16_t port = 0);  // 127.0.0.1
  static UdpSocket bindTo(const std::string& host, std::uint16_t port);
  // An unbound socket of the family of `family` (AF_INET or AF_INET6), for sending.
  static UdpSocket forFamily(int family);
  std::uint16_t port() const { return port_; }
  // Sends `msg` as one datagram to 127.0.0.1:port. Throws std::length_error
  // if it does not fit in a datagram: such a message goes over a stream.
  void sendTo(ByteView msg, std::uint16_t port);
  void sendTo(ByteView msg, const SockAddr& to);
  // The next datagram and the source port; nullopt after `timeout_ms`.
  std::optional<std::pair<Bytes, std::uint16_t>> receive(int timeout_ms);
  // The next datagram and its source address; nullopt if none is waiting.
  std::optional<std::pair<Bytes, std::string>> receiveFrom();
  os::Socket fd() const { return fd_.get(); }

 private:
  UdpSocket(Fd fd, std::uint16_t port) : fd_(std::move(fd)), port_(port) {}
  Fd fd_;
  std::uint16_t port_;
};

// Sends `msg` to a relay as one datagram if it fits, otherwise over the
// stream ("a message that does not fit in one datagram MUST be sent over a
// stream transport"). Returns the transport used.
Transport sendToRelay(UdpSocket& udp, std::uint16_t relay_udp_port, TcpStream& tcp, ByteView msg,
                      std::size_t max_datagram = kMaxUdpPayload);

// ------------------------------------------------- non-blocking connection

// A framed stream connection for an event loop: reads into a FrameDecoder,
// writes from a bounded output buffer.
class Connection {
 public:
  Connection(Fd fd, std::string peer, std::size_t max_frame);
  os::Socket fd() const { return fd_.get(); }
  const std::string& peer() const { return peer_; }
  // Reads what is available; false when the peer closed or on error.
  // Throws DecodeError once a frame exceeds the limit.
  bool readSome();
  std::optional<Bytes> next() { return dec_.next(); }
  void queue(ByteView msg);
  // Writes what the socket takes; false on error.
  bool flush();
  std::size_t queuedOutput() const { return out_.size() - out_pos_; }
  bool connecting = false;  // a client connect in progress
  std::uint64_t last_input = 0;

 private:
  Fd fd_;
  std::string peer_;
  FrameDecoder dec_;
  Bytes out_;
  std::size_t out_pos_ = 0;
};

// Starts a non-blocking TCP connect to host:port (first resolved address
// that accepts the socket), with TCP keepalive (os::kTcpKeepAlive). Throws
// std::runtime_error on failure to start.
Fd connectNonBlocking(const std::string& host, std::uint16_t port);
// The result of a connect once the socket is writable: 0 or an error (os::errorText).
int connectResult(os::Socket fd);

// --------------------------------------------------------------- relay server

struct RelayServerOptions {
  std::vector<std::string> listen_tcp{"127.0.0.1:0"};  // host:port
  std::vector<std::string> listen_udp{"127.0.0.1:0"};
  std::size_t max_connections = 1024;
  std::size_t max_output_buffer = 64u << 20;
  std::uint64_t idle_timeout = 3600;
  std::size_t max_message_size = kMaxFrameLength;
};

// A relay served over TCP and UDP. Every PQSM message goes to Relay::handle
// with the transport it came over and its source address (for the limits),
// so a Fetch, Retrieve Request or Retrieve over UDP is rejected and nothing
// is ever sent to the source of a datagram. The retrieval messages of a TCP
// connection go to Relay::handleRetrieval; a connection whose Retrieve was
// accepted receives later Sealed Messages for its Node Identifier in
// further batches (Relay::pollRetrieval).
class RelayServer {
 public:
  RelayServer(Relay& relay, RelayServerOptions opts, Clock clock = systemNow);
  explicit RelayServer(Relay& relay, std::uint16_t tcp_port = 0, std::uint16_t udp_port = 0);
  std::uint16_t tcpPort() const { return tcp_.empty() ? 0 : tcp_.front().port(); }
  std::uint16_t udpPort() const { return udp_.empty() ? 0 : udp_.front().port(); }
  std::vector<std::uint16_t> tcpPorts() const;
  std::vector<std::uint16_t> udpPorts() const;
  // Waits up to `timeout_ms` for input and processes all of it. Returns
  // true if `wake_fd` (if valid) became readable.
  bool pollOnce(int timeout_ms, os::Socket wake_fd = os::kInvalidSocket);
  void run(const std::atomic<bool>& stop);
  // Flushes what can be written and closes every connection.
  void shutdown();
  std::size_t connections() const { return conns_.size(); }
  // Called with one line per processed message (no secrets: types, sizes,
  // Node Identifiers, reasons).
  std::function<void(const std::string&)> log;

 private:
  struct Conn {
    std::unique_ptr<Connection> c;
    RelaySession session;
    bool close_after_flush = false;
  };
  void process(ByteView msg, Transport t, const std::string& source, Conn* from);
  void closeConn(os::Socket fd);
  void deliver(const Relay::Result& res);
  Relay& relay_;
  RelayServerOptions opts_;
  Clock clock_;
  std::vector<TcpListener> tcp_;
  std::vector<UdpSocket> udp_;
  std::map<os::Socket, Conn> conns_;
};

// ----------------------------------------------------------- local sockets

// A listening local stream socket at `path` that only the user can reach
// (os::listenLocal), replacing a stale one.
Fd listenLocal(const std::string& path);
Fd connectLocal(const std::string& path);

}  // namespace pqsm::net
