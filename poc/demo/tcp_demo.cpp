// TCP demo on localhost. Every PQSM message is preceded by its length as a
// uint32 ("Transport").
//   pqsm_tcp relay <port>
//   pqsm_tcp bob   <port> <suite> <nodeid-out-file>
//   pqsm_tcp alice <port> <suite> <bob-nodeid-hex>
// Binding a connection to a NodeID (so the relay can forward Sealed Messages
// to it) is not specified by PQSM; this demo binds a connection to the node
// of the last valid Publish it sent (see README).
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/socket.h>
#include <unistd.h>

#include <csignal>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <stdexcept>
#include <string>

#include "pqsm/node.hpp"
#include "pqsm/relay.hpp"

using namespace pqsm;

namespace {

constexpr std::uint32_t kMaxFrame = 16u << 20;

class Fd {
 public:
  explicit Fd(int fd = -1) : fd_(fd) {}
  Fd(Fd&& o) noexcept : fd_(o.fd_) { o.fd_ = -1; }
  Fd& operator=(Fd&& o) noexcept {
    if (this != &o) {
      reset();
      fd_ = o.fd_;
      o.fd_ = -1;
    }
    return *this;
  }
  Fd(const Fd&) = delete;
  Fd& operator=(const Fd&) = delete;
  ~Fd() { reset(); }
  int get() const { return fd_; }
  void reset() {
    if (fd_ >= 0) ::close(fd_);
    fd_ = -1;
  }

 private:
  int fd_;
};

void writeAll(int fd, const std::uint8_t* p, std::size_t n) {
  while (n) {
    ssize_t k = ::send(fd, p, n, MSG_NOSIGNAL);
    if (k <= 0) throw std::runtime_error("send failed");
    p += k;
    n -= static_cast<std::size_t>(k);
  }
}
void sendFrame(int fd, ByteView msg) {
  Writer w;
  w.u32(static_cast<std::uint32_t>(msg.size()));
  writeAll(fd, w.out.data(), w.out.size());
  writeAll(fd, msg.data(), msg.size());
}
bool readAll(int fd, std::uint8_t* p, std::size_t n) {
  while (n) {
    ssize_t k = ::recv(fd, p, n, 0);
    if (k <= 0) return false;
    p += k;
    n -= static_cast<std::size_t>(k);
  }
  return true;
}
std::optional<Bytes> recvFrame(int fd) {
  std::uint8_t len[4];
  if (!readAll(fd, len, 4)) return std::nullopt;
  std::uint32_t n = (std::uint32_t(len[0]) << 24) | (std::uint32_t(len[1]) << 16) | (std::uint32_t(len[2]) << 8) | len[3];
  if (n > kMaxFrame) throw std::runtime_error("frame too large");
  Bytes b(n);
  if (!readAll(fd, b.data(), n)) return std::nullopt;
  return b;
}

Fd connectTo(int port) {
  for (int attempt = 0; attempt < 100; ++attempt) {
    Fd fd(::socket(AF_INET, SOCK_STREAM, 0));
    sockaddr_in a{};
    a.sin_family = AF_INET;
    a.sin_port = htons(static_cast<std::uint16_t>(port));
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (::connect(fd.get(), reinterpret_cast<sockaddr*>(&a), sizeof a) == 0) return fd;
    ::usleep(100000);
  }
  throw std::runtime_error("cannot connect to relay");
}

// ------------------------------------------------------------------ relay

int runRelay(int port) {
  Fd lst(::socket(AF_INET, SOCK_STREAM, 0));
  int one = 1;
  ::setsockopt(lst.get(), SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(static_cast<std::uint16_t>(port));
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (::bind(lst.get(), reinterpret_cast<sockaddr*>(&a), sizeof a) != 0 || ::listen(lst.get(), 16) != 0)
    throw std::runtime_error("bind/listen failed");
  std::printf("[relay] listening on 127.0.0.1:%d\n", port);
  std::fflush(stdout);
  Relay relay;
  struct Conn {
    Fd fd;
    Bytes buf;
    std::optional<NodeId> bound;
  };
  std::map<int, Conn> conns;
  std::map<NodeId, int> byNode;
  for (;;) {
    std::vector<pollfd> pfds{{lst.get(), POLLIN, 0}};
    for (auto& [fd, c] : conns) pfds.push_back({fd, POLLIN, 0});
    if (::poll(pfds.data(), pfds.size(), -1) < 0) continue;
    if (pfds[0].revents & POLLIN) {
      int fd = ::accept(lst.get(), nullptr, nullptr);
      if (fd >= 0) conns.emplace(fd, Conn{Fd(fd), {}, std::nullopt});
    }
    for (std::size_t i = 1; i < pfds.size(); ++i) {
      if (!(pfds[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
      int fd = pfds[i].fd;
      Conn& c = conns.at(fd);
      std::uint8_t tmp[65536];
      ssize_t k = ::recv(fd, tmp, sizeof tmp, 0);
      if (k <= 0) {
        if (c.bound) {
          relay.setOffline(*c.bound);
          byNode.erase(*c.bound);
        }
        conns.erase(fd);
        continue;
      }
      c.buf.insert(c.buf.end(), tmp, tmp + k);
      while (c.buf.size() >= 4) {
        std::uint32_t n = (std::uint32_t(c.buf[0]) << 24) | (std::uint32_t(c.buf[1]) << 16) |
                          (std::uint32_t(c.buf[2]) << 8) | c.buf[3];
        if (n > kMaxFrame) throw std::runtime_error("frame too large");
        if (c.buf.size() < 4 + n) break;
        Bytes msg(c.buf.begin() + 4, c.buf.begin() + 4 + n);
        c.buf.erase(c.buf.begin(), c.buf.begin() + 4 + n);
        auto res = relay.handle(msg);
        std::printf("[relay] type 0x%02x suite 0x%02x, %zu bytes: %s%s\n", msg.size() > 1 ? msg[1] : 0,
                    msg.size() > 2 ? msg[2] : 0, msg.size(), res.rejected ? "REJECTED " : "", res.reason.c_str());
        if (res.reply) sendFrame(fd, *res.reply);
        if (res.published) {
          const NodeId& nid = res.published->second;
          c.bound = nid;
          byNode[nid] = fd;
          for (auto& m : relay.setOnline(nid)) sendFrame(fd, m);
        }
        for (auto& d : res.deliveries) {
          auto it = byNode.find(d.to);
          if (it != byNode.end()) sendFrame(it->second, d.msg);
        }
        std::fflush(stdout);
      }
    }
  }
}

// ------------------------------------------------------------------ nodes

struct Client {
  Fd fd;
  Node node;
  Suite suite;
  std::string name;
  std::deque<Bytes> sealedQueue;

  Client(int port, Suite s, std::string n, std::size_t otpks)
      : fd(connectTo(port)), node([&] {
          Node::Options o;
          o.suites = {s};
          return o;
        }()),
        suite(s),
        name(std::move(n)) {
    if (otpks) node.addOneTimePrekeys(s, otpks);
    for (const Bytes& m : node.makePublish(s)) sendFrame(fd.get(), m);
  }
  Bytes next(MsgType want) {
    if (want == MsgType::kSealed && !sealedQueue.empty()) {
      Bytes m = std::move(sealedQueue.front());
      sealedQueue.pop_front();
      return m;
    }
    for (;;) {
      auto f = recvFrame(fd.get());
      if (!f) throw std::runtime_error(name + ": connection closed");
      if (f->size() >= 2 && (*f)[1] == static_cast<std::uint8_t>(want)) return *f;
      if (f->size() >= 2 && (*f)[1] == static_cast<std::uint8_t>(MsgType::kSealed)) sealedQueue.push_back(*f);
    }
  }
  ValidBundle fetch(const NodeId& to) {
    sendFrame(fd.get(), node.makeFetch(suite, to));
    auto r = node.processBundle(next(MsgType::kBundle));
    if (auto* e = std::get_if<BundleRejected>(&r)) throw std::runtime_error("bundle rejected: " + e->reason);
    return std::get<ValidBundle>(r);
  }
  void send(ContentType t, const Bytes& content, const NodeId& to) {
    ValidBundle b = fetch(to);
    Bytes m = node.send(t, content, b);
    std::printf("[%s] send content_type %u to %s via %s prekey (%zu bytes)\n", name.c_str(), static_cast<unsigned>(t),
                toHex(ByteView(to).first(4)).c_str(), m[40] == 2 ? "one-time" : "signed", m.size());
    std::fflush(stdout);
    sendFrame(fd.get(), m);
  }
  Accepted receive() {
    Bytes m = next(MsgType::kSealed);
    auto r = node.receive(m);
    if (auto* rj = std::get_if<Rejected>(&r))
      throw std::runtime_error(name + ": rejected at step " + std::to_string(rj->step) + ": " + rj->reason);
    auto a = std::get<Accepted>(r);
    std::printf("[%s] accepted content_type %u from %s, sequence %llu, %zu content bytes\n", name.c_str(),
                static_cast<unsigned>(a.content_type), toHex(ByteView(a.sender).first(4)).c_str(),
                (unsigned long long)a.sequence, a.content.size());
    std::fflush(stdout);
    return a;
  }
};

Suite parseSuite(const char* s) {
  int v = std::atoi(s);
  if (!suiteParams(static_cast<std::uint8_t>(v))) throw std::runtime_error("unsupported suite");
  return static_cast<Suite>(v);
}

int runBob(int port, Suite s, const char* idFile) {
  Client bob(port, s, "bob", 1);
  {
    std::ofstream f(idFile);
    f << toHex(view(bob.node.nodeId(s))) << "\n";
  }
  for (int i = 0; i < 3; ++i) {
    Accepted a = bob.receive();
    if (a.content_type == ContentType::kData) {
      // Acknowledge accepted Data.
      AckContent ack{a.sequence, {}, 0};
      bob.send(ContentType::kAck, encodeAck(ack), a.sender);
    } else if (a.content_type == ContentType::kRequest) {
      DataContent d;
      d.data_id = decodeRequest(a.content).data_id;
      std::string t = "answer from bob";
      d.payload.assign(t.begin(), t.end());
      bob.send(ContentType::kData, encodeData(d), a.sender);
    }  // never acknowledge an Acknowledgment
  }
  std::printf("[bob] done\n");
  return 0;
}

int runAlice(int port, Suite s, const char* bobHex) {
  Client alice(port, s, "alice", 0);
  Bytes raw = fromHex(bobHex);
  if (raw.size() != 32) throw std::runtime_error("bad NodeID");
  NodeId bob;
  std::copy(raw.begin(), raw.end(), bob.begin());
  DataContent d;
  d.data_id[0] = 7;
  std::string t = "hello over TCP";
  d.payload.assign(t.begin(), t.end());
  alice.send(ContentType::kData, encodeData(d), bob);
  Accepted ack = alice.receive();
  if (ack.content_type != ContentType::kAck) throw std::runtime_error("expected Ack");
  RequestContent q;
  q.data_id[0] = 9;
  alice.send(ContentType::kRequest, encodeRequest(q), bob);
  Accepted data = alice.receive();
  if (data.content_type != ContentType::kData || decodeData(data.content).data_id != q.data_id)
    throw std::runtime_error("expected Data answer");
  alice.send(ContentType::kAck, encodeAck(AckContent{data.sequence, {}, 0}), bob);
  std::printf("[alice] done\n");
  return 0;
}

}  // namespace

int main(int argc, char** argv) {
  try {
    std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "relay" && argc == 3) return runRelay(std::atoi(argv[2]));
    if (mode == "bob" && argc == 5) return runBob(std::atoi(argv[2]), parseSuite(argv[3]), argv[4]);
    if (mode == "alice" && argc == 5) return runAlice(std::atoi(argv[2]), parseSuite(argv[3]), argv[4]);
    std::fprintf(stderr, "usage: %s relay <port> | bob <port> <suite> <idfile> | alice <port> <suite> <bob-id>\n", argv[0]);
    return 2;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "error: %s\n", e.what());
    return 1;
  }
}
