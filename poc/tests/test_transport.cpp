// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// "Transport": uint32 framing over a stream, one message per datagram, a
// message too large for a datagram goes over a stream, a relay rejects a
// Fetch received over a datagram transport that does not verify source
// addresses. Also the message sizes that section states, computed from real
// messages, and the POSIX TCP/UDP transport on 127.0.0.1.
#include <algorithm>
#include <functional>

#include "fixture.hpp"
#include "pqsm/net.hpp"
#include "pqsm/transport.hpp"

using namespace pqsm;
using namespace fx;

// ------------------------------------------------------------- framing

TEST("stream framing: uint32 length || message") {
  const Bytes msg{1, 2, 3};
  CHECK(encodeFrame(msg) == (Bytes{0, 0, 0, 3, 1, 2, 3}));
  CHECK(encodeFrame(Bytes{}) == (Bytes{0, 0, 0, 0}));
  Bytes big(70000, 7);
  Bytes f = encodeFrame(big);
  CHECK(f.size() == 70004 && f[0] == 0 && f[1] == 0x01 && f[2] == 0x11 && f[3] == 0x70);
}

TEST("FrameDecoder: byte by byte, several frames in one read, empty frame, oversize prefix") {
  const Bytes a(10, 0xaa), b(300, 0xbb);
  Bytes stream = encodeFrame(a);
  Bytes fb = encodeFrame(b), fe = encodeFrame(Bytes{});
  stream.insert(stream.end(), fb.begin(), fb.end());
  stream.insert(stream.end(), fe.begin(), fe.end());
  // One byte at a time.
  {
    FrameDecoder d;
    std::vector<Bytes> out;
    for (std::uint8_t byte : stream) {
      d.feed(ByteView(&byte, 1));
      while (auto m = d.next()) out.push_back(*m);
    }
    CHECK(out == (std::vector<Bytes>{a, b, Bytes{}}) && d.buffered() == 0);
  }
  // All at once.
  {
    FrameDecoder d;
    d.feed(stream);
    CHECK(d.next() == a && d.next() == b && d.next() == Bytes{} && !d.next());
  }
  // Incomplete: nothing until the last byte arrives.
  {
    FrameDecoder d;
    d.feed(ByteView(fb).first(fb.size() - 1));
    CHECK(!d.next() && d.buffered() == fb.size() - 1);
    d.feed(ByteView(fb).last(1));
    CHECK(d.next() == b);
  }
  // A length prefix above the limit: the stream is rejected.
  {
    FrameDecoder d(1000);
    CHECK_THROWS(d.feed(encodeFrame(Bytes(1001, 0))));
    FrameDecoder ok(1000);
    ok.feed(encodeFrame(Bytes(1000, 0)));
    CHECK(ok.next()->size() == 1000);
  }
  // Implementations accept body_length up to 65535: a frame of 8 + 65535 bytes.
  {
    FrameDecoder d;
    Bytes m(8 + 65535, 1);
    d.feed(encodeFrame(m));
    CHECK(d.next() == m);
  }
}

TEST("datagram: a message fits if it is at most the payload limit") {
  CHECK(fitsInDatagram(kMaxUdpPayload) && !fitsInDatagram(kMaxUdpPayload + 1));
  CHECK(fitsInDatagram(1322, 1400) && !fitsInDatagram(6583, 1400));
}

// --------------------------------------------- sizes stated in "Transport"

TEST("sizes: Fetch 40; Bundle 1334..11197; Sealed Message at least 1322 / 6583; Retirement answer up to 43564") {
  const Suite s1 = Suite::kEd25519_XWing, s2 = Suite::kMlDsa65Ed25519_XWing;
  World w;
  auto alice = w.node("alice"), bob = w.node("bob");
  for (Suite s : kSuites) CHECK(encodeFetch(s, NodeId{}).size() == 40);
  // Smallest Bundle: suite 0x01 without one-time prekey. Largest: suite 0x02 with one.
  w.publish(*bob, s1);
  const Bytes small = w.fetch(s1, bob->nodeId(s1));
  bob->addOneTimePrekeys(s2, 1);
  w.publish(*bob, s2);
  const Bytes large = w.fetch(s2, bob->nodeId(s2));
  CHECK(small.size() == 1334);
  CHECK(large.size() == 11197);
  // Smallest Sealed Messages: empty content (an Acknowledgment is the shortest
  // real content; content_length 0 is the bound of the formula).
  CHECK(8 + 37 + 1120 + 16 + 45 + params(s1).Nik + params(s1).Nsig == 1322);
  CHECK(8 + 37 + 1120 + 16 + 45 + params(s2).Nik + params(s2).Nsig == 6583);
  for (Suite s : kSuites) {
    const std::size_t min = s == s1 ? 1322 : 6583;
    ValidBundle b = w.bundle(*alice, s, *bob);
    Bytes ack = alice->send(ContentType::kAck, encodeAck(AckContent{1, {}, 0}), b);
    CHECK(ack.size() == min + 41);  // content of an Acknowledgment: 41 bytes
    CHECK(ack.size() > min);
  }
  // Largest Fetch answer for a retired identity: two conflicting Rotations of
  // suite 0x02 with 16384-byte successors.
  Identity a = identityFor("alice", s2);
  const Bytes r1 = rawRotation(a, s2, 0x09, NodeId{1}, Bytes(kMaxSuccessorLength, 1));
  const Bytes r2 = rawRotation(a, s2, 0x09, NodeId{2}, Bytes(kMaxSuccessorLength, 2));
  CHECK(w.relay.handle(r1).retired && w.relay.handle(r2).retired);
  auto f = w.relay.handle(encodeFetch(s2, computeNodeId(s2, a.publicKey())));
  std::size_t total = 0;
  for (const Bytes& m : f.retirement) total += m.size();
  CHECK(f.retirement.size() == 2 && total == 43564);
  // A Revocation is the shortest Retirement message.
  CHECK(revocationOf(identityFor("alice", s1), s1).size() == 8 + 32 + 64);
}

// ------------------------------------------- the relay and the transport

TEST("relay: a Fetch over a datagram transport without source verification is rejected; over a stream it is answered") {
  for (Suite s : kSuites) {
    World w;
    auto bob = w.node("bob");
    w.publish(*bob, s);
    const Bytes fetch = encodeFetch(s, bob->nodeId(s));
    auto d = w.relay.handle(fetch, Transport::kDatagram);
    CHECK(d.rejected && !d.reply && d.retirement.empty());
    CHECK(d.reason == "Fetch over a datagram transport that does not verify source addresses");
    CHECK(w.relay.handle(fetch, Transport::kStream).reply.has_value());
    CHECK(w.relay.handle(fetch, Transport::kVerifiedDatagram).reply.has_value());
    // Also for a retired identity: no Retirement messages over the datagram.
    Bytes rev = bob->signRevocation(s);
    CHECK(w.relay.handle(rev, Transport::kDatagram).retired.has_value());  // other messages are accepted
    auto d2 = w.relay.handle(fetch, Transport::kDatagram);
    CHECK(d2.rejected && d2.retirement.empty());
    CHECK(w.relay.handle(fetch, Transport::kStream).retirement == std::vector<Bytes>{rev});
  }
}

TEST("relay: every message other than a Fetch is handled the same over a datagram and over a stream") {
  for (Suite s : kSuites) {
    World w1, w2;
    auto alice = w1.node("alice"), bob = w1.node("bob");
    bob->addOneTimePrekeys(s, 1);
    const std::vector<Bytes> pub = bob->makePublish(s);
    w1.publish(*bob, s);
    ValidBundle b = w1.bundle(*alice, s, *bob);
    const Bytes sealed = alice->send(ContentType::kData, dataContent("x"), b);
    const Bytes rev = alice->signRevocation(s);
    Relay over_stream([n = w1.now] { return *n; }), over_dgram([n = w1.now] { return *n; });
    for (const Bytes& m : {pub.front(), sealed, rev, sealed}) {
      auto a = over_stream.handle(m, Transport::kStream), c = over_dgram.handle(m, Transport::kDatagram);
      CHECK(a.rejected == c.rejected && a.reason == c.reason && a.reply == c.reply);
      CHECK(a.published == c.published && a.stored_for == c.stored_for);
    }
    CHECK(over_dgram.storedMessages(bob->nodeId(s)) == over_stream.storedMessages(bob->nodeId(s)));
  }
}

// ---------------------------------------------- POSIX sockets on 127.0.0.1

TEST("TCP: framed messages in both directions, partial reads, close") {
  auto l = net::TcpListener::bind(0);
  CHECK(l.port() != 0);
  auto c = net::TcpStream::connect(l.port());
  auto srv = l.accept();
  CHECK(srv.has_value());
  if (!srv) return;
  const Bytes small{0x01, 0x03}, big(200000, 0x5a);
  c.sendMessage(small);
  c.sendMessage(big);
  CHECK(srv->receiveMessage(5000) == small);
  CHECK(srv->receiveMessage(5000) == big);
  srv->sendMessage(small);
  CHECK(c.receiveMessage(5000) == small);
  CHECK(!c.receiveMessage(50));  // nothing more: timeout
  { net::TcpStream gone = std::move(c); }
  CHECK(!srv->receiveMessage(5000));  // peer closed
}

TEST("TCP keepalive: on the node's connects and the relay's accepted connections, off on a plain socket") {
  auto l = net::TcpListener::bind(0);
  net::Fd c = net::connectNonBlocking("127.0.0.1", l.port());
  CHECK(os::keepAliveOf(c.get()) == os::kTcpKeepAlive);
  std::optional<std::pair<net::Fd, std::string>> a;
  for (int i = 0; i < 100 && !a; ++i) {
    os::PollFd p{l.fd(), os::kPollIn, 0};
    os::poll(&p, 1, 50);
    a = l.acceptFd();
  }
  CHECK(a.has_value());
  if (a) CHECK(os::keepAliveOf(a->first.get()) == os::kTcpKeepAlive);
  net::Fd plain(os::openSocket(AF_INET, SOCK_STREAM));
  CHECK(!os::keepAliveOf(plain.get()));
  CHECK(os::setKeepAlive(plain.get(), os::KeepAlive{30, 5, 3}));
  CHECK(os::keepAliveOf(plain.get()) == (os::KeepAlive{30, 5, 3}));
}

TEST("UDP: one message per datagram; a message that does not fit is refused, and sendToRelay uses the stream") {
  auto a = net::UdpSocket::bind(0), b = net::UdpSocket::bind(0);
  const Bytes m1(1322, 1), m2(6583, 2);
  a.sendTo(m1, b.port());
  a.sendTo(m2, b.port());
  auto r1 = b.receive(5000), r2 = b.receive(5000);
  CHECK(r1 && r1->first == m1 && r1->second == a.port());
  CHECK(r2 && r2->first == m2);
  CHECK(!b.receive(50));
  a.sendTo(Bytes(kMaxUdpPayload, 3), b.port());
  auto r3 = b.receive(5000);
  CHECK(r3 && r3->first.size() == kMaxUdpPayload);
  CHECK_THROWS(a.sendTo(Bytes(kMaxUdpPayload + 1, 4), b.port()));
  // sendToRelay: a datagram if it fits, else the stream.
  auto l = net::TcpListener::bind(0);
  auto c = net::TcpStream::connect(l.port());
  auto srv = l.accept();
  CHECK(net::sendToRelay(a, b.port(), c, m1) == Transport::kDatagram);
  CHECK(b.receive(5000)->first == m1);
  CHECK(net::sendToRelay(a, b.port(), c, m2, 1400) == Transport::kStream);
  CHECK(srv && srv->receiveMessage(5000) == m2);
  CHECK(!b.receive(50));
}

// Receives messages until a Retrieval End (or a timeout); returns them, the End last.
static std::vector<Bytes> untilEnd(net::TcpStream& stream, const std::function<void()>& pump) {
  std::vector<Bytes> out;
  for (int i = 0; i < 50; ++i) {
    pump();
    while (auto m = stream.receiveMessage(20)) {
      out.push_back(*m);
      if ((*m)[1] == static_cast<std::uint8_t>(MsgType::kRetrievalEnd)) return out;
    }
  }
  return out;
}

// Retrieve Request, Challenge, Retrieve on `stream` for `key` of `node` at
// the relay address `self` ("Retrieving Stored Messages"); returns batch 0
// and its Retrieval End.
static std::vector<Bytes> retrieve(net::TcpStream& stream, Node& node, const NodeId& key, const RelayAddress& self,
                                   const std::function<void()>& pump) {
  const Suite s = node.suiteOf(key);
  stream.sendMessage(encodeRetrieveRequest(s, key));
  pump();
  auto ch = stream.receiveMessage(5000);
  CHECK(ch.has_value() && (*ch)[1] == static_cast<std::uint8_t>(MsgType::kChallenge));
  if (!ch) return {};
  stream.sendMessage(node.makeRetrieve(key, decodeChallengeBody(ByteView(*ch).subspan(8)), self));
  return untilEnd(stream, pump);
}

static RetrievalEndBody endOf(const Bytes& m) { return decodeRetrievalEndBody(ByteView(m).subspan(8)); }

TEST("RelayServer over TCP and UDP: retrieval in batches, Fetch and Retrieve Request over UDP rejected") {
  for (Suite s : kSuites) {
    World w;
    auto alice = w.node("alice"), bob = w.node("bob");
    Relay relay([n = w.now] { return *n; });
    std::vector<std::string> log;
    net::RelayServer server(relay);
    const RelayAddress self{kRelayTransportTcp, server.tcpPort(), "127.0.0.1"};
    relay.setAddresses({self, RelayAddress{kRelayTransportUdp, server.udpPort(), "127.0.0.1"}});
    server.log = [&](const std::string& line) { log.push_back(line); };
    auto pump = [&] {
      for (int i = 0; i < 5; ++i) server.pollOnce(20);
    };
    auto logged = [&](const std::string& t) {
      return std::any_of(log.begin(), log.end(), [&](const std::string& l) { return l.find(t) != std::string::npos; });
    };
    auto bobTcp = net::TcpStream::connect(server.tcpPort());
    auto aliceTcp = net::TcpStream::connect(server.tcpPort());
    auto aliceUdp = net::UdpSocket::bind(0);
    bob->addOneTimePrekeys(s, 1);
    for (const Bytes& m : bob->makePublish(s)) aliceTcp.sendMessage(m);
    pump();
    // Fetch over UDP: rejected, and nothing is sent to the datagram's source.
    aliceUdp.sendTo(encodeFetch(s, bob->nodeId(s)), server.udpPort());
    pump();
    CHECK(!aliceUdp.receive(100));
    CHECK(logged("REJECTED Fetch over a datagram transport"));
    // Retrieve Request and Retrieve over UDP: rejected too.
    aliceUdp.sendTo(encodeRetrieveRequest(s, bob->nodeId(s)), server.udpPort());
    pump();
    CHECK(!aliceUdp.receive(100));
    CHECK(logged("REJECTED Retrieve Request over a datagram transport"));
    // Fetch over TCP: the Bundle comes back on the connection.
    aliceTcp.sendMessage(alice->makeFetch(s, bob->nodeId(s)));
    pump();
    auto reply = aliceTcp.receiveMessage(5000);
    CHECK(reply.has_value());
    if (!reply) continue;
    auto vb = alice->processBundle(*reply);
    CHECK(std::holds_alternative<ValidBundle>(vb));
    if (!std::holds_alternative<ValidBundle>(vb)) continue;
    const ValidBundle& b = std::get<ValidBundle>(vb);
    // Stored before bob retrieves: batch 0.
    const Bytes m0 = alice->send(ContentType::kData, dataContent("stored"), b);
    CHECK(net::sendToRelay(aliceUdp, server.udpPort(), aliceTcp, m0) == Transport::kDatagram);
    pump();
    auto got = retrieve(bobTcp, *bob, bob->nodeId(s), self, pump);
    CHECK(got.size() == 2 && got[0] == m0);
    CHECK(got.size() == 2 && endOf(got[1]).batch == 0 && endOf(got[1]).count == 1);
    CHECK(accepted(bob->receive(m0)));
    // A later Retrieve Request on this connection is ignored.
    bobTcp.sendMessage(encodeRetrieveRequest(s, bob->nodeId(s)));
    pump();
    CHECK(!bobTcp.receiveMessage(100));
    bobTcp.sendMessage(encodeRetrievalAck(s, 0));
    pump();
    CHECK(relay.storedMessages(bob->nodeId(s)) == 0);
    // A message over UDP: batch 1 on the open connection.
    const Bytes m1 = alice->send(ContentType::kData, dataContent("over udp"), b);
    CHECK(net::sendToRelay(aliceUdp, server.udpPort(), aliceTcp, m1) == Transport::kDatagram);
    auto b1 = untilEnd(bobTcp, pump);
    CHECK(b1.size() == 2 && b1[0] == m1 && endOf(b1[1]).batch == 1 && endOf(b1[1]).count == 1);
    // A large one over TCP while batch 1 is unacknowledged: batch 2 only after the Ack.
    DataContent big;
    big.payload.assign(65000, 0x42);
    const Bytes m2 = alice->send(ContentType::kData, encodeData(big), b);
    CHECK(m2.size() > kMaxUdpPayload);
    CHECK(net::sendToRelay(aliceUdp, server.udpPort(), aliceTcp, m2) == Transport::kStream);
    pump();
    CHECK(!bobTcp.receiveMessage(100));
    CHECK(relay.storedMessages(bob->nodeId(s)) == 2);
    bobTcp.sendMessage(encodeRetrievalAck(s, 1));
    auto b2 = untilEnd(bobTcp, pump);
    CHECK(b2.size() == 2 && b2[0] == m2 && endOf(b2[1]).batch == 2);
    CHECK(relay.storedMessages(bob->nodeId(s)) == 1);
    // An Ack of an unknown batch is ignored; batch 2's Ack deletes m2.
    bobTcp.sendMessage(encodeRetrievalAck(s, 7));
    bobTcp.sendMessage(encodeRetrievalAck(s, 2));
    pump();
    CHECK(relay.storedMessages(bob->nodeId(s)) == 0);
    // A Retrieve naming another relay address is rejected; the connection closes.
    auto other = net::TcpStream::connect(server.tcpPort());
    const RelayAddress elsewhere{kRelayTransportTcp, 1, "relay.invalid"};
    CHECK(retrieve(other, *bob, bob->nodeId(s), elsewhere, pump).empty());
    CHECK(logged("is not one of this relay's addresses"));
  }
}

TEST_MAIN()
