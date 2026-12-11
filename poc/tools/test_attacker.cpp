// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// For the end-to-end exposure test only: plays an attacker who obtained a
// copy of a node's state directory and its passphrase. It signs a Rotation
// of the node's active identity key (suite 0x01) to a key of its own, and
// sends it to a relay, so that the node's automatic exposure response can
// be observed.
//
//   pqsm_test_attacker STATE_DIR PRESIGNED_DIR PASSPHRASE_FILE RELAY_TCP_PORT
#include <cstdio>
#include <fstream>
#include <sstream>

#include "pqsm/agent.hpp"
#include "pqsm/net.hpp"
#include "pqsm/storage.hpp"

using namespace pqsm;

int main(int argc, char** argv) {
  if (argc != 5) {
    std::fprintf(stderr, "usage: pqsm_test_attacker STATE_DIR PRESIGNED_DIR PASSPHRASE_FILE RELAY_TCP_PORT\n");
    return 2;
  }
  try {
    std::ifstream pf(argv[3], std::ios::binary);
    std::ostringstream ps;
    ps << pf.rdbuf();
    std::string pass = ps.str();
    while (!pass.empty() && (pass.back() == '\n' || pass.back() == '\r')) pass.pop_back();
    storage::NodeStore store =
        storage::NodeStore::open({argv[1], argv[2]}, ByteView(reinterpret_cast<const std::uint8_t*>(pass.data()), pass.size()));
    storage::NodeStore::Loaded l = store.load();
    AgentOptions o;
    o.suites = {Suite::kEd25519_XWing};
    auto victim = Agent::load(l.state.view(), l.presigned.view(), o);
    const Suite s = Suite::kEd25519_XWing;
    std::optional<NodeId> key;
    for (const NodeId& k : victim->node().ownNodeIds(s))
      if (victim->node().keyUsable(k)) key = k;
    if (!key) throw std::runtime_error("no usable key in the copied state");
    Node::Options mo;
    mo.suites = {s};
    Node mallory(mo);
    const NodeId m = mallory.nodeId(s);
    const Bytes rotation = victim->node().makeRotation(*key, s, mallory.identityKey(m), mallory.signSuccessorConsent(m, s, *key));
    auto tcp = net::TcpStream::connect(static_cast<std::uint16_t>(std::stoul(argv[4])));
    tcp.sendMessage(rotation);
    // A Fetch on the same connection: its answer shows the relay stored it.
    tcp.sendMessage(encodeFetch(s, *key));
    auto answer = tcp.receiveMessage(10000);
    if (!answer || answer->size() < 2 || (*answer)[1] != static_cast<std::uint8_t>(MsgType::kRotation))
      throw std::runtime_error("the relay did not store the Rotation");
    std::printf("rotated %s -> %s\n", toHex(view(*key)).c_str(), toHex(view(m)).c_str());
    return 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "pqsm_test_attacker: %s\n", e.what());
    return 1;
  }
}
