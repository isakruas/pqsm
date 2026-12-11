// SPDX-FileCopyrightText: 2026 Isak Ruas
// SPDX-License-Identifier: AGPL-3.0-only
// Writes the deterministic test vectors (JSON) to the given path or stdout.
//   pqsm_gen_vectors [out.json]
//   pqsm_gen_vectors --corpus <dir>   (seed corpus for the fuzzer)
#include <fstream>
#include <iostream>

#include "pqsm/agent.hpp"
#include "pqsm/relay_store.hpp"
#include "pqsm/storage.hpp"
#include "vectors.hpp"

int main(int argc, char** argv) {
  try {
    std::vector<pqsm::vectors::SuiteVectors> vs;
    std::string json = pqsm::vectors::generate(&vs);
    if (argc == 3 && std::string(argv[1]) == "--corpus") {
      int i = 0;
      for (const auto& v : vs) {
        for (const auto* m : {&v.publish_alice, &v.publish_bob, &v.bundle_bob_1, &v.bundle_bob_2, &v.bundle_alice,
                              &v.sealed_data, &v.sealed_request, &v.sealed_ack, &v.revocation, &v.rotation,
                              &v.rotation_cross_suite, &v.sealed_notice_rotation, &v.sealed_notice_revocation}) {
          std::ofstream f(std::string(argv[2]) + "/seed-" + std::to_string(i++), std::ios::binary);
          f.write(reinterpret_cast<const char*>(m->data()), static_cast<std::streamsize>(m->size()));
        }
      }
      // Contents for the Retirement Notices that the fuzzer seals itself: the
      // first byte selects the suite (its index in the list of suites).
      // trent's messages also go in as messages of their own.
      for (std::size_t k = 0; k < vs.size(); ++k) {
        const pqsm::Suite s = vs[k].suite;
        const pqsm::Bytes trent[] = {pqsm::vectors::trentRevocation(s), pqsm::vectors::trentRotation(s, 0),
                               pqsm::vectors::trentRotation(s, 1)};
        for (const pqsm::Bytes* m : std::initializer_list<const pqsm::Bytes*>{&vs[k].revocation, &vs[k].rotation, &vs[k].rotation_cross_suite, &trent[0], &trent[1],
                              &trent[2]}) {
          std::ofstream f(std::string(argv[2]) + "/seed-" + std::to_string(i++), std::ios::binary);
          f.put(static_cast<char>(k));
          f.write(reinterpret_cast<const char*>(m->data()), static_cast<std::streamsize>(m->size()));
        }
        for (const pqsm::Bytes& m : trent) {
          std::ofstream f(std::string(argv[2]) + "/seed-" + std::to_string(i++), std::ios::binary);
          f.write(reinterpret_cast<const char*>(m.data()), static_cast<std::streamsize>(m.size()));
        }
      }
      // Seeds for the implementation's own formats.
      {
        using namespace pqsm;
        auto put = [&](ByteView b) {
          std::ofstream f(std::string(argv[2]) + "/seed-" + std::to_string(i++), std::ios::binary);
          f.write(reinterpret_cast<const char*>(b.data()), static_cast<std::streamsize>(b.size()));
        };
        auto putText = [&](const std::string& t) { put(ByteView(reinterpret_cast<const std::uint8_t*>(t.data()), t.size())); };
        AgentOptions ao;
        ao.suites = {Suite::kEd25519_XWing};
        ao.clock = [] { return vectors::kNow; };
        ao.test_seed = [](const std::string& l, std::size_t k) { return vectors::testSeed("seed", l, k); };
        ao.default_relays = {RelayAddress{kRelayTransportTcp, 7000, "relay.example"},
                             RelayAddress{kRelayTransportUdp, 7001, "relay.example"}};
        auto agent = Agent::create(ao);
        SecretBytes as = agent->exportState();
        put(as.view());
        SecretBytes ps = agent->exportPresigned();
        put(ps.view());
        SecretBytes ns = agent->node().exportState();
        put(ns.view());
        const std::string pw = "seed";
        const storage::MasterKey mk = storage::MasterKey::derive(
            ByteView(reinterpret_cast<const std::uint8_t*>(pw.data()), pw.size()), storage::KdfParams::fresh(storage::kMinLog2N));
        put(storage::sealContainer(mk, storage::ContainerKind::kAnchor, 1, {}));
        const NodeId id = agent->node().nodeId(Suite::kEd25519_XWing);
        const std::uint32_t spk = agent->node().currentSignedPrekeyId(id);
        Writer w;
        w.u8(1).raw(view(id)).raw(agent->node().identityKey(id)).u8(1);
        encodePrekeyRecord(w, params(Suite::kEd25519_XWing), agent->node().prekeyRecord(id, PrekeyKind::kSigned, spk));
        w.u16(3).str("src");
        put(w.out);
        put(RelayFileStore::makeRecord(2, w.out));
        putText("state_dir = /var/lib/pqsm\nrelay = tcp:127.0.0.1:7000\nrelay = udp:127.0.0.1:7001\nsuites = 1,2\ntransport = udp\n");
        putText("state_dir = /r\nlisten_tcp = [::1]:7000\nlisten_udp = 0.0.0.0:7001\naddress = tcp:[::1]:7000\nlimit.node_max_messages = 5\n");
        // Relay lists, Contacts, retrieval messages; and operation sequences
        // for the fuzz target's retrieval state machine (op byte: high nibble
        // the operation, low bits the connection).
        const RelayList list{RelayAddress{kRelayTransportTcp, 7000, "relay.example"},
                             RelayAddress{kRelayTransportUdp, 7001, "2001:db8::1"}};
        put(encodeRelayList(list));
        const Contact contact{Suite::kEd25519_XWing, id, list};
        put(encodeContact(contact));
        putText(contactText(contact));
        putText("tcp:[2001:db8::1]:7000");
        put(encodeRetrieveRequest(Suite::kEd25519_XWing, id));
        put(encodeChallenge(Suite::kEd25519_XWing, ChallengeValue{}));
        put(agent->node().makeRetrieve(id, ChallengeValue{}, list[0]));
        put(encodeRetrievalEnd(Suite::kEd25519_XWing, RetrievalEndBody{1, 2}));
        put(encodeRetrievalAck(Suite::kEd25519_XWing, 0));
        put(Bytes{0x10, 0x20, 0x30, 0x00, 0x40, 0x50, 0x30, 0x01, 0x70, 0x11, 0x21, 0x60, 0x3c, 0x40, 0x31, 0x01});
      }
      std::cerr << "wrote " << i << " corpus files\n";
      return 0;
    }
    if (argc > 1) {
      std::ofstream f(argv[1], std::ios::binary);
      f << json;
      if (!f) throw std::runtime_error("cannot write output");
      std::cerr << "wrote " << json.size() << " bytes to " << argv[1] << "\n";
    } else {
      std::cout << json;
    }
    return 0;
  } catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << "\n";
    return 1;
  }
}
