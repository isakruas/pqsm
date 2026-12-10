// Deterministic PQSM test vectors (see README, "Test vectors").
#pragma once

#include <memory>
#include <string>

#include "pqsm/node.hpp"
#include "pqsm/relay.hpp"

namespace pqsm::vectors {

// Fixed clock used by the generator: 2027-01-01T00:00:00Z.
inline constexpr std::uint64_t kNow = 1798761600;

// seed(node, label, n) = first n bytes of
//   SHA256("PQSM-PoC-test-seed" || 0x00 || node || 0x00 || label || 0x00 || uint32(0))
//   || SHA256(... || uint32(1)) || ...
Bytes testSeed(const std::string& node, const std::string& label, std::size_t n);

// A node whose keys, encapsulations and ML-DSA signatures are deterministic.
std::unique_ptr<Node> deterministicNode(const std::string& name, std::vector<Suite> suites);

// Bob as used in the vectors: deterministic, plus two one-time prekeys per suite.
std::unique_ptr<Node> vectorBob(std::vector<Suite> suites);

struct SuiteVectors {
  Suite suite{};
  Bytes publish_alice, publish_bob;
  Bytes bundle_bob_1, bundle_bob_2, bundle_alice;
  Bytes sealed_data, sealed_request, sealed_ack;
};

// Runs the deterministic exchange for every implemented suite, checks that
// every message is accepted by its recipient (throws otherwise), and returns
// the JSON document (byte-for-byte reproducible) and the raw messages.
std::string generate(std::vector<SuiteVectors>* out = nullptr);

}  // namespace pqsm::vectors
