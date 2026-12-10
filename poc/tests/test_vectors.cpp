// Test vectors: regeneration is byte-for-byte reproducible, matches the
// committed poc/test-vectors.json, and every message is accepted by its
// recipient (generate() throws otherwise).
#include <cstdlib>
#include <fstream>
#include <sstream>

#include "harness.hpp"
#include "vectors.hpp"

using namespace pqsm;

TEST("vectors reproduce identically and are accepted") {
  std::vector<vectors::SuiteVectors> v1;
  std::string a = vectors::generate(&v1);
  std::string b = vectors::generate();
  CHECK(a == b);
  CHECK(v1.size() == 2);
  const char* path = std::getenv("PQSM_VECTORS_FILE");
  CHECK(path != nullptr);
  if (!path) return;
  std::ifstream f(path, std::ios::binary);
  CHECK_MSG(f.good(), std::string("missing ") + path);
  std::stringstream ss;
  ss << f.rdbuf();
  CHECK_MSG(ss.str() == a, "test-vectors.json differs from the generator output");
}

TEST("vector messages are accepted by a freshly reconstructed recipient") {
  std::vector<vectors::SuiteVectors> vs;
  vectors::generate(&vs);
  for (const auto& v : vs) {
    auto bob = vectors::vectorBob({v.suite});
    CHECK(std::holds_alternative<Accepted>(bob->receive(v.sealed_data)));
    CHECK(std::holds_alternative<Accepted>(bob->receive(v.sealed_request)));
    auto alice = vectors::deterministicNode("alice", {v.suite});
    auto r = alice->receive(v.sealed_ack);
    CHECK(std::holds_alternative<Accepted>(r));
    CHECK(std::get<Rejected>(bob->receive(v.sealed_data)).step == 5);  // replay after deletion
  }
}

TEST_MAIN()
