// Writes the deterministic test vectors (JSON) to the given path or stdout.
//   ecdp_gen_vectors [out.json]
//   ecdp_gen_vectors --corpus <dir>   (seed corpus for the fuzzer)
#include <fstream>
#include <iostream>

#include "vectors.hpp"

int main(int argc, char** argv) {
  try {
    std::vector<ecdp::vectors::SuiteVectors> vs;
    std::string json = ecdp::vectors::generate(&vs);
    if (argc == 3 && std::string(argv[1]) == "--corpus") {
      int i = 0;
      for (const auto& v : vs) {
        for (const auto* m : {&v.publish_alice, &v.publish_bob, &v.bundle_bob_1, &v.bundle_bob_2, &v.bundle_alice,
                              &v.sealed_data, &v.sealed_request, &v.sealed_ack}) {
          std::ofstream f(std::string(argv[2]) + "/seed-" + std::to_string(i++), std::ios::binary);
          f.write(reinterpret_cast<const char*>(m->data()), static_cast<std::streamsize>(m->size()));
        }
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
