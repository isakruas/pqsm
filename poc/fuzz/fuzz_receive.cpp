// libFuzzer target: every decoder, Node::receive (the 12 steps),
// Node::processBundle and Relay::handle on arbitrary input.
// Run with the seed corpus from `pqsm_gen_vectors --corpus <dir>`: its Sealed
// Messages are addressed to the deterministic "bob" built here, so mutations
// reach the decryption and post-decryption steps.
#include <cstddef>
#include <cstdint>

#include "vectors.hpp"

using namespace pqsm;

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
  static auto bob = vectors::vectorBob({Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing});
  static auto alice = vectors::deterministicNode("alice", {Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing});
  ByteView in(data, size);

  // Node receive: never throws, returns Accepted or Rejected.
  auto r = bob->receive(in);
  if (auto* a = std::get_if<Accepted>(&r)) {
    if (!contentLengthOk(static_cast<std::uint8_t>(a->content_type), a->content.size())) __builtin_trap();
  }
  (void)alice->receive(in);

  // Fuzzer-controlled Inner Message, correctly encrypted to bob's signed
  // prekey (suite chosen by the first byte), so steps 7-11 are reachable.
  if (size > 0) {
    Suite s = (data[0] & 1) ? Suite::kMlDsa65Ed25519_XWing : Suite::kEd25519_XWing;
    ByteView inner = in.subspan(1);
    const SuiteParams& p = params(s);
    const PrekeyRecord& spk = bob->prekeyRecord(s, PrekeyKind::kSigned, bob->currentSignedPrekeyId(s));
    Bytes header = envelopeHeader(s, static_cast<std::uint32_t>(37 + p.Nenc + inner.size() + p.Nt), bob->nodeId(s),
                                  spk.kind, spk.prekey_id);
    static const Bytes seed(64, 0x5a);
    auto snd = HpkeSender::setup(spk.prekey_pk, sealedInfo(s, bob->nodeId(s), spk.kind, spk.prekey_id), ByteView(seed));
    if (!snd) __builtin_trap();
    Bytes msg = header;
    msg.insert(msg.end(), snd->enc().begin(), snd->enc().end());
    Bytes ct = snd->seal(header, inner);
    msg.insert(msg.end(), ct.begin(), ct.end());
    auto r2 = bob->receive(msg);
    if (auto* rj = std::get_if<Rejected>(&r2)) {
      // Only post-decryption steps (or step 3 for short plaintexts) may reject.
      if (rj->step != 3 && rj->step < 7) __builtin_trap();
    }
  }

  // Bundle processing for both suites.
  for (Suite s : {Suite::kEd25519_XWing, Suite::kMlDsa65Ed25519_XWing}) (void)alice->validateBundle(in, bob->nodeId(s), s);
  (void)alice->processBundle(in);

  // Relay (fresh state per input).
  Relay relay([] { return vectors::kNow; });
  (void)relay.handle(in);

  // Raw decoders on the input as a body, for every suite; round-trip check.
  for (const SuiteParams* p : {&kSuite01, &kSuite02}) {
    try {
      PublishBody b = decodePublishBody(*p, in);
      Bytes again = encodePublish(p->suite, b);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      BundleBody b = decodeBundleBody(*p, in);
      Bytes again = encodeBundle(p->suite, b);
      if (!std::equal(again.begin() + 8, again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      InnerMessage m = decodeInner(*p, in);
      Bytes again = encodeInner(*p, m);
      if (!std::equal(again.begin(), again.end(), in.begin(), in.end())) __builtin_trap();
    } catch (const DecodeError&) {
    }
    try {
      (void)decodeSealedBody(*p, in);
    } catch (const DecodeError&) {
    }
  }
  try {
    (void)decodeFetchBody(in);
  } catch (const DecodeError&) {
  }
  try {
    (void)decodeHeader(in, SuiteSet::all());
  } catch (const DecodeError&) {
  }
  return 0;
}
