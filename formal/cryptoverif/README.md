# CryptoVerif models of PQSM

This directory contains computational proofs, made with CryptoVerif 2.13,
of the cryptographic core of PQSM: message and prekey authentication,
authentication of Retrieves and Retirement messages, domain separation of
signatures, and confidentiality, sender hiding and forward secrecy of
Sealed Messages. Each property is proved under standard assumptions on
the primitives, with an explicit probability bound.

The models follow `draft-ruas-cfrg-pqsm.md`, sections "Cipher Suites",
"Signatures", "Node Identifiers", "Prekey Records", "Sealed Message",
"Inner Message", "Retrieval Messages", "Revocation", "Rotation",
"Encryption", "Receiving a Sealed Message", "Retrieving Stored Messages",
"Processing a Bundle", "Sending a Sealed Message" and "Security
Considerations".

## How to run

    ./run.sh               # everything (about 30 s once the image is built)
    ./run.sh pqsm_conf_s1.ocv

`run.sh` builds the Docker image `pqsm-cryptoverif` (Alpine, OCaml from
the distribution, CryptoVerif 2.13 downloaded from cryptoverif.inria.fr
and checked against its SHA-256 in the `Dockerfile`). Inside the
container it:

1. generates the six models `pqsm_{auth,conf}_{s1,s2_mldsa,s2_ed25519}.ocv`
   from the templates in `src/` with `m4` (do not edit the generated
   files);
2. runs CryptoVerif on every `.ocv`/`.cv` file of this directory and fails
   unless each one ends with `All queries proved.`;
3. generates and runs the sanity models in `sanity/` and fails unless each
   one leaves its query unproved.

A successful run ends with `=== all queries of all models proved`.
Logs are written to `logs/`. With rootless Docker, do not pass `--user`.

## Files

| File | Content |
|------|---------|
| `src/common.m4` | types, SHA-256, encodings of all signed data, HPKE (KEM, key schedule, AEAD) |
| `src/sig_s1.m4` | suite 0x01 identity signature (Ed25519) |
| `src/sig_s2_mldsa.m4` | suite 0x02 composite, assuming ML-DSA-65 only (Ed25519 broken) |
| `src/sig_s2_ed25519.m4` | suite 0x02 composite, assuming Ed25519 only (ML-DSA-65 broken) |
| `src/pqsm_auth.m4.ocv` | properties (b), (b'), (e), (f), (g), (h) |
| `src/pqsm_conf.m4.ocv` | properties (a), (c), (d) |
| `pqsm_*_*.ocv` | generated models, one per template and suite variant |
| `run.sh`, `Dockerfile` | build and check |

## Assumptions

Every assumption is a macro of the CryptoVerif standard library
(`default.ocvl`). The models add no other axiom, lemma or `equation`
about the primitives. The only `equation`s are the length facts of
`Zc`/`Z`: the length of an Inner Message depends only on the length of
its content.

| Primitive | Assumption | Macro |
|-----------|------------|-------|
| X-Wing (MLKEM768-X25519) | IND-CCA2 KEM, multi-key | `IND_CCA2_KEM` |
| HPKE key schedule, base mode (HKDF-SHA256) | PRF keyed by the KEM shared secret, input `info`, output `(key, base_nonce)` | `PRF_1`, `random_split_2` |
| ChaCha20Poly1305 | IND-CPA and INT-CTXT, nonce-based | `AEAD_nonce` |
| Ed25519 (suite 0x01) | EUF-CMA, deterministic, multi-key, adaptive corruption | `UF_CMA_det_signature` |
| ML-DSA-65 + Ed25519 (suite 0x02) | EUF-CMA of one component, the other one totally broken | `UF_CMA_proba_signature` + `det_signature`, or `proba_signature` + `UF_CMA_det_signature` |
| SHA-256 (NodeID, `SHA256(successor)`) | collision resistance | `FixedCollisionResistant_hash_1` |

Signatures need only EUF-CMA. Every property below is about signed data,
never about the signature bytes. The suite 0x02 composite is EUF-CMA as
soon as either component is, but strongly unforgeable only if both are:
with one component broken, a new valid signature on an already signed
message is easy to produce. The specification therefore requires
existential unforgeability only.

The key schedule is treated as a PRF of the shared secret, as in Alwen,
Blanchet, Hauck, Kiltz, Lipp and Riepel, "Analysing the HPKE Standard",
Eurocrypt 2021. Their model `examples/hpke/keyschedule.prf.ocv`, in the
CryptoVerif distribution, derives this from HKDF-Extract and
HKDF-Expand being PRFs. That derivation is not repeated here.

In suite 0x02 the composite public key is the pair of component keys, the
signature is the pair of signatures, and verification is the conjunction
(spec "Signatures"). Each suite 0x02 model assumes one component EUF-CMA
and gives the private key of the other component to the adversary as
soon as the identity key is generated. Since every query is proved in
both variants, the composite is EUF-CMA for the uses PQSM makes of it as
soon as either component is.

## Model

All models share the following setup.

* There are `NU` honest nodes, each with one identity key of the suite.
  Corruption is adaptive: oracle `Ocorrupt` returns a private key at any
  time. The adversary controls the network and every relay except the
  honest relays of (e), creates its own identities, and chooses every
  input of the honest nodes: recipients, Bundles, content types,
  contents, sequence numbers, prekey ids, kinds and expiry times.
* One signing key per identity is used in all six signing contexts of the
  specification: `prekey_signed_data`, `message_signed_data`,
  `retrieve_signed_data`, `revocation_signed_data`,
  `rotation_signed_data` and `successor_signed_data`. On the adversary's
  request an honest node signs Prekey Records, Inner Messages, Retrieves
  (any challenge, any relay address), its Revocation, Rotations naming
  any successor, and successor data naming any retired key.
* Every signed string is `sd(label, payload)`, that is
  `"PQSM-v1-" || label || 0x00 || payload`. Labels contain no `0x00`, so
  the prefix up to the first `0x00` determines the label; `sd` is
  injective and the six labels are distinct. Within a context every field
  has a size fixed by the suite or by an earlier field, so each payload
  encoding is injective (`[data]`). This is a property of the byte
  formats (also defined in `formal/Pqsm/Crypto.lean`), not a
  cryptographic assumption.
* Each `...H` event of a correspondence is executed only if the claimed
  signer is an honest node whose identity key is not corrupted at that
  moment. This test, written with `find`/`defined`, exists only in the
  model; it is the usual way to state that the key was not compromised
  before.

The `pqsm_auth_*` models cover the signature-based properties. Honest
nodes send (with real HPKE encryption to the prekey of a Bundle that the
adversary supplies), receive, verify Bundles, and sign Retrieves and
Retirement messages. A verifier checks Revocations, Rotations and
successors, and `NL` honest relays run the challenge and Retrieve
exchange. Every prekey private key is given to the adversary, and the
receiver accepts any plaintext for any encapsulation, since whoever holds
the prekey private key can produce that ciphertext. Authentication
therefore holds even when every prekey of the recipient is compromised.

The `pqsm_conf_*` models cover indistinguishability with a left-or-right
test oracle and a global bit `b`. The adversary names two honest senders
`s0, s1`, two contents `c0, c1` of the same length, sequence numbers, a
content type and a Bundle for an honest recipient; sender `s_b` verifies
the Bundle and sends `c_b`. A prekey is either secret (its private key is
never given to the adversary, as for a prekey deleted before any
compromise) or revealed (its private key is given with the Prekey
Record). The test is answered only if the recipient's identity key is
not corrupted when the sender verifies the Bundle and the prekey is
secret. Every other key can be compromised at any time, before or after
the test: all identity keys, including the recipient's after the test and
both senders' at any time, and all revealed prekeys. Honest recipients
decrypt any message with any secret prekey any number of times and give
the whole Inner Message to the adversary, except for the exact output of
a test.

## Results

All 27 queries are proved: 9 per suite variant, 8 in `pqsm_auth_*` and 1
in `pqsm_conf_*`. Each of the six models ends with `All queries proved.`

The bounds use these parameters: `NU` honest nodes; `#O` is the number of
calls to oracle `O`; `Psign`, `PsignM` and `PsignE` are the EUF-CMA
advantages per key; `Psigncoll`, `PcollM` and `PcollE` the probabilities
of a public-key collision; `Phash` and `Phash2` the collision
probabilities of SHA-256 on identity keys and on successor fields; `Pkem`
the IND-CCA2 advantage of X-Wing for `#OnewPrekey` keys; `Pkemcoll` and
`Pctcoll` the probabilities of a KEM public key and of an encapsulation
collision; `Pprf` the key-schedule PRF advantage; `Penc` and `Pencctxt`
the IND-CPA and INT-CTXT advantages of ChaCha20Poly1305 for one key. The
`time_i` and length arguments are printed in full in `logs/`.

### Suite 0x01, `pqsm_auth_s1.ocv`

With
`Pauth = NU * Psign(time_1, 2*NX + 1 + NQ + NS + NP, max length of signed data) + 6*Phash + 3*Phash2`:

| Query | Bound printed by CryptoVerif |
|-------|------------------------------|
| (b) `event(AcceptH(r, s, h, e, t, q, c)) ==> event(Sent(r, s, h, e, t, q, c))` | `Pauth + 3 * NU^2 * Psigncoll` |
| (h) same with `t = CT_RELAYLIST` (0x05) | `Pauth + 3 * NU^2 * Psigncoll` |
| (h) same with `t = CT_RETNOTICE` (0x04) | `Pauth + 3 * NU^2 * Psigncoll` |
| (b') `event(PrekeyOkH(n, k, i, a, p)) ==> event(Published(n, k, i, a, p))` | `Pauth + 2 * NU^2 * Psigncoll` |
| (e) `inj-event(RelayAcceptH(a, n, ch)) ==> inj-event(Retrieve(n, ch, a))` | `Pauth + 2 * NU^2 * Psigncoll + 0.5 * #OretrieveRequest^2 / \|challenge\|` |
| (g) `event(AcceptRevocationH(n)) ==> event(SignedRevocation(n))` | `Pauth + 2 * NU^2 * Psigncoll` |
| (g) `event(AcceptRotationH(n, ns, nn, succ)) ==> event(SignedRotation(n, ns, nn, succ))` | `Pauth + 2 * NU^2 * Psigncoll` |
| (g) `event(SuccessorOkH(nn, os, on)) ==> event(SignedSuccessor(nn, os, on))` | `Pauth + 2 * NU^2 * Psigncoll` |

The queries state the following.

* (b) If an honest node `r` accepts a Sealed Message as coming from the
  Node Identifier `s` of an honest node whose key is not corrupted at
  that time, with Envelope Header `h` (suite, `body_length`, `receiver`,
  prekey kind and id), encapsulation `e`, content type `t`, sequence `q`
  and content `c`, then `s` sent exactly that to `r`. The query is
  non-injective; replays are excluded by sequence numbers, which the Lean
  model covers (`T3_replay_rejected`, `T3_sequences_increasing`).
* (h) Relay List and Retirement Notice contents are instances of (b): an
  accepted Relay List from `N` was sent by `N` with the same sequence.
* (b') A sender that accepts a Prekey Record for an honest, uncorrupted
  `N` uses a prekey that `N` published with that kind, id and expiry.
* (e) An honest relay with address `a` accepts a Retrieve for an honest,
  uncorrupted `N` on the connection of challenge `ch` only if the holder
  of `N`'s key signed a Retrieve for `ch` and `a`. The query is
  injective, so a signed Retrieve is accepted at most once, and a
  Retrieve signed for another relay is never accepted by this one.
* (g) An accepted Revocation for `N` was signed by `N`. An accepted
  Rotation for `N` was signed by `N` with the same `new_suite`,
  `new_node_id` and complete `successor` field (by collision resistance
  of `SHA256(successor)`). A verified successor `nn` signed
  `successor_signed_data` naming the same retired suite and `N`. So the
  retired key named the successor and the successor agreed.
* (f) Domain separation: each query holds while the adversary obtains,
  from the same key, signatures in the five other contexts, and the
  sanity models show that the events are reachable. A signature made in
  one context is never accepted in another.

### Suite 0x01, `pqsm_conf_s1.ocv`

| Query | Bound printed by CryptoVerif |
|-------|------------------------------|
| (a)+(c)+(d) `secret b [cv_bit]` | `(2 * NU^2 + 20 * #Osend * NU) * Psigncoll + (2 * #OnewPrekey^2 * NT^2 + 18 * #OnewPrekey * #Odecrypt * NT) * Pctcoll + 2 * NT * Pprf(time_3, 1) + (4 * #OnewPrekeyRevealed^2 + 6 * #OnewPrekeyRevealed * #OnewPrekey + 20 * #OnewPrekey * #Osend + 22 * #OnewPrekey^2) * Pkemcoll + 2 * Pkem(time_2, #OnewPrekey, NT + #Osend, #Odecrypt) + 2 * NU * Psign(time_1, NT + 2 * NX + 1 + NQ + NS + NPr + NP, ...) + 6 * Phash + 2 * NT * Pencctxt(time_4, 1, ND, ...) + 2 * NT * Penc(time_5, 1, ...) + 2 * NT * Penc(time_6, 1, ...)` |

The one query covers three properties.

* (a) Confidentiality of the content: the test with `s0 = s1`.
* (c) Sender hiding from the relay: with `c0 = c1`, the identity,
  identity key, sequence number and signature of the sender are
  indistinguishable. The relay still sees the recipient, the prekey kind
  and id, sizes and timing, as the specification says.
* (d) Forward secrecy: after the test the adversary may corrupt the
  identity keys of the recipient and of both senders, and it holds every
  revealed prekey, signed or one-time, of every node. Only the test's
  prekey must never have been revealed. This is the case of a one-time
  prekey whose private key was deleted when the message was accepted, and
  of any prekey after its deletion deadline.

### Suite 0x02

The same queries are proved in both composite variants, with the EUF-CMA
term of the assumed component (`PsignM` or `PsignE`) in place of `Psign`,
`PcollM` and `PcollE` terms in place of `Psigncoll`, and otherwise the
same terms, except that the conf models have `12 * Phash` instead of
`6 * Phash`. The exact lines are in
`logs/pqsm_{auth,conf}_s2_{mldsa,ed25519}.log`, for example:

    RESULT Proved forall c: bitstring, q: seqn, t: ctype, e: kemct, h: header, s, r: nodeid; event(AcceptH(r, s, h, e, t, q, c)) ==> event(Sent(r, s, h, e, t, q, c)) up to probability 3 * Phash2 + NU * PsignM(time_1, 2 * NX + 1 + NQ + NS + NP, ...) + 6 * Phash + 3 * NU^2 * PcollE + 3 * NU^2 * PcollM

### Sanity models

`run.sh` also checks 22 models that must not be proved.

* `sanity/reach_<E>_<suite>.ocv` states "event `E` never happens" for
  each of the six events of the correspondences, in the three variants.
  None is provable, so no correspondence above holds vacuously.
* `sanity/conf_<X>_s1.ocv` is the confidentiality model without one
  freshness condition: `NO_IK_FRESH` (the recipient identity key is
  corrupted before the send, so the adversary signs its own prekey),
  `NO_PK_FRESH` (test to a revealed prekey), `NO_EXCLUDE` (the recipient
  decrypts the test output for the adversary) and `NO_SAMELEN` (contents
  of different lengths). Each removal allows a trivial attack, and
  CryptoVerif reports `Could not prove bit secrecy of b`.

## Proof hints

The auth models use one hint, `crypto uf_cma_corrupt(sign) ikseed`
(`signM ikM` or `signE ikE` for suite 0x02), followed by `success`. The
conf models use `crypto uf_cma_corrupt(...)`, `simplify`,
`crypto ind_cca2(kencap) pks` and then the automatic strategy. The
signature assumption must be applied before the KEM assumption, so that
the prekey of the test is known to be an honest secret prekey. The hints
are in the `proof { }` blocks of the templates.

## Not modelled

* Time: `not_after`, the 30-day and 2-day deadlines, the 60-second
  challenge lifetime and "now". `not_after` is signed data chosen by the
  adversary.
* State machines, which the Lean model covers: sequence numbers and
  `last_sequence`, deletion of a one-time prekey after use (here the
  adversary may decrypt any number of times, which only helps it), "a
  sender does not encrypt twice to the same one-time prekey", the
  retirement status table and its transitions, relay storage and deletion
  rules, retrieval batches and Retrieval Acks, outstanding Fetches and
  peer-record rate limits.
* Effects of retirement. The models prove who signed a Revocation,
  Rotation or successor, not what a node or relay does with it. A retired
  key is not prevented from being used; the adversary may corrupt it
  instead.
* Contents. Data, Acknowledgment, Data Request, Relay List and Retirement
  Notice are opaque `content` with a `content_type`. The RelayList
  structure, the Revocation or Rotation carried in a Retirement Notice,
  and the `message_hash` of an Acknowledgment are not parsed.
* Transport (stream and datagram, address verification), Publish and
  Fetch messages, the relay's checks on Publish, and the Outer Header
  fields other than `suite` and `body_length`.
* Byte-level parsing. Encodings are injective functions (`[data]`); the
  Lean model proves unique parsing.
* Cross-suite interaction. Each model has identity keys of one suite.
  Every signed string contains the signer's suite at a fixed position
  after the label, so a signature for one suite cannot verify as one for
  another suite even if an Ed25519 key were reused. This follows from the
  encodings and is not modelled. Successors of another suite are not
  verified (`new_suite` must equal the model's suite in
  `OverifySuccessor`), but Rotations naming any `new_suite` are covered.
* Prekey compromise is static: the adversary chooses when a prekey is
  generated whether its private key is revealed. Identity-key compromise
  is adaptive. The test requires the recipient's identity key to be
  uncorrupted when the sender verifies the Bundle, not when it fetched it.
* KEM public-key validity (the FIPS 203 check), the all-zero X25519
  shared secret, and the derivation of the key-schedule PRF from HKDF.
* Quantum adversaries. The standard-library assumptions are stated for
  classical adversaries. The post-quantum claims of the specification
  need the same assumptions to hold against quantum adversaries, which
  CryptoVerif does not check.
* Tightness. The bounds carry the usual `NU` and `NT` factors.

## Relation to the Lean model

The Lean model (`formal/Pqsm`) treats the primitives as abstract
functions with three security hypotheses, stated in
`formal/Pqsm/Crypto.lean`:

* `Unforgeable C signedBy`: a signature that verifies under the key of
  `N` was made by the holder of that key on that data;
* `NodeIdInjective C`: SHA-256 has no collision on identity keys;
* `SuccessorHashInjective C`: SHA-256 has no collision on `successor`
  fields.

The Lean theorems that take these hypotheses hold in every execution in
which no signature is forged under an honest, uncorrupted key and no
SHA-256 collision occurs. For a corrupted key, `signedBy` includes
whatever the adversary signs, which the Lean statements allow. The
CryptoVerif results bound the probability that such a forgery or
collision occurs: `Psign` (`PsignM` or `PsignE` for suite 0x02) in
queries (b), (b'), (e) and (g) for a forgery, `Phash` for a collision on
identity keys and `Phash2` for a collision on `successor` fields. Adding
these terms bounds the probability that a Lean conclusion fails. That
union bound is done on paper and is not checked by a tool.

The fourth Lean structure, `Crypto.Correct`, is correctness, not
security. The CryptoVerif macros contain the matching correctness
equations (`Verify(pk, m, Sign(sk, m))`, `Decap(Encap(pk)) = ss`,
`AEAD.Open(AEAD.Seal(...))`). Sizes are not modelled here; the PoC test
vectors check them.

Confidentiality, sender hiding and forward secrecy, properties (a), (c)
and (d), cannot be stated in the Lean model. They rest on IND-CCA2 of
X-Wing, the key-schedule PRF and the AEAD, and are proved only here. In
the other direction, the state-machine properties listed under "Not
modelled" are proved only in Lean.
