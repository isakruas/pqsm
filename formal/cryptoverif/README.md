# Computational proofs of PQSM in CryptoVerif

This directory proves, with CryptoVerif 2.13, that the composition of the
PQSM primitives is secure under standard cryptographic assumptions, with
explicit probability bounds. It covers the part that the Lean model in
`formal/Pqsm` leaves abstract: Lean proves the logical and state
properties with cryptography as hypotheses; CryptoVerif proves that those
hypotheses and the confidentiality properties hold computationally.

The source of truth is `draft-ruas-cfrg-pqsm.md`. Every model follows its
sections "Cipher Suites", "Signatures", "Node Identifiers", "Prekey
Records", "Sealed Message", "Inner Message", "Retrieval Messages",
"Revocation", "Rotation", "Encryption", "Receiving a Sealed Message",
"Retrieving Stored Messages", "Processing a Bundle", "Sending a Sealed
Message" and "Security Considerations".

## How to run

    ./run.sh               # everything (about 30 s after the image is built)
    ./run.sh pqsm_conf_s1.ocv

`run.sh` builds the Docker image `pqsm-cryptoverif` (Alpine, OCaml from the
distribution, CryptoVerif 2.13 downloaded from cryptoverif.inria.fr and
checked against its SHA-256 in the `Dockerfile`), then, inside it:

1. generates the six models `pqsm_{auth,conf}_{s1,s2_mldsa,s2_ed25519}.ocv`
   from the templates in `src/` with `m4` (do not edit the generated files);
2. runs CryptoVerif on every `.ocv`/`.cv` file of this directory and fails
   unless each one ends with `All queries proved.`;
3. generates and runs the sanity models of `sanity/` (see below), and
   fails unless each one leaves its query unproved.

Logs are written to `logs/`. Docker is rootless here: no `--user`.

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

All the assumptions are macros of the CryptoVerif standard library
(`default.ocvl`); no other axiom, lemma or `equation` about the
primitives is added. The only `equation`s in the models are the length
facts of `Zc`/`Z` (an Inner Message's length depends only on its content's
length).

| Primitive | Assumption | Macro |
|-----------|------------|-------|
| X-Wing (MLKEM768-X25519) | IND-CCA2 KEM, multi-key | `IND_CCA2_KEM` |
| HPKE key schedule, base mode (HKDF-SHA256) | PRF keyed by the KEM shared secret, input `info`, output `(key, base_nonce)` | `PRF_1`, `random_split_2` |
| ChaCha20Poly1305 | IND-CPA and INT-CTXT, nonce-based | `AEAD_nonce` |
| Ed25519 (suite 0x01) | EUF-CMA, deterministic, multi-key, adaptive corruption | `UF_CMA_det_signature` |
| ML-DSA-65 + Ed25519 (suite 0x02) | EUF-CMA of ONE component, the other one totally broken | `UF_CMA_proba_signature` + `det_signature`, or `proba_signature` + `UF_CMA_det_signature` |
| SHA-256 (NodeID, `SHA256(successor)`) | collision resistance | `FixedCollisionResistant_hash_1` |

Notes on the assumptions:

* Signatures: only EUF-CMA is needed (and used). Every property below is
  about signed data, never about the signature bytes. See finding F1 on
  the spec's claim of strong unforgeability for suite 0x02.
* The key schedule is treated as a PRF of the shared secret, as in Alwen,
  Blanchet, Hauck, Kiltz, Lipp, Riepel, "Analysing the HPKE Standard",
  Eurocrypt 2021, whose model `examples/hpke/keyschedule.prf.ocv` (in the
  CryptoVerif distribution) derives it from HKDF-Extract/Expand being
  PRFs. That derivation is not re-run here.
* Suite 0x02: the composite public key is the pair of the component keys,
  the signature the pair of signatures, and verification is the
  conjunction (spec "Signatures"). Each suite-0x02 model assumes one
  component EUF-CMA and gives the private key of the other component to
  the adversary as soon as the identity key is generated. Proving every
  query in both variants shows that the composite is EUF-CMA, for the
  uses PQSM makes of it, as soon as either component is.

## Model

Common to all models:

* `NU` honest nodes, each with one identity key of the suite (adaptive
  corruption: oracle `Ocorrupt` returns the private key at any time).
  The adversary controls the network and every relay (except the honest
  relays of (e)), creates its own identities, and chooses every input of
  the honest nodes: recipients, Bundles, content types, contents, sequence
  numbers, prekey ids, kinds and expiry times.
* One signing key per identity, used in all six contexts of the spec:
  `prekey_signed_data`, `message_signed_data`, `retrieve_signed_data`,
  `revocation_signed_data`, `rotation_signed_data`,
  `successor_signed_data`. The honest node signs for the adversary
  Prekey Records, Inner Messages, Retrieves (any challenge, any relay
  address), its Revocation, Rotations naming any successor, and
  successor data naming any retired key.
* Encodings: every signed string is `sd(label, payload)`, i.e.
  `"PQSM-v1-" || label || 0x00 || payload`. Labels contain no `0x00`, so
  the prefix up to the first `0x00` determines the label; `sd` is
  therefore injective, and the six label constants are distinct. Inside a
  context every field has a size fixed by the suite or by an earlier
  field, so each payload encoding is injective (`[data]`). This is a fact
  of the byte formats of the spec (also defined in
  `formal/Pqsm/Crypto.lean`), not a cryptographic assumption.
* Each `...H` event of a correspondence is executed only if the claimed
  signer is an honest node whose identity key is not corrupted at that
  moment (a model-only test with `find`/`defined`, the standard way of
  stating "the key was not compromised before").

`pqsm_auth_*` (signature-based properties): honest nodes send (real
HPKE encryption to the prekey of the Bundle that the adversary gives),
receive, verify Bundles, sign Retrieves and Retirement messages; a
verifier checks Revocations, Rotations and successors; `NL` honest relays
run the challenge/Retrieve exchange. The prekey private keys are given to
the adversary: the receiver accepts any plaintext for any encapsulation,
since whoever holds the prekey private key can produce that ciphertext.
Authentication is thus proved even when every prekey of the recipient is
compromised.

`pqsm_conf_*` (indistinguishability): a left-or-right test oracle with a
global bit `b`. The adversary names two honest senders `s0, s1`, two
contents `c0, c1` of the same length, sequence numbers, a content type
and a Bundle for an honest recipient; sender `s_b` verifies the Bundle
and sends `c_b`. Prekeys are "secret" (private key never given to the
adversary: a prekey deleted before any compromise) or "revealed" (private
key given with the Prekey Record). The test is answered only if the
recipient's identity key is not corrupted when the sender verifies the
Bundle and the prekey is not a revealed one. Every other key can be
compromised at any time, before or after the test: all identity keys
(including the recipient's after the test and both senders' at any
time) and all revealed prekeys. Honest recipients decrypt any message
with any secret prekey, any number of times, and give the whole Inner
Message to the adversary, except for the exact output of a test.

## Results

All 27 queries (9 per suite variant: 8 in `pqsm_auth_*`, 1 in
`pqsm_conf_*`) are proved: each of the six models ends with `All queries
proved.`. Parameters: `NU` honest nodes;
`#O` is the number of calls to oracle `O`; `Psign`, `PsignM`, `PsignE`
are the EUF-CMA advantages (per key), `Psigncoll`, `PcollM`, `PcollE` the
probabilities of a public-key collision, `Phash`/`Phash2` the collision
probabilities of SHA-256 on identity keys / successor fields, `Pkem` the
IND-CCA2 advantage of X-Wing for `#OnewPrekey` keys, `Pkemcoll`/`Pctcoll`
the probabilities of a KEM public key / encapsulation collision, `Pprf`
the key-schedule PRF advantage, `Penc`/`Pencctxt` the IND-CPA/INT-CTXT
advantages of ChaCha20Poly1305 for one key. The `time_i` and the length
arguments are printed in full in `logs/`.

### Suite 0x01, `pqsm_auth_s1.ocv`

The common term is
`E1 = NU * Psign(time_1, 2*NX + 1 + NQ + NS + NP, max length of signed data) + 6*Phash + 3*Phash2`.

| Query | Bound printed by CryptoVerif |
|-------|------------------------------|
| (b) `event(AcceptH(r, s, h, e, t, q, c)) ==> event(Sent(r, s, h, e, t, q, c))` | `E1 + 3 * NU^2 * Psigncoll` |
| (h) same with `t = CT_RELAYLIST` (0x05) | `E1 + 3 * NU^2 * Psigncoll` |
| (h) same with `t = CT_RETNOTICE` (0x04) | `E1 + 3 * NU^2 * Psigncoll` |
| (b') `event(PrekeyOkH(n, k, i, a, p)) ==> event(Published(n, k, i, a, p))` | `E1 + 2 * NU^2 * Psigncoll` |
| (e) `inj-event(RelayAcceptH(a, n, ch)) ==> inj-event(Retrieve(n, ch, a))` | `E1 + 2 * NU^2 * Psigncoll + 0.5 * #OretrieveRequest^2 / \|challenge\|` |
| (g) `event(AcceptRevocationH(n)) ==> event(SignedRevocation(n))` | `E1 + 2 * NU^2 * Psigncoll` |
| (g) `event(AcceptRotationH(n, ns, nn, succ)) ==> event(SignedRotation(n, ns, nn, succ))` | `E1 + 2 * NU^2 * Psigncoll` |
| (g) `event(SuccessorOkH(nn, os, on)) ==> event(SignedSuccessor(nn, os, on))` | `E1 + 2 * NU^2 * Psigncoll` |

Meaning:

* (b) If an honest node `r` accepts a Sealed Message as coming from the
  Node Identifier `s` of an honest node whose key is not corrupted at
  that time, with Envelope Header `h` (suite, `body_length`, `receiver`,
  prekey kind and id), encapsulation `e`, content type `t`, sequence `q`
  and content `c`, then `s` sent exactly that to `r`. Non-injective:
  replay is excluded by the sequence numbers, which the Lean model covers
  (`T3_replay_rejected`, `T3_sequences_increasing`).
* (h) Relay List and Retirement Notice contents are instances of (b): an
  accepted Relay List from `N` was sent by `N`, with the same sequence.
* (b') A sender that accepts a Prekey Record for an honest, uncorrupted
  `N` uses a prekey that `N` published with that kind, id and expiry.
* (e) An honest relay with address `a` accepts a Retrieve for an honest,
  uncorrupted `N` on the connection of challenge `ch` only if `N`'s key
  holder signed a Retrieve for `ch` and `a`; injective, so a signed
  Retrieve is accepted at most once, and a Retrieve signed for another
  relay is never accepted by this one.
* (g) An accepted Revocation for `N` was signed by `N`; an accepted
  Rotation for `N` was signed by `N` with the same `new_suite`,
  `new_node_id` and the same complete `successor` field (by collision
  resistance of `SHA256(successor)`); a verified successor `nn` signed
  `successor_signed_data` naming the same retired suite and `N`. Together:
  the retired key named the successor, and the successor agreed.
* (f) Domain separation: each query holds while the adversary obtains,
  from the same key, signatures in the five other contexts (and the
  sanity models below show that the events are reachable). A signature
  produced in one context is therefore never accepted in another.

### Suite 0x01, `pqsm_conf_s1.ocv`

| Query | Bound printed by CryptoVerif |
|-------|------------------------------|
| (a)+(c)+(d) `secret b [cv_bit]` | `(2 * NU^2 + 20 * #Osend * NU) * Psigncoll + (2 * #OnewPrekey^2 * NT^2 + 18 * #OnewPrekey * #Odecrypt * NT) * Pctcoll + 2 * NT * Pprf(time_3, 1) + (4 * #OnewPrekeyRevealed^2 + 6 * #OnewPrekeyRevealed * #OnewPrekey + 20 * #OnewPrekey * #Osend + 22 * #OnewPrekey^2) * Pkemcoll + 2 * Pkem(time_2, #OnewPrekey, NT + #Osend, #Odecrypt) + 2 * NU * Psign(time_1, NT + 2 * NX + 1 + NQ + NS + NPr + NP, ...) + 6 * Phash + 2 * NT * Pencctxt(time_4, 1, ND, ...) + 2 * NT * Penc(time_5, 1, ...) + 2 * NT * Penc(time_6, 1, ...)` |

The one query covers:

* (a) confidentiality of the content (test with `s0 = s1`);
* (c) sender hiding from the relay: the identity, identity key, sequence
  number and signature of the sender are indistinguishable (test with
  `c0 = c1`); the relay still sees the recipient, prekey kind and id,
  sizes and timing, as the spec says;
* (d) forward secrecy: after the test, the adversary may corrupt the
  identity keys of the recipient and of both senders, and holds every
  revealed prekey (signed or one-time) of every node; only the test's
  prekey must never have been revealed, which is the case of a one-time
  prekey whose private key was deleted when the message was accepted, or
  of any prekey after its deletion deadline.

### Suite 0x02

The same queries are proved in the two composite variants, with the
EUF-CMA term of the assumed component (`PsignM` or `PsignE`) in place of
`Psign`, `PcollM` and `PcollE` terms in place of `Psigncoll`, and otherwise the same
terms (the conf models have `12 * Phash` instead of `6 * Phash`). Exact
lines: `logs/pqsm_{auth,conf}_s2_{mldsa,ed25519}.log`, for example

    RESULT Proved forall c: bitstring, q: seqn, t: ctype, e: kemct, h: header, s, r: nodeid; event(AcceptH(r, s, h, e, t, q, c)) ==> event(Sent(r, s, h, e, t, q, c)) up to probability 3 * Phash2 + NU * PsignM(time_1, 2 * NX + 1 + NQ + NS + NP, ...) + 6 * Phash + 3 * NU^2 * PcollE + 3 * NU^2 * PcollM

### Sanity models

`run.sh` also checks 22 models that must NOT be proved:

* `sanity/reach_<E>_<suite>.ocv`: the query "event `E` never happens",
  for each of the six events of the correspondences, in the three
  variants. It is not provable, so no correspondence above is vacuous.
* `sanity/conf_<X>_s1.ocv`: the confidentiality model without one
  freshness condition: `NO_IK_FRESH` (recipient identity key corrupted
  before the send: the adversary signs its own prekey), `NO_PK_FRESH`
  (test to a revealed prekey), `NO_EXCLUDE` (the recipient decrypts the
  test output for the adversary), `NO_SAMELEN` (contents of different
  lengths). Each removal allows a trivial attack, and CryptoVerif then
  reports `Could not prove bit secrecy of b`.

## Proof hints

The auth models use one hint, `crypto uf_cma_corrupt(sign) ikseed`
(`signM ikM` or `signE ikE` for suite 0x02), then `success`. The conf
models use `crypto uf_cma_corrupt(...)`, `simplify`,
`crypto ind_cca2(kencap) pks` and then the automatic strategy: the
signature assumption must be applied before the KEM assumption so that
the prekey of the test is known to be an honest secret prekey. The hints
are in the `proof { }` blocks of the templates.

## Not modelled

* Time: `not_after`, the 30-day and 2-day deadlines, the 60-second
  challenge lifetime, and "now". `not_after` is signed data chosen by the
  adversary.
* State machines covered by Lean only: sequence numbers and
  `last_sequence` (replay protection), deletion of a one-time prekey
  after use (the model lets the adversary decrypt any number of times,
  which only helps it), "a sender does not encrypt twice to the same
  one-time prekey", the retirement status table and its transitions
  (revoked/rotated/conflicting Rotations), relay storage and deletion
  rules, retrieval batches and Retrieval Acks, outstanding Fetches,
  peer-record rate limits.
* Retirement effects: the models prove who signed a Revocation, Rotation
  or successor, not what a node or relay does with it; a retired key is
  not prevented from being used (the adversary may corrupt it instead).
* Contents: Data, Acknowledgment, Data Request, Relay List and Retirement
  Notice are opaque `content` with a `content_type`; the RelayList
  structure, the carried Revocation/Rotation inside a Retirement Notice,
  and Acknowledgment `message_hash` are not parsed.
* Transport (TCP/UDP datagram transport, address verification), Publish
  and Fetch messages, the relay's own checks on Publish, and the Outer
  Header fields other than `suite` and `body_length`.
* Byte-level parsing: encodings are injective functions (`[data]`); the
  Lean model proves the unique-parsing facts.
* Cross-suite interaction: each model has identity keys of one suite.
  Every signed string contains the signer's suite at a fixed position
  after the label, so a signature for one suite cannot verify as one for
  another suite even if an Ed25519 key were reused; this is argued from
  the encodings, not modelled. Successors of another suite are not
  verified in the model (`new_suite` must equal the model's suite in
  `OverifySuccessor`; Rotations naming any `new_suite` are covered).
* Prekey compromise is static (the adversary chooses at generation time
  whether a prekey's private key is revealed); identity-key compromise is
  adaptive. The test requires the recipient's identity key to be
  uncorrupted when the sender verifies the Bundle, not when it fetched it.
* KEM public-key validity (FIPS 203 check), the all-zero X25519 shared
  secret case, and the derivation of the key-schedule PRF from HKDF (see
  Assumptions). Quantum adversaries: the assumptions are stated for
  classical adversaries in the CryptoVerif standard library; the
  post-quantum statements of the spec require the same assumptions to
  hold against quantum adversaries, which CryptoVerif does not check.
* Multi-instance tightness: the bounds have the usual `NU` and `NT`
  factors.

## Findings

F1 (classification (c), wording). "Security Considerations" says the
properties assume "that the signature scheme is strongly unforgeable (for
suite 0x02, as long as either component is)". The parenthetical does not
hold for strong unforgeability: if Ed25519 is broken (e.g. by a quantum
computer) but ML-DSA-65 is SUF-CMA, an attacker who sees a suite 0x02
signature `sigM || sigE` on `m` can produce a different valid Ed25519
signature `sigE'` on `m` (with the Ed25519 private key, any nonce gives a
valid signature) and outputs `sigM || sigE'`, a new valid signature on an
already-signed message; symmetrically if ML-DSA is broken. The composite
is EUF-CMA as soon as either component is (proved above for every use in
PQSM), and SUF-CMA only if both components are. PQSM needs only EUF-CMA:
every property here is proved under EUF-CMA. A possible fix of the text:
"that the signature scheme is existentially unforgeable (for suite 0x02,
as long as either component is)". The non-malleability of Ed25519
signatures required in "Signatures" stays useful for agreement between
implementations, not for these properties.

No genuine protocol weakness was found: every query was proved, and the
sanity models show that the freshness conditions are needed only where
the spec says so.

## Relation to the Lean model

The Lean model (`formal/Pqsm`) takes three security hypotheses and one
correctness structure (`formal/Pqsm/Crypto.lean`):

| Lean hypothesis | Used by | Justified here by |
|-----------------|---------|-------------------|
| `Unforgeable C signedBy` (verification succeeds only on data the key holder signed) | T6 `T6_authentication`, `T6_binding`; T8 `T8_prekey_authenticity`, `T8_bundle_answers_fetch`; T9 `T9_retirement_authentic*` | The auth queries: (b) for `message_signed_data`, (b') for `prekey_signed_data`, (e) for `retrieve_signed_data`, (g) for `revocation_signed_data`, `rotation_signed_data`, `successor_signed_data`, each with the domain separation (f). Computationally, `Unforgeable` holds for honest keys not corrupted at the time of verification, except with the printed probability; for a corrupted key, `signedBy` must include whatever the adversary signs, as Lean's statement allows. |
| `NodeIdInjective C` | T6 (uniqueness of the signer, `T6_peer_ik_consistent`), T8 `T8_prekey_authenticity_unique`, T9 `_unique` | Collision resistance of SHA-256 on identity keys (`NID`, term `Phash`); the proofs use it to identify `sender_ik` with the honest key whose hash is `sender`. |
| `SuccessorHashInjective C` | T9 (Rotations agree/conflict on `SHA256(successor)`) | Collision resistance of SHA-256 on successor fields (`SH`, term `Phash2`), used by (g) for Rotations. |
| `Crypto.Correct` | T4 (completeness), T5 (non-vacuity), T11 | Not a security property. The CryptoVerif macros contain the matching correctness equations (`Verify(pk, m, Sign(sk, m))`, `Decap(Encap(pk)) = ss`, `AEAD.Open(AEAD.Seal(...))`); the sizes are not modelled here and are checked by the PoC test vectors. |

What CryptoVerif adds that Lean cannot state: confidentiality, sender
hiding and forward secrecy ((a), (c), (d)), which rest on IND-CCA2 of
X-Wing, the key-schedule PRF and the AEAD, and the probability bounds.

What remains purely logical (Lean only, no cryptographic content):
replay protection by `sequence` and `last_sequence` (T3), single use
and deletion of one-time prekeys (T3, T7: `T7_forward_secrecy` states
which private keys are deleted and when; (d) here states what that
deletion buys computationally), the retirement status
machine and its permanence (T9/T10), relay rules on Publish, Fetch,
Bundle and stored messages, the retrieval state machine (challenge use,
batches, Retrieval Ack), outstanding Fetches, rate limits, unique
parsing of every message (T1), rejection without state change (T2), and
the owner rules (T10).
