# ECDP — Lean 4 formalization

A formal model of `../draft-ruas-cfrg-ecdp.md`, which is the only source.
Toolchain: `leanprover/lean4:v4.36.0`. Plain Lean core, no dependencies.

```
lake build        # builds everything; Ecdp/Axioms.lean prints `#print axioms`
```

No `sorry`, no new `axiom`, no `native_decide`. Every main theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Files

| File | Contents |
|------|----------|
| `Ecdp/Bytes.lean` | `Bytes = List UInt8`, big-endian `uint8/16/32/64`, `ZERO_ID` |
| `Ecdp/Codec.lean` | Small verified codec library (encoder, decoder, well-formedness, round-trip proofs) |
| `Ecdp/Format.lean` | Suites 0x01–0x04 with sizes (Nik, Nsig, Npk, Nenc, Nt), message types, content types, Outer Header, SealedBody, InnerMessage, contents, PrekeyRecord, Publish/Fetch/Bundle bodies, `encode*` / `decode*` |
| `Ecdp/FormatLemmas.lean` | Field-level descriptions of the encoders and of well-formedness |
| `Ecdp/Crypto.lean` | Abstract crypto (`Crypto`), correctness (`Crypto.Correct`), security hypotheses (`Unforgeable`, `NodeIdInjective`), NodeID, signed data, `info` |
| `Ecdp/Node.lean` | Node state (including outstanding Fetches), `receive` / `receiveDetailed` (steps 1–2 with the dispatch), `receiveSealedDetailed` (steps 1–12, Sealed branch), `processBundle`, `validateBundle`, `sendFetch`, `buildSealed` |
| `Ecdp/Receive.lean` | `Accepts`: the conditions under which a Sealed Message is accepted (`receive_iff`); dispatch lemmas |
| `Ecdp/Trace.lean` | `runTrace` (receiving a list of (time, message) pairs), helper lemmas |
| `Ecdp/Relay.lean` | Relay model: Publish, Fetch (with expiry filtering), `relayRun` |
| `Ecdp/Theorems/*.lean` | T1–T8 |
| `Ecdp/Axioms.lean` | `#print axioms` for each main theorem, plus `#eval` checks on the toy instance |

## Theorems

| # | Lean name(s) | Spec section |
|---|--------------|--------------|
| T1 | `T1_message_decode_encode`, `T1_message_encode_decode`, `T1_message_injective`, `T1_sealed`, `T1_publish`, `T1_fetch`, `T1_bundle`, `T1_inner`, `T1_record`, `T1_content`, `T1_header_checks`, `T1_sealed_body_length`, `T1_publish_body_length`, `T1_bundle_body_length`, `T1_fetch_body_length` | Message Format (Outer Header, Sealed Message, Inner Message, Publish, Fetch, Bundle), Prekey Records |
| T2 | `T2_reject_unchanged`, `T2_accept_frame`, `T2_bundle_frame` | Conventions ("reject"), Receiving a Sealed Message (step 12 and the paragraph after it), Processing a Bundle |
| T3 | `T3_replay_rejected`, `T3_sequences_increasing`, `T3_one_time_prekey_used_once`, `T3_peer_records_persist`, `T3_sender_one_time_once`, `T3_sender_one_time_once_nodup` | Receiving (steps 5, 10, 12), Node State, Sending a Sealed Message, Security Considerations (Replay protection) |
| T4 | `T4_completeness`, `T4_completeness_detailed` | Encryption, Sending a Sealed Message, Receiving |
| T5 | `Toy.T5_nonvacuous` | All of Receiving: the MUST rules can all be met together |
| T6 | `T6_authentication`, `T6_binding`, `T6_peer_ik_consistent` | Inner Message (signature binding), Security Considerations (Authentication), Receiving (last paragraph) |
| T7 | `T7_forward_secrecy`, `T7_no_readd` | Prekeys, step 12, Security Considerations (Forward secrecy) |
| T8 | `T8_prekey_authenticity`, `T8_prekey_authenticity_unique`, `T8_bundle_answers_fetch`, `T8_bundle_replay_rejected`, `T8_bundle_after_timeout`, `T8_bundle_replay_rejected_after_timeouts`, `T8_bundle_lifetimes`, `T8_relay_forward`, `T8_relay_one_time_once`, `T8_relay_one_time_once_from`, `T8_relay_no_expired` | Prekey Records, Processing a Bundle, Relay Behavior |

## Hypotheses

* `Crypto.validPublicKey` is an abstract predicate for "valid public key for
  the KEM": `Npk` bytes, the FIPS 203 §7.2 check, and a valid traditional component.
* `Crypto.Correct C` (correctness only): hash output is 32 bytes; keys,
  signatures and `enc` have the sizes in the size table; `Seal` adds `Nt` bytes;
  `Verify(pk, m, Sign(sk, m)) = true` for generated key pairs;
  `OpenBase(enc, sk, info, aad, ctx.Seal(aad, pt)) = some pt` where
  `(enc, ctx) = SetupBaseS(pk, info)`; generated public keys satisfy `validPublicKey`.
  **Used by T4 and T5 only.**
* `Unforgeable C signedBy`: a signature that verifies under `pk` was made on data
  in `signedBy s pk`, the data the holder of `pk` signed. This is a symbolic
  model of strong unforgeability. **Used by T6 (`T6_authentication`, `T6_binding`) and T8
  (`T8_prekey_authenticity*`, `T8_bundle_answers_fetch`).**
* `NodeIdInjective C`: `nodeId s ik = nodeId s ik' → ik = ik'`. This stands in
  for SHA-256 collision resistance. **Used by `T6_authentication`, `T6_binding`,
  `T6_peer_ik_consistent` and `T8_prekey_authenticity_unique`.**
* T1, T2, T3 (including `T3_sender_one_time_once`), T7, `T8_bundle_replay_rejected*`, `T8_bundle_after_timeout`, `T8_bundle_lifetimes` and `T8_relay_*` use no cryptographic hypothesis.
* T5 builds a toy `Crypto` instance that is correct but insecure (`Toy.crypto`)
  and proves `Toy.crypto_correct`. So the assumptions of T4 can all hold at once.

## Modelling choices (documented, not silent)

* A node's state is modelled for one suite. The spec keeps a separate state per
  suite, and the `suite` byte selects which one applies.
* Step 2: a Bundle (type 0x04) goes to `processBundle`; any other type except
  0x01 is rejected. A Bundle carries no Node Identifier, so `processBundle`
  matches it to the outstanding Fetch for `N = SHA256(… || ik)`. Only an
  accepted Bundle marks its Fetch answered: a rejected message changes no state.
  The local timeout is the explicit operation `dropFetch`.
* Step 11 rate limit: the node's limit on creating new peer records is an
  abstract oracle `rl : RateLimit` (`State → Nat → Bool`, true = exceeded),
  chosen by the implementation and passed to `receive`. T4 assumes the sender
  is already known or `rl rcv now = false`. T2, T3, T6 and T7 hold for every `rl`.
* Sender: the state records the one-time prekeys it has encrypted to, as
  (suite, recipient NodeID, prekey_id), plus `not_after` so that
  `forgetExpired now` can drop entries with `not_after < now`. `selectPrekey`
  and `sendFromBundle` follow step 2 of "Sending a Sealed Message"; `sendRun`
  runs a sequence of sends and forgets with non-decreasing times.
  `T3_sender_one_time_once`: if two messages go to the same one-time prekey,
  the second is sent after the first record's `not_after`, while every message
  to a one-time prekey is sent before its `not_after` (`sendRun_otp_fresh`). So
  an unexpired one-time prekey is never reused; if the owner never reuses a
  `prekey_id`, no one-time prekey is ever reused (`T3_sender_one_time_once_nodup`).
* Prekey Record validity includes `not_after ≤ now + 2592000` for kind 0x01.
* Relay forwarding is `relayForward`. It rejects anything that fails to decode,
  including a Sealed Message below the minimum `body_length`.
* "Message Exchanges" is not modelled: when to answer, the rule that an
  Acknowledgment answers only Data messages, and never acknowledging an Acknowledgment.
* The Publish kind constraints (signed prekey has kind 0x01, one-time prekeys have kind 0x02) are
  enforced by the decoder, so the relay rejects such a Publish as a whole.
* Relay:
  * It stores `ik`.
  * It stores the signed prekey when none is stored yet.
  * It processes the one-time prekeys of one Publish in order, so a repeated
    `prekey_id` within one Publish is stored only once.
  * It remembers every one-time `prekey_id` it has ever stored (forgetting
    after `not_after` is a MAY and is not modelled).
  * At Fetch time it deletes expired one-time prekeys and an expired signed
    prekey (SHOULD), and never puts an expired record in a Bundle (MUST).
