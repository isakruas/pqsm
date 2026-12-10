# Lean 4 model of PQSM

This directory holds a Lean 4 model of the protocol specified in
`../draft-ruas-cfrg-pqsm.md`. The specification is the only source: every
definition follows its text, and every theorem states a property that the
text claims or requires. The model is symbolic. Cryptographic algorithms
are abstract functions, and their security properties are explicit
hypotheses (see [Hypotheses](#hypotheses)). The computational side of
those hypotheses is covered by the CryptoVerif models in `cryptoverif/`.

## Building and checking

The toolchain is `leanprover/lean4:v4.36.0`. The model uses Lean core only
and has no dependencies.

```
lake build
grep -rn "sorry\|native_decide\|^axiom" Pqsm/
```

The build must succeed without warnings, and the grep must print nothing:
the model has no `sorry`, no `native_decide` and declares no axiom.

`Pqsm/Axioms.lean` runs `#print axioms` on every main theorem during the
build. Each depends only on `propext`, `Classical.choice` and
`Quot.sound`. The same file runs `#eval` checks on a toy instance.

## Files

| File | Contents |
|------|----------|
| `Pqsm/Bytes.lean` | `Bytes = List UInt8`, big-endian `uint8/16/32/64`, `ZERO_ID` |
| `Pqsm/Codec.lean` | Small verified codec library: encoder, decoder, well-formedness, round-trip proofs |
| `Pqsm/Format.lean` | Suites 0x01–0x02 with sizes (Nik, Nsig, Npk, Nenc, Nt), message types 0x01–0x0B, content types 0x01–0x05, RelayAddress, RelayList (validity `relayListValid`), Contact, the bodies of Retrieve Request, Challenge, Retrieve, Retrieval End and Retrieval Ack, Outer Header, SealedBody, InnerMessage, contents, PrekeyRecord, Publish/Fetch/Bundle/Revocation/Rotation bodies, the Successor structure, `encode*` / `decode*` |
| `Pqsm/FormatLemmas.lean` | Field-level descriptions of the encoders and of well-formedness; decoding depends on the supported suites only through the `suite` of the Outer Header |
| `Pqsm/Crypto.lean` | Abstract crypto (`Crypto`), correctness (`Crypto.Correct`), security hypotheses (`Unforgeable`, `NodeIdInjective`, `SuccessorHashInjective`), NodeID, signed data (message, prekey, revocation, rotation, successor, `retrieve_signed_data`), `info` |
| `Pqsm/Node.lean` | Node state (peer table, retirement table, outstanding Fetches, held Bundles, own retirement, Retirement messages sent and accepted), the retirement status table (`nextStatus`), validity of a Rotation (`validRotation`), the successor check (`successorVerified`, `successorVerifiedIn`, `verifyLater`), `receive` / `receiveDetailed` (steps 1–2 and the dispatch), `receiveSealedDetailed` (steps 1–12), `processBundle`, `processRetirement` (rules 1–3, `concernedBy`), `sendFetch`, `buildSealed`, `buildRevocation`, `buildRotation`, the sender model `sendRun` |
| `Pqsm/Receive.lean` | `Accepts`: the conditions under which a Sealed Message is accepted (`receive_iff`); dispatch lemmas; characterisations of `processBundle` and `checkRetirement` |
| `Pqsm/Trace.lean` | `runTrace` (receiving a list of (time, message) pairs) and helper lemmas |
| `Pqsm/Relay.lean` | Relay: Publish, Fetch (expiry filtering, answer for a retired Node Identifier), Retirement messages, storage of Sealed Messages (only for a receiver with a Publish accepted in the last 30 days, `lastPublish`), forgetting of one-time ids, the transport rule (`relayRecv`), `relayRun` / `relayRunAll` / `relayRunE` |
| `Pqsm/Transport.lean` | Stream framing (`frameCodec`, `encodeStream`, `decodeStream`), datagrams |
| `Pqsm/Owner.lean` | The honest node as an actor: `nodeStep` / `nodeRun` over operations (generate prekeys, publish, fetch, send from held Bundles, pre-sign, revoke, rotate, send a kept copy again, sign as a successor, delete keys, receive), due deletions (`housekeep`), application of the node's own Retirement messages to its state (`recordOwn`), answers (`respond`), `followSuccessors` |
| `Pqsm/SuiteNode.lean` | Node State split as in "Node State": per suite (`SuiteNode`: own Node Identifiers, one retirement table, outstanding Fetches, held Bundles, one-time prekeys used) and per identity key (`KeyState`: key pair, prekeys, sequence counter, peer table, own retirement, Retirement messages sent and accepted); `SuiteNode.view`, `SuiteNode.recv`, `SuiteNode.step`/`run`, `SuiteNode.suiteView` (a supported suite without identity key), `PNode` (one state per supported suite) |
| `Pqsm/Retrieval.lean` | Relays of a node and retrieval: the relay table with the `sequence` of the Relay List of each entry, and the sending rule (`RNode`, a layer over `SuiteNode`; `RelayTable.onEvent`); the relay list of one key with its publish and retrieval times (`KeyRelays`, `mustRetrieve`); verifying a successor later (`ROp.verifyLater`); the relay side of retrieval per stream connection with numbered batches (`Conn`, `connStep`, `connPush`, `connRun`); the node side (`retrieveMessage`, `nodeBatch`, `RNode.rateOnly`) |
| `Pqsm/Theorems/*.lean` | T1–T14 (table below); `Limits.lean` holds the stated limits; `SuiteNode.lean` covers several identity keys of one suite and the step-10 exception |
| `Pqsm/Theorems/ToySuite.lean`, `ToyRelay.lean` | Closed non-vacuity theorems and limits on the toy instance, proved by `decide` |
| `Pqsm/Axioms.lean` | `#print axioms` for each main theorem, and `#eval` checks on the toy instance |

## Theorems

| # | Lean name(s) | Spec section |
|---|--------------|--------------|
| T1 | `T1_message_decode_encode`, `T1_message_encode_decode`, `T1_message_injective`, `T1_sealed`, `T1_publish`, `T1_fetch`, `T1_bundle`, `T1_revocation`, `T1_rotation`, `T1_inner`, `T1_record`, `T1_content`, `T1_header_checks`, `T1_sealed_body_length`, `T1_publish_body_length`, `T1_bundle_body_length`, `T1_fetch_body_length`, `T1_revocation_body_length`, `T1_rotation_body_length`, `T1_decode_any_receiver`, `T1_successor`, `T1_relay_address`, `T1_relay_list`, `T1_contact`, `T1_retrieval_messages`, `T1_retrieval_body_lengths` | Message Format, Prekey Records, Relay Addresses and Contacts, Retrieval Messages |
| T2 | `T2_reject_unchanged`, `T2_accept_frame`, `T2_bundle_frame`, `T2_retirement_frame` | Conventions ("reject"), Receiving a Sealed Message (step 12 and the paragraph after it), Processing a Bundle, Processing a Retirement Message |
| T3 | `T3_replay_rejected`, `T3_sequences_increasing`, `T3_one_time_prekey_used_once`, `T3_peer_records_persist`, `T3_sender_one_time_once`, `T3_sender_one_time_once_nodup`, `T3_node_one_time_once`, `T3_node_one_time_fresh`, `T3_suite_one_time_once`, `T3_node_one_time_never_twice`, `T3_suite_one_time_never_twice`, `T3_accepted_by_one_key`, `T3_batch_resend_harmless`, `T3_resent_rejected_unchanged` | Receiving (steps 5, 10, 12), Node State, Sending a Sealed Message, Security Considerations (Replay protection) |
| T4 | `T4_completeness`, `T4_completeness_detailed`, `T4_delivery_through_relay` | Encryption, Sending a Sealed Message, Receiving, Retrieving Stored Messages |
| T5 | `Toy.T5_nonvacuous`, `Toy.T9_nonvacuous_revocation`, `Toy.T9_nonvacuous_rotation`, `Toy.T9_nonvacuous_equivocation`, `Toy.T5_two_keys_nonvacuous`, `Toy.T5_own_ids_nonvacuous`, `Toy.T5_a2_nonvacuous`, `Toy.T5_keyless_successor_nonvacuous`, `Toy.T5_relay_list_nonvacuous`, `Toy.T5_retrieval_nonvacuous`, `Toy.T5_relay_table_keeps_newest`, `Toy.T5_rate_limited_retrieved_again`, `Toy.T5_successor_fetchable`, `Toy.T5_withheld_ack_keeps_batch`, `Toy.T5_one_time_grace`, `Toy.T5_withheld_then_new_connection` | The MUST rules can all be met together |
| T6 | `T6_authentication`, `T6_binding`, `T6_peer_ik_consistent` | Inner Message (signature binding), Security Considerations (Authentication), Receiving (last paragraph) |
| T7 | `T7_forward_secrecy`, `T7_no_readd`, `T7_one_time_held_at_retrieval` | Prekeys, step 12, Retrieving Stored Messages, Security Considerations (Forward secrecy) |
| T8 | `T8_prekey_authenticity`, `T8_prekey_authenticity_unique`, `T8_bundle_answers_fetch`, `T8_bundle_replay_rejected`, `T8_bundle_after_timeout`, `T8_bundle_replay_rejected_after_timeouts`, `T8_bundle_lifetimes`, `T8_suite_bundle_once`, `T8_bundles_at_most_fetches`, `T8_retirement_ends_all_fetches`, `T8_relay_forward`, `T8_relay_one_time_once`, `T8_relay_one_time_once_from`, `T8_relay_no_expired` | Prekey Records, Processing a Bundle, Relay Behavior |
| T9 (node) | `T9_retired_sender_rejected`, `T9_accepted_sender_active`, `T9_status_monotone_step`, `T9_status_monotone`, `T9_retired_never_accepted`, `T9_once_retired`, `T9_retirement_authentic`, `T9_retirement_authentic_unique`, `T9_table_justified_step`, `T9_table_justified`, `T9_reject_unchanged`, `T9_notice_checked`, `T9_notice_rejected`, `T9_retirement_frame`, `T9_concerned_only`, `T9_concerned_only_trace`, `T9_bundle_not_retired`, `T9_no_bundle_once_retired`, `T9_no_send_to_retired`, `T9_rules_complete`, `T9_equivocation_check`, `T9_equivocation_revokes`, `T9_same_rotation_rejected`, `T9_revocation_revokes`, `T9_revoked_final`, `T9_conflicting_rotations_revoke`, `T9_revocation_complete`, `T9_rotation_complete`, `T9_second_rotation_complete`, `T9_own_revocation_complete`, `T9_notice_complete`, `T9_first_contact_notice`, `T9_first_contact_notice_accepted`, `T9_retired_sender_announces`, `T9_retired_sender_announces_effect`, `T9_retired_sender_announces_only`, `T9_owner_rotation_reaches_holder` | Retirement Status, Processing a Retirement Message, Receiving (steps 2, 10, 11, 12), Processing a Bundle, Revocation, Rotation |
| T9 (same messages, same status) | `T9_validity_same_for_all`, `T9_status_depends_on_set`, `T9_status_of_set`, `T9_node_status_is_join`, `T9_nodes_same_status`, `T9_every_change_is_a_join`, `T9_node_conflict_always_revokes`, `T9_node_revocation_always_revokes`, `T9_relay_status_is_join`, `T9_relays_same_status`, `T9_relay_node_same_status`, `T9_relay_conflict_always_revokes`, `T9_relay_revocation_always_revokes` | Rotation ("Every party that supports `suite` therefore reaches the same decision"), Retirement Status ("does not depend on the order … nor on the suites"), Security Considerations |
| T9 (successor, hash) | `T9_verified_successor_agreed`, `T9_verify_later_sound`, `T9_honest_successor_verified`, `T9_rotation_only_as_signed`, `T9_successor_collision_accepted`, `T9_agreeing_rotations_same_verification` | Rotation (`rotation_signed_data`, "the successor is verified"), Processing a Retirement Message |
| T9 (relay) | `T9_relay_status_step`, `T9_relay_status_monotone`, `T9_relay_no_bundle_for_retired`, `T9_relay_retire_deletes`, `T9_relay_answers_evidence`, `T9_relay_run_evidence`, `T9_relay_retirement_authentic`, `T9_relay_evidence_at_node`, `T9_relay_evidence_convinces_node`, `T9_relay_answer_at_node`, `T9_fetch_for_successor_learns`, `T9_relay_conflicting_rotations_revoke`, `T9_relay_revoked_final` | Relay Behavior, Retirement Messages at a Relay, Rotation |
| T9/T10 (per suite, any number of keys) | `T9_suite_status_is_join`, `T9_suite_retired_sender`, `T9_suite_no_bundle_for_retired`, `T10_suite_no_send_to_retired`, `T9_suite_once_retired`, `T10_suite_own_messages_applied`, `T10_own_message_never_news`, `T10_own_retirement_noted_in_other_key`, `T10_foreign_rotation_exposes_only_retired_key`, `T10_foreign_rotation_after_forget` | Node State, Retirement Status, Processing a Retirement Message, Processing a Bundle, Sending a Sealed Message |
| T9/T10 (supported suite without identity key) | `T9_keyless_suite_learns`, `T9_suite_fetch_outstanding`, `T9_supported_suite_learns`, `T9_unsupported_suite_rejected`, `T9_keyless_no_sealed`, `T10_keyless_sends_nothing`, `T9_peer_gets_retirement_directly`, `T9_retired_sender_only_revokes` | Node State, Processing a Retirement Message, Retiring One's Own Identity Key, Security Considerations (Retirement) |
| T10 | `T10_own_retirement_permanent`, `T10_retired_outputs`, `T10_rotation_allowed`, `T10_only_first_rotation`, `T10_one_successor`, `T10_no_rotation_once_revoked`, `T10_no_rotation_after_revocation`, `T10_accepted_revocation_noted`, `T10_no_rotation_after_accepted_revocation`, `T10_own_revocation_accepted`, `T10_first_rotation_resent`, `T10_exposed_owner_resends_own_rotation`, `T10_resent_rotation_revokes_holders`, `T10_resent_rotation_alone_gives_own_succession`, `T10_keyholder_revocation_sent`, `T10_retired_signs_no_succession`, `T10_presign_does_not_retire`, `T10_presigned_revocation_sent`, `T10_sending_retires`, `T10_no_key_no_signature`, `T10_key_deadline`, `T10_key_stays_deleted`, `T10_prekey_key_deadlines`, `T10_accepted_within_deadlines`, `T10_sends_only_to_unexpired`, `T10_held_bundles_not_retired`, `T10_no_send_to_retired`, `T10_never_sends_to_retired`, `T10_no_fetch_for_revoked`, `T10_no_outstanding_fetch_for_revoked`, `T10_own_messages_applied`, `T10_own_retirement_accepted`, `T10_own_copy_rejected`, `T10_conflicting_own_rotation`, `T10_sent_kept`, `T10_sequence_increasing`, `T10_prekey_ids_unique`, `T10_follow_bounded`, `T10_follow_only_verified`, `T10_prekey_generated_bounded`, `T10_prekey_lifetime_bounded`, `T10_suite_sends_only_to_unexpired`, `T10_own_rotation_signed` | Retiring One's Own Identity Key, Node State, Prekeys, Sending a Sealed Message, Sequence Numbers, Processing a Retirement Message, Security Considerations (Recovery from compromise) |
| T10 (own record in Node State) | `T10_own_record`, `T10_resend_decided_by_node_state`, `T10_resend_after_conflict_or_revocation`, `T10_no_rotation_signed_when_exposed`, `T10_exposed_node_sends_only_its_copy` | Node State, Retiring One's Own Identity Key, Processing a Retirement Message, Security Considerations ("does not sign a Rotation") |
| T11 | `T11_no_answer_to_rejected`, `T11_no_answer_to_bundle_or_retirement`, `T11_no_answer_to_ack_or_notice`, `T11_request_answered`, `T11_data_answer`, `T11_answer_sound`, `T11_answer_wellformed`, `T11_suite_answer_by_accepting_key`, `T11_suite_retired_key_no_answer` | Message Exchanges, Inner Message (contents) |
| T12 | `T12_relay_forwards`, `T12_relay_forward_sound`, `T12_relay_no_forward_to_revoked`, `T12_relay_revoked_no_mail`, `T12_forget_frame`, `T12_forget_only_expired`, `T12_relay_forget_one_time`, `T12_relay_forget_one_time_from`, `T12_relay_forget_fresh` | Relay Behavior (storing, forgetting), Retirement Messages at a Relay (last paragraph) |
| T13 | `T13_frame_split`, `T13_frame_sound`, `T13_stream_roundtrip`, `T13_stream_sound`, `T13_stream_injective`, `T13_message_frames`, `T13_datagram_exact`, `T13_datagram_one_message`, `T13_large_message_stream`, `T13_fetch_size`, `T13_bundle_size`, `T13_sealed_size`, `T13_retirement_message_size`, `T13_valid_retirement_size`, `T13_retirement_answer_size`, `T13_retirement_numbers`, `T13_retirement_within_accepted_size`, `T13_verified_rotation_size`, `T13_unverified_fetch_rejected`, `T13_other_messages_any_transport`, `T13_only_fetch_answered`, `T13_run_unverified_fetches_ignored`, `T13_run_only_fetch_answered`, `T13_unverified_retrieval_rejected` | Transport, IANA Considerations (`Nik + Nsig`) |
| T14 | `T14_relay_list_valid`, `T14_relay_list_not_from_retired`, `T14_relay_table_sources`, `T14_last_relay_list_highest`, `T14_relay_table_no_regress`, `T14_stale_relay_list_ignored`, `T14_sends_to_bundle_relay`, `T14_successor_fetchable`, `T14_successor_fetchable_later`, `T14_bundle_within_store_window`, `T14_no_mail_without_publish`, `T14_retrieve_authentic`, `T14_retrieve_by_key_holder`, `T14_challenge_single_use`, `T14_retrieve_not_reusable`, `T14_revoked_cannot_retrieve`, `T14_deleted_only_after_ack`, `T14_unknown_ack_ignored`, `T14_withheld_batch_kept`, `T14_no_batch_while_waiting`, `T14_closed_inert`, `T14_push_batch`, `T14_push_in_order`, `T14_one_relay_in_order`, `T14_earlier_before_later`, `T14_ack_after_processing`, `T14_rate_limited_accepted_later`, `T14_removed_relay_retrieved`, `T14_removed_relay_retrieved_once_after`, `T14_removed_relay_released` | Inner Message (Relay List), Relay Addresses and Contacts, Retrieval Messages, Node State (relay table, relay list), Receiving (steps 7, 10, 12), Relays of a Node, Relay Behavior, Retrieving Stored Messages, Transport, Security Considerations |
| Limits | `Limit_notice_has_suite_of_sealed_message`, `Limit_cross_suite_successor_cannot_notify`, `Limit_retired_cannot_acknowledge`, `Limit_reordered_message_rejected`, `Limit_fetch_for_rotated_ends_by_timeout`, `Limit_exposed_prekey_served_until_expiry`, `Limit_exposed_owner_without_means`, `Limit_exposed_owner_without_means_reachable`, `Limit_successor_not_dealt_with`, `Limit_peer_sequence_out_of_reach`, `Limit_sequence_exhausted_no_notice`, `Limit_retired_one_time_lost`, `Toy.Limit_relays_reorder_loss` | See [Stated limits](#stated-limits) |

## Hypotheses

The cryptographic algorithms are fields of a structure `Crypto`.
`Crypto.validPublicKey` is an abstract predicate for a valid KEM public
key: `Npk` bytes and the FIPS 203 §7.2 check of the ML-KEM encapsulation
key; the X25519 component can be any 32 bytes. Theorems take the
following properties of `Crypto` as hypotheses.

`Crypto.Correct C` states correctness only. The hash output is 32 bytes;
keys, signatures and `enc` have the sizes of the size table; `Seal` adds
`Nt` bytes; `Verify(pk, m, Sign(sk, m)) = true` for generated key pairs;
`OpenBase(enc, sk, info, aad, ctx.Seal(aad, pt)) = some pt` where
`(enc, ctx) = SetupBaseS(pk, info)`; generated public keys satisfy
`validPublicKey`. It is used by T4, T5, `T11_answer_wellformed` (for the
size of SHA-256 only), `T9_owner_rotation_reaches_holder` and the
completeness theorems of T9: `T9_revocation_complete`,
`T9_rotation_complete`, `T9_second_rotation_complete`,
`T9_own_revocation_complete`, `T9_notice_complete`,
`T9_first_contact_notice`, `T9_first_contact_notice_accepted` and
`T9_honest_successor_verified`.

`Unforgeable C signedBy` states that a signature that verifies under `pk`
was made on data in `signedBy s pk`, the data that the holder of `pk`
signed. It is a symbolic model of existential unforgeability under
chosen-message attack (EUF-CMA). It constrains the signed data only, not
the signature bytes, so it is not strong unforgeability: a second valid
signature on data that the holder signed is allowed. It is used by
`T6_authentication`, `T6_binding`, `T8_prekey_authenticity*`,
`T8_bundle_answers_fetch`, `T9_retirement_authentic*`,
`T9_table_justified*`, `T9_relay_retirement_authentic`,
`T9_verified_successor_agreed`, `T9_verify_later_sound`,
`T9_rotation_only_as_signed`, `T14_retrieve_authentic`,
`T14_retrieve_by_key_holder` and `T14_retrieve_not_reusable`.

`NodeIdInjective C` states `nodeId s ik = nodeId s ik' → ik = ik'`. It
stands for SHA-256 collision resistance on Node Identifiers. It is used by
`T6_authentication`, `T6_binding`, `T6_peer_ik_consistent`,
`T8_prekey_authenticity_unique`, `T9_retirement_authentic_unique`,
`T14_retrieve_by_key_holder` and `T14_retrieve_not_reusable`.

`SuccessorHashInjective C` states `sha256 a = sha256 b → a = b`. It stands
for SHA-256 collision resistance on the `successor` field of a Rotation.
It is used only by the last part of `T9_rotation_only_as_signed` (the
accepted `successor` is, byte for byte, the one that the key signed) and
by `T9_agreeing_rotations_same_verification`. Without it, two Rotations
that agree can carry different `successor` fields with the same
signature (`T9_successor_collision_accepted`), which affects only the
successor check. Validity, the status, "same messages, same status" and
the `new_suite` and `new_node_id` parts of `T9_rotation_only_as_signed`
hold without it.

All other theorems use no cryptographic hypothesis: T1, T2, T3, T7, the
rest of T8, T9 and T11, T10, T12, T13, the rest of T14 and every `Limit_*`
theorem.

T5 builds a toy instance `Toy.crypto` that is correct but insecure, and
proves `Toy.crypto_correct`. The hypotheses of T4 and of the T9
completeness theorems can therefore all hold at once.

Some theorems have further hypotheses on the state or the run:

* "Same messages, same status" needs no hypothesis on the suites that a
  party supports other than that of `N`. A node must be concerned by `N`
  (rule 2) when it processes the messages: `concernedBy C s none N = true`
  at the start, which a recorded status then keeps true. Two parties must
  start from the same status of `N`, for example none.
  `T9_node_status_is_join`, `T9_nodes_same_status` and
  `T9_relay_node_same_status` are about Retirement messages received as
  messages of type 0x05 or 0x06 (`runTrace`). A message carried in a
  Retirement Notice is processed only if the Sealed Message passes steps
  1 to 10 and the rate limit; `T9_every_change_is_a_join` covers each such
  step.
* `T9_relay_evidence_convinces_node` needs the node not to be ahead of the
  relay (`StatusLe (s.retired N) (some st)`). Without it, the node ends at
  the relay's status or at revoked (`T9_relay_evidence_at_node`,
  `T9_relay_answer_at_node`).
* `T9_concerned_only` needs no peer record for `N` in the table of any
  key of the suite, no status, no outstanding Fetch and no held Bundle for
  `N`, and `N` not among the node's own Node Identifiers.
* `T10_resent_rotation_revokes_holders` and
  `T10_resent_rotation_alone_gives_own_succession` need the node's own
  Rotation `R1` to be a valid Rotation of its key. For a Rotation that the
  node built, this follows from `Crypto.Correct` (`parse_buildRotation`).
* `T10_held_bundles_not_retired`, `T10_no_outstanding_fetch_for_revoked`
  and `T10_own_messages_applied` need their invariant at the start, for
  example no Bundle held, no Fetch outstanding and no Retirement message
  sent. `T10_suite_own_messages_applied`, `T10_own_message_never_news` and
  `T10_own_retirement_noted_in_other_key` need `SuiteApplied` at the
  start. `T10_prekey_lifetime_bounded` needs a start without prekeys.
* `T3_node_one_time_once` and `T3_suite_one_time_once` need operation
  times that never decrease. `T12_relay_forget_one_time` needs event times
  that never decrease and an empty relay at the start (the `_from` variant
  takes the invariant `OtpInv` instead).
* T4 needs the sender to be known to the receiver already, or the rate
  limit not to be exceeded (`rl rcv now = false`).
* `T7_one_time_held_at_retrieval` takes the clocks as hypotheses: the
  message is stored at `ts ≤ te + d` with `d ≤ 1 day` (clock difference
  plus transit), and retrieved at `tr < ts + 1 day`. The key must not be
  retired so long that its prekey deletions are due.

## Modelling choices

### Node State

A `SuiteNode` is the state of one suite: its identity keys (`keys`, each
a `KeyState`), one retirement table, the outstanding Fetches, the held
Bundles and the one-time prekeys used. A key whose state was deleted
stays as `KeyState.remnant`, so the list of keys is also the list of the
node's own Node Identifiers.

A `State`, the object of `Node.lean` and `Owner.lean`, is the view of one
key together with its suite (`SuiteNode.view`). The rules are written
once, for that view. Two fields carry what the view needs from the other
keys: `peersElsewhere` (rule 2, first case: "a peer record for `N` in the
peer table of one of its identity keys of that suite") and `ownIds` ("one
of its own Node Identifiers", in step 8, rule 2 and the rule on
exposure). For a node with one key both are empty.

`SuiteNode.recv` processes a Sealed Message with the key named by
`receiver` (no such key: rejected, as in step 4) and any other message
with the suite. Bundles and Retirement messages change only shared
fields. After an accepted Retirement message for one of its own Node
Identifiers, the key of that identifier is marked exposed and keeps the
message (`noteAccepted`), whichever key's view processed it. A Retirement
Notice that one key sends for another own key needs that key's
permission (`othersAllow`). `SuiteOp.forgetKey` is the MAY "delete the
state of that identity key, except the Retirement messages", allowed when
the key is retired, has no prekey and its identity private key is
deleted.

A `PNode` maps each supported suite to its state and each unsupported
suite to `none`; a message of an unsupported suite is rejected. A
supported suite in which the node has no identity key is a `SuiteNode`
with `keys = []`. It processes Bundles and Retirement messages with
`suiteView`, sends Fetches (`SuiteOp.fetch`; a Fetch carries no
signature) and cannot send a Sealed Message. In that view the field
`State.keyless` keeps the empty `ikPk` from counting as an own Node
Identifier. The other suites that the node supports are the set
`otherSuites`, used only in the successor check, never in validity or in
the status.

### Receiving

Step 2 sends a Bundle (type 0x04) to `processBundle` and a Revocation or
Rotation (0x05, 0x06) to `processRetirement`; any other type except 0x01
is rejected. A Bundle carries no Node Identifier, so `processBundle`
matches it to the outstanding Fetch for `N = SHA256(… || ik)` and removes
one occurrence of `N` from the outstanding Fetches. Only an accepted
message changes state. The local timeout of a Fetch (a SHOULD) is the
explicit operation `dropFetch`.

Step 10 (`noticeForSender`) lets a Sealed Message from a retired sender
pass only if it is a Retirement Notice whose content decodes as a
Revocation or Rotation of the receiver's suite for the sender itself
(`retirementSubject`, decoding only). Rules 1–3 then decide in step 11.

The step-11 limit on creating new peer records is an abstract oracle
`rl : RateLimit` (`State → Nat → Bool`, true when exceeded).

Step 7 for a Relay List: `contentLengthOk 5` requires the size of the
smallest RelayList (6 bytes), and `relayListContentOk` requires that the
content decodes as a valid RelayList.

### Retirement

`nextStatus` is the status table. `checkRetirement` is rules 1–3, with
the three cases of rule 2 in `concernedBy`; the third case, "the content
of a Retirement Notice whose `sender` is `N`", enters through the argument
`via`. `applyRetirement` records the status, removes every outstanding
Fetch for `N` and discards the held Bundles of `N`. A Retirement Notice is
checked in step 11 in the state before step 12 and applied in step 12.

The Rotation decoder does not depend on the supported suites. It reads
`ik`, `new_suite` (any byte), `new_node_id` and `signature`, and takes the
rest of the body as `successor`. Validity (`validRotation C X`) is
conditions 1 to 3 and takes no argument for the supported suites. The
model also refuses a Rotation that names the retired identity itself
(condition 1). A status "rotated" holds `new_suite` as a byte,
`new_node_id` and `SHA256(successor)`. A claim (`RetClaim`) is what a
valid message says: revoke, or rotate with these three values. Two
Rotations agree exactly when their claims are equal.

"The successor is verified" is `successorVerified C sup X b`: the
receiver supports `new_suite`, `successor` is a Successor structure of
that suite, `new_node_id` is the Node Identifier of `new_ik`, and the
successor's signature verifies. It is not part of the state. "Informs the
application … whether the successor is verified" is the function
`successorVerifiedIn C s M` of the accepted message. "MAY verify the
successor later, from any copy of a Rotation that agrees with the
recorded status" is `verifyLater C s M`, which returns no state. The
application rule "MUST NOT treat `new_node_id` as the successor of `N`
unless the successor is verified" is the argument `ver` of
`followSuccessors`, which stops at a successor that is not verified.

### The node's own key

`State.own` holds the claim of the Rotation sent, whether a Revocation was
sent, whether the key is treated as exposed, the time of first sending or
accepting, and whether the key is deleted. `State.presigned` is a
Revocation signed in advance. `State.sent` holds the copies of the
Retirement messages that the node sent, each with its claim, and
`State.accepted` the Retirement messages for its own Node Identifier that
it accepted, directly or in a Retirement Notice. These are the two lists
that "Node State" names. `State.acceptedRevocation` is derived from
`accepted`.

"Before a node sends a Retirement message for its own identity key to any
party, it applies the message to its own state" is `recordOwn`, applied
by `revoke`, `rotate` and `resend` together with the append to `sent`.
Every accepted Retirement message for the own Node Identifier sets
`exposed` (`ownExposed`). The rules of "Retiring One's Own Identity Key"
apply from the first sending or accepting, and the 30-day deadlines count
from that moment. A node that treats its key as exposed is under the same
rules as one that sent a Retirement message.

`mayRotate` lets a node sign and send a Rotation only if it has sent no
Retirement message, has accepted none for its own Node Identifier and
does not believe the key exposed. A node signs and sends a Rotation in
one step, so the only Rotation it ever signs is the first Rotation that
it sent. `resend` sends a kept copy again; for a Rotation,
`mayResendRotation` requires that the copy is the first Rotation that the
node sent and that it has sent and accepted no Revocation. Whether the
node treats its key as exposed, or still holds it, does not matter here:
this is the "SHOULD send the copy that it kept again" of "Processing a
Retirement Message". No operation sends a Rotation for the node's own key
that it accepted. A Retirement Notice that carries a Retirement message
for the node's own key is under the same rules (`mayInner`, `mayCopy`):
it carries only a copy of a message that the node already sent, and a
Rotation only when the node may send it. The theorems on what a node
sends use `NodeOut.ownClaim`, which covers the message itself and the
notice. `NodeOp.signSuccessor` is the signature of this identity as the
successor of another one; it is refused once the key is retired.

### Deletions and prekeys

`housekeep` runs at the start of every operation and deletes at the last
moment that the specification allows: a one-time prekey two days after
its `not_after`; a signed prekey 30 days after it was replaced or 30 days
after its `not_after`, whichever comes first; every prekey private key
and the identity private key 30 days after the first Retirement message;
expired held Bundles. Deletion of the identity key is a flag
(`keyDeleted`), and every signing operation is refused when it is set.
On acceptance, `receiveDetailed` deletes the private key of the one-time
prekey used.

Prekey Record validity includes `not_after ≤ now + 2592000` (30 days) for
both kinds. The owner gives both kinds a `not_after` at most 29 days after
generation (`genSigned`, `genOneTime`). The Publish kind constraints are
enforced by the decoder.

### Sending

A Fetch for a revoked Node Identifier is refused; a Fetch for a rotated
one is sent. `sendRun` is a sender over explicit Bundles
(`T3_sender_one_time_once`); `nodeRun` sends from the Bundles the node
holds (`T3_node_one_time_once`). `sendFromBundle` uses a held Bundle, and
`selectPrekey` takes its one-time prekey only if it has not expired and
is not in `usedOneTime`.

`respond` gives the answer to a received byte string. The SHOULD (answer
a Data Request) is always followed; the MAY (acknowledge Data) is the
application's choice `App.ack`. Answers are sent with `NodeOp.send`, so a
retired identity sends none. `SuiteNode.answerOp` sends the answer with
the key that accepted the message.

### Relay

A relay stores `ik`, the signed prekey (replaced only by one with a later
`not_after`) and the one-time prekeys in order, each id once. It
remembers each one-time `prekey_id` with the `not_after` it was stored
with; `relayForget` (a MAY) drops remembered ids whose `not_after` has
passed. `relayRun` is a relay that never forgets and `relayRunE` one that
may. At Fetch time the relay deletes expired records (SHOULD) and never
puts an expired record in a Bundle (MUST).

A relay rejects a Publish for a retired Node Identifier, answers a Fetch
for one with the stored Retirement messages, and never deletes a status.
It makes no successor check. On a Revocation it keeps only the Revocation
(the MAY "delete the Rotations"), so what it stores is its answer. A
relay that keeps the Rotations gives the same answer.

The SHOULDs on storage are modelled as the behaviour of a conforming
relay: it neither stores nor hands out a Sealed Message for a revoked
Node Identifier and deletes those it stores. It stores a Sealed Message
only for a receiver for which it accepted, in the last 30 days, a Publish
with a valid signed prekey (`RelayEntry.lastPublish`). The output
`.forward M` of `relaySealed` records that the relay holds `M`; the
message reaches the node through retrieval. `relayRecv` takes the
transport, and rejects a Fetch over a datagram transport that does not
verify source addresses.

### Relays of a node and retrieval

The relay table and the sending rule are a layer (`RNode`) over the state
of a suite. An entry holds a relay list and the `sequence` of the Relay
List it came from. It is set by a Contact of the suite (which keeps the
recorded `sequence`), by a Relay List content that any key of the suite
accepts in step 12 when it is newer than the recorded one, and, for the
verified successor of an accepted Rotation of `N` that has no entry, by
the relay list of `N` without a sequence (`RelayTable.onEvent`).
`ROp.verifyLater` sets the same entry when the successor is verified
later. The table is per suite, so a successor's entry is recorded only
for a successor of the same suite. A Bundle is identified by its content
(`sameBundle`: identity key, signed prekey and the one-time prekey if one
is used). A Fetch goes to a relay of the list of `N`, and a Sealed
Message to a relay that answered with a Bundle that agrees with the one
used.

Retrieval is a state machine per stream connection (`Conn`). It holds the
last unused Challenge (suite, Node Identifier of the Retrieve Request,
challenge, time), the authenticated Node Identifier, the batches waiting
for a Retrieval Ack with their numbers (at most one, by `ConnInv`), the
messages sent on the
connection and the next batch number. "Follows a Challenge" is read as
"the last one". A Retrieve is checked as in step 4, with the window
`now < t + 60`; the challenge is then used, and a rejected Retrieve
closes the connection. An accepted Retrieve gives batch 0, every stored
message in the order stored. A connection serves one retrieval: after an
accepted Retrieve a Retrieve Request is ignored, so a further Retrieve
finds no unused Challenge and is rejected by step 4. A Retrieval Ack
deletes the messages of the waiting batch with its number; an Ack naming
no waiting batch is ignored. `connPush` is the MAY "send Sealed Messages
that arrive later, as further batches", with the stored messages not yet
sent on the connection, and only when no batch waits. `connClose` is the
node closing the connection after withholding an Ack. `ConnEv` and
`connRun` interleave messages on one connection, pushes, closing and
messages that the relay receives from elsewhere. The relay's own
addresses `own` and the 32 random bytes of each Challenge are inputs.

The node signs `retrieve_signed_data` with its identity key, processes
each batch in order and acknowledges it after processing every message
(`nodeBatch`). It withholds the Ack when it rejected a message only
because of its rate limit (`RNode.rateOnly`: rejected with the limit,
accepted without it).

`KeyRelays` holds the relay list of one key with the time of the last
Publish and of the last retrieval at each relay. A removed relay stays to
be retrieved until a retrieval at or after 30 days after the last Publish
there (`mustRetrieve`).

## Stated limits

Each `Limit_*` theorem shows a consequence of the rules that the
specification states and keeps.

* `Limit_notice_has_suite_of_sealed_message`: every accepted Retirement
  Notice carries a Retirement message of the suite of the Sealed Message.
* `Limit_cross_suite_successor_cannot_notify`: no Sealed Message of a
  suite other than `X` that carries a Retirement message of suite `X` is
  accepted, so a successor of another suite cannot send a Retirement
  Notice for its predecessor.
* `Limit_retired_cannot_acknowledge`: a node that has retired its key
  sends no Sealed Message other than a Retirement Notice, so no
  Acknowledgment.
* `Limit_reordered_message_rejected`: of two accepted messages of one
  sender, the second has the greater `sequence`; a message that arrives
  after a later one is rejected at step 10.
* `Toy.Limit_relays_reorder_loss`: two messages of one sender at two
  relays, retrieved in the wrong order, lose the earlier one; through one
  relay both are accepted (`T14_one_relay_in_order`).
* `Limit_fetch_for_rotated_ends_by_timeout`: a Fetch for a rotated `N`
  answered with the Rotation already accepted is rejected and stays
  outstanding until the local timeout. It does not change what the node
  accepts.
* `Limit_exposed_prekey_served_until_expiry`: a relay keeps a stored
  signed prekey, and keeps handing it out, when its replacement does not
  have a later `not_after`. No honest node encrypts to a prekey after its
  `not_after` (`T10_sends_only_to_unexpired`).
* `Limit_exposed_owner_without_means`: a node that treats its key as
  exposed, has deleted it, holds no Revocation signed in advance, has
  sent none and has sent no Rotation sends no Retirement message and no
  Sealed Message in any run. `Limit_exposed_owner_without_means_reachable`
  shows that this state is reached. In every other case the node can
  cancel the succession (`T10_keyholder_revocation_sent`,
  `T10_presigned_revocation_sent`,
  `T10_exposed_owner_resends_own_rotation`).
* `Limit_successor_not_dealt_with`: a node records no status for a
  successor that it has not dealt with; a Retirement message for it is
  rejected. A Fetch for the successor lets the node learn it
  (`T9_fetch_for_successor_learns`).
* `Limit_peer_sequence_out_of_reach`: a peer whose `last_sequence` for
  `N` is 2^64 - 1 accepts no Sealed Message from `N`, Retirement Notices
  included. `Limit_sequence_exhausted_no_notice`: a key whose counter is
  at 2^64 - 1 sends no Sealed Message. In both cases the peer still
  accepts the Retirement message itself from a relay
  (`T9_peer_gets_retirement_directly`).
* `Limit_retired_one_time_lost`: once the 30-day deletion deadline of a
  retired key is due, the key holds no prekey private key, whatever their
  `not_after`. A message to a one-time prekey of that key can then no
  longer be decrypted, despite the two days of grace.

Some other consequences have ordinary theorems. A retired sender can
deliver Retirement messages for itself in Retirement Notices and nothing
else (`T9_retired_sender_announces_only`). A relay rejects a Revocation
for an `N` that two Rotations revoked (`T9_relay_revoked_final`). A node
that sends its own Rotation again cancels the other succession only at
the parties that have it; a party that had nothing is left at the node's
own succession (`T10_resent_rotation_alone_gives_own_succession`). A node
without its key signs no Retirement Notice (`T10_no_key_no_signature`),
so it can reach its peers only with another identity key of the same
suite. Rule 2 makes a node ignore a Retirement message for a Node
Identifier that it does not deal with, so two nodes that receive the same
messages can differ for that reason alone (`T9_concerned_only`).

A relay that forgets a one-time `prekey_id` after its `not_after` can
store the same id again if the owner publishes it again (the `#eval` in
`Axioms.lean` gives `[8, 8]`). `T8_relay_one_time_once` is for a relay
that never forgets (`relayRun`). For a relay that forgets (`relayRunE`)
`T12_relay_forget_one_time` holds: the second Bundle is sent after the
`not_after` of the one-time prekey in the first
(`T12_relay_forget_fresh`). Since the owner keeps `prekey_id` unique per
identity key (`T10_prekey_ids_unique`), the case does not arise.

## Not modelled

* Computational security. Unforgeability and collision resistance are
  hypotheses, and confidentiality (HPKE) cannot be expressed in this
  model: T7 and `T10_prekey_key_deadlines` state which keys are deleted
  and when, not what an attacker can compute. The claims of "Security
  Considerations" about what an attacker can decrypt, and about
  quantum-capable attackers, have no theorem here (see `cryptoverif/`).
* Fresh randomness. "PQSM uses a new HPKE context for every message": the
  sender's randomness is an argument of `buildSealed`, and its freshness
  cannot be expressed.
* Mandatory suite. The supported suites are a parameter
  (`State.supports`, `Relay.supported`) and the theorems hold for every
  choice, so "Implementations MUST support suite 0x01" is neither used
  nor enforced. A node always supports the suite of its own state.
* Maximum body length. For "MUST accept messages with a `body_length`
  up to 65535", the decoder puts no bound on `body_length` below 2^32, the
  size of the field; T1 holds for every well-formed message.
* Restarts. The state is a value that is never lost, which is what
  "including across restarts" requires.
* A node that starts to support another suite later. `otherSuites` is a
  field that no operation changes; the `#eval` of `verifyLater` changes
  it by hand.
* Rotations that a node signs in advance and does not send.
* A node forwarding a Revocation of its own key that it accepted. The MAY
  "store the Retirement messages it accepts, and forward them" is not
  used for the node's own key, which is a conforming choice.
* Links between suites. Each suite is a separate `SuiteNode`, and a
  `PNode` only dispatches and has no send operation. The theorems on
  several keys are about one suite. A Retirement Notice signed "with
  another identity key" of the same suite is an operation of that key,
  allowed by `othersAllow` only for a copy that the retired key may send.
  The rules on what a node sends for its own key are therefore proved for
  the Retirement messages and Retirement Notices that the state of that
  key sends. `PNode` does not tie each suite's `otherSuites` to the
  suites that have a state in it; a consistent node has them equal.
* Timing SHOULDs. A run is any sequence of operations, so these are
  possible in `nodeRun` but not forced: replace the signed prekey every 7
  days; rotate every 90 days; send the Retirement message to peers;
  publish the successor's prekeys before a Rotation; send a Revocation or
  the copy of its own Rotation after accepting a foreign Rotation; Fetch
  a rotated `N` before trusting its successor; start the successor's
  retirement table as a copy; use one transport per recipient; retrieve
  from each relay at least once a day; send the Relay List to peers when
  it changes; limit the rate of sending to one peer's relays.
* Relay resource limits: rate limits on Retirement messages and on
  storage, and the MAY to delete unretrieved messages under storage
  limits. The relay model accepts every valid message.
* The rate limit is a function of the state of a key and the time, so
  "the limit allows" is a hypothesis on that function.
* Network. Addresses and connections are abstract: the relay's own
  addresses are a parameter, there is one `Conn` per stream connection,
  and the relay state is shared between them. Node and relay share one
  clock, with one `now` per step. The relay keeps the waiting batch of a
  closed connection. Relays do not exchange messages with each other.
* The text form of a Contact (`pqsm1:` and base64url) and the syntax of
  `host` (DNS name, IPv4, IPv6).
* The destinations of Publish and Retirement messages (the relays of the
  key) are not tracked by `RNode`. `KeyRelays` is not linked to the
  prekeys that a key publishes, so in `T14_removed_relay_retrieved` the
  bound `not_after ≤ t + 30 days` is a hypothesis; it is what
  `validRecord` enforces at the relay when it accepts the Publish.

Some theorems are narrower than the property they illustrate:

* The non-vacuity theorems are about concrete toy runs (`decide` on the
  toy instance), not existential statements over every correct instance.
  `Toy.T5_nonvacuous` covers content types 0x01–0x03. Acceptance of a
  Retirement Notice (0x04) is shown by `T9_notice_complete` and
  `T9_first_contact_notice_accepted` under the conditions of
  `HonestSetup`, and on the toy instance by `Toy.T5_a2_nonvacuous`.
* The prekey-lifetime theorems are about `nodeRun` (one key); a key of a
  `SuiteNode` runs the same `nodeStep` on its view.
* `T10_own_rotation_signed` is about the state of one suite.
* `T8_bundles_at_most_fetches` is over received byte strings without new
  Fetches in between; each Fetch adds one to the bound.
* `SuiteNode.answerOp` states the answer policy as a function. `SuiteOp`
  lets a run send any allowed message with any key, and
  `T11_suite_answer_by_accepting_key` says which operation is the answer.
* `T14_earlier_before_later` is about one relay run after the messages
  are stored. Acks on other connections of the same Node Identifier in
  between delete only messages that the node processed there.
* Verifying a successor later, and the successor's relay table entry, are
  modelled for a successor of the node's own suite only.
