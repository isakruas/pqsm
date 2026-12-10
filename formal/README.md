# PQSM — Lean 4 formalization

A formal model of `../draft-ruas-cfrg-pqsm.md`, which is the only source.
Toolchain: `leanprover/lean4:v4.36.0`. Plain Lean core, no dependencies.

```
lake build        # builds everything; Pqsm/Axioms.lean prints `#print axioms`
```

No `sorry`, no new `axiom`, no `native_decide`. Every main theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Files

| File | Contents |
|------|----------|
| `Pqsm/Bytes.lean` | `Bytes = List UInt8`, big-endian `uint8/16/32/64`, `ZERO_ID` |
| `Pqsm/Codec.lean` | Small verified codec library (encoder, decoder, well-formedness, round-trip proofs) |
| `Pqsm/Format.lean` | Suites 0x01–0x02 with sizes (Nik, Nsig, Npk, Nenc, Nt), message types 0x01–0x0B, content types 0x01–0x05, RelayAddress, RelayList (validity `relayListValid`), Contact, the bodies of Retrieve Request, Challenge, Retrieve, Retrieval End and Retrieval Ack, Outer Header, SealedBody, InnerMessage, contents, PrekeyRecord, Publish/Fetch/Bundle/Revocation/Rotation bodies, the Successor structure, `encode*` / `decode*` |
| `Pqsm/FormatLemmas.lean` | Field-level descriptions of the encoders and of well-formedness; decoding depends on the supported suites only through the `suite` of the Outer Header |
| `Pqsm/Crypto.lean` | Abstract crypto (`Crypto`), correctness (`Crypto.Correct`), security hypotheses (`Unforgeable`, `NodeIdInjective`, `SuccessorHashInjective`), NodeID, signed data (message, prekey, revocation, rotation, successor, `retrieve_signed_data`), `info` |
| `Pqsm/Node.lean` | Node state (peer table, retirement table, outstanding Fetches, held Bundles, own retirement, the Retirement messages sent, whether a Revocation for the own key was accepted), retirement status table (`nextStatus`), validity of a Rotation (`validRotation`), the successor check (`successorVerified`, `successorVerifiedIn`, `verifyLater`), `receive` / `receiveDetailed` (steps 1–2 with the dispatch), `receiveSealedDetailed` (steps 1–12), `processBundle`, `processRetirement` (rules 1–3, `concernedBy`), `sendFetch`, `buildSealed`, `buildRevocation`, `buildRotation`, the sender model `sendRun` |
| `Pqsm/Receive.lean` | `Accepts`: the conditions under which a Sealed Message is accepted (`receive_iff`); dispatch lemmas; characterisations of `processBundle`, `checkRetirement` |
| `Pqsm/Trace.lean` | `runTrace` (receiving a list of (time, message) pairs), helper lemmas |
| `Pqsm/Relay.lean` | Relay model: Publish, Fetch (expiry filtering, answer for a retired Node Identifier), Retirement messages, storing of Sealed Messages (only for a receiver with a Publish accepted in the last 30 days, `lastPublish`), forgetting of one-time ids, the transport rule (`relayRecv`), `relayRun` / `relayRunAll` / `relayRunE` |
| `Pqsm/Transport.lean` | Stream framing (`frameCodec`, `encodeStream`, `decodeStream`), datagrams |
| `Pqsm/Owner.lean` | The honest node as an actor: `nodeStep` / `nodeRun` over operations (generate prekeys, publish, fetch, send from held Bundles, pre-sign, revoke, rotate, send a kept copy again, sign as a successor, delete keys, receive), the deletions that are due (`housekeep`), the application of each Retirement message that the node sends to its own state (`recordOwn`), answers (`respond`), `followSuccessors` |
| `Pqsm/SuiteNode.lean` | The Node State split as in "Node State": per suite (`SuiteNode`: own Node Identifiers, one retirement table, outstanding Fetches, held Bundles, one-time prekeys used) and per identity key (`KeyState`: key pair, prekeys, sequence counter, peer table, own retirement, Retirement messages sent and accepted). `SuiteNode.view` joins one key with its suite into the `State` that the rules of `Node.lean`/`Owner.lean` process; `SuiteNode.recv` (a Sealed Message with the addressed key, anything else with the suite), `SuiteNode.step`/`run` (operations of each key, adding a key, deleting the state of a retired key down to its remnant, a Fetch sent with the state of the suite), `SuiteNode.suiteView` (the state of a supported suite without identity key), `PNode` (one state per supported suite, with or without keys; a message of an unsupported suite is rejected) |
| `Pqsm/Retrieval.lean` | Relays of a node and retrieval: the relay table, with the `sequence` of the Relay List each entry came from, and the sending rule (`RNode`, a layer over `SuiteNode`: Contacts, newer Relay List contents accepted by any key of the suite, the relay list of `N` for the verified successor of a Rotation of `N` (`RelayTable.onEvent`), the relay that answered with each Bundle, Fetches only to relays of the list, each Sealed Message to the relay of its Bundle); the relay list of one key, its publish and retrieval times (`KeyRelays`, `mustRetrieve`); verifying a successor later (`ROp.verifyLater`); the relay side of retrieval per stream connection, with numbered batches (`Conn`, `connStep`, `connPush`, `connRun`); the node side (`retrieveMessage`, `nodeBatch`, which withholds the Retrieval Ack of a batch with a message rejected only because of the rate limit, `RNode.rateOnly`) |
| `Pqsm/Theorems/Retrieval.lean` | T1 for the new structures; T14 (relay lists, the relay table, the sending rule, the storage rule, retrieval); `T4_delivery_through_relay` |
| `Pqsm/Theorems/ToyRelay.lean` | Closed non-vacuity theorems for relay lists and retrieval, the round-ten scenarios after the round-eleven changes, and the witnesses of the round-eleven findings, by `decide` |
| `Pqsm/Theorems/ToySuite.lean` | Closed non-vacuity theorems for the per-suite model on the toy instance, by `decide` (kernel evaluation) |
| `Pqsm/Theorems/*.lean` | T1–T13; `Limits.lean` (documented limitations); `SuiteNode.lean` (several identity keys of one suite, the step-10 exception, the finding) |
| `Pqsm/Axioms.lean` | `#print axioms` for each main theorem, plus `#eval` checks on the toy instance |

## Theorems

| # | Lean name(s) | Spec section |
|---|--------------|--------------|
| T1 | `T1_message_decode_encode`, `T1_message_encode_decode`, `T1_message_injective`, `T1_sealed`, `T1_publish`, `T1_fetch`, `T1_bundle`, `T1_revocation`, `T1_rotation`, `T1_inner`, `T1_record`, `T1_content`, `T1_header_checks`, `T1_sealed_body_length`, `T1_publish_body_length`, `T1_bundle_body_length`, `T1_fetch_body_length`, `T1_revocation_body_length`, `T1_rotation_body_length`, `T1_decode_any_receiver`, `T1_successor`, `T1_relay_address`, `T1_relay_list`, `T1_contact`, `T1_retrieval_messages`, `T1_retrieval_body_lengths` | Message Format, Prekey Records |
| T2 | `T2_reject_unchanged`, `T2_accept_frame`, `T2_bundle_frame`, `T2_retirement_frame` | Conventions ("reject"), Receiving a Sealed Message (step 12 and the paragraph after it), Processing a Bundle, Processing a Retirement Message |
| T3 | `T3_replay_rejected`, `T3_sequences_increasing`, `T3_one_time_prekey_used_once`, `T3_peer_records_persist`, `T3_sender_one_time_once`, `T3_sender_one_time_once_nodup`, `T3_node_one_time_once`, `T3_node_one_time_fresh`, `T3_suite_one_time_once`, `T3_node_one_time_never_twice`, `T3_suite_one_time_never_twice`, `T3_accepted_by_one_key`, `T3_batch_resend_harmless`, `T3_resent_rejected_unchanged` | Receiving (steps 5, 10, 12), Node State, Sending a Sealed Message, Security Considerations (Replay protection) |
| T4 | `T4_completeness`, `T4_completeness_detailed`, `T4_delivery_through_relay` | Encryption, Sending a Sealed Message, Receiving |
| T5 | `Toy.T5_nonvacuous`, `Toy.T9_nonvacuous_revocation`, `Toy.T9_nonvacuous_rotation`, `Toy.T9_nonvacuous_equivocation`, `Toy.T5_two_keys_nonvacuous`, `Toy.T5_own_ids_nonvacuous`, `Toy.T5_a2_nonvacuous`, `Toy.T5_keyless_successor_nonvacuous`, `Toy.T5_relay_list_nonvacuous`, `Toy.T5_retrieval_nonvacuous`, `Toy.T5_relay_table_keeps_newest`, `Toy.T5_rate_limited_retrieved_again`, `Toy.T5_successor_fetchable`, `Toy.T5_withheld_ack_keeps_batch`, `Toy.T5_one_time_grace`, `Toy.T5_withheld_then_new_connection` | The MUST rules can all be met together |
| T6 | `T6_authentication`, `T6_binding`, `T6_peer_ik_consistent` | Inner Message (signature binding), Security Considerations (Authentication), Receiving (last paragraph) |
| T7 | `T7_forward_secrecy`, `T7_no_readd`, `T7_one_time_held_at_retrieval` | Prekeys, step 12, Security Considerations (Forward secrecy) |
| T8 | `T8_prekey_authenticity`, `T8_prekey_authenticity_unique`, `T8_bundle_answers_fetch`, `T8_bundle_replay_rejected`, `T8_bundle_after_timeout`, `T8_bundle_replay_rejected_after_timeouts`, `T8_bundle_lifetimes`, `T8_suite_bundle_once`, `T8_bundles_at_most_fetches`, `T8_retirement_ends_all_fetches`, `T8_relay_forward`, `T8_relay_one_time_once`, `T8_relay_one_time_once_from`, `T8_relay_no_expired` | Prekey Records, Processing a Bundle, Relay Behavior |
| T9 (node) | `T9_retired_sender_rejected`, `T9_accepted_sender_active`, `T9_status_monotone_step`, `T9_status_monotone`, `T9_retired_never_accepted`, `T9_once_retired`, `T9_retirement_authentic`, `T9_retirement_authentic_unique`, `T9_table_justified_step`, `T9_table_justified`, `T9_reject_unchanged`, `T9_notice_checked`, `T9_notice_rejected`, `T9_retirement_frame`, `T9_concerned_only`, `T9_concerned_only_trace`, `T9_bundle_not_retired`, `T9_no_bundle_once_retired`, `T9_no_send_to_retired`, `T9_rules_complete`, `T9_equivocation_check`, `T9_equivocation_revokes`, `T9_same_rotation_rejected`, `T9_revocation_revokes`, `T9_revoked_final`, `T9_conflicting_rotations_revoke`, `T9_revocation_complete`, `T9_rotation_complete`, `T9_second_rotation_complete`, `T9_own_revocation_complete`, `T9_notice_complete`, `T9_first_contact_notice`, `T9_first_contact_notice_accepted`, `T9_retired_sender_announces`, `T9_retired_sender_announces_effect`, `T9_retired_sender_announces_only`, `T9_owner_rotation_reaches_holder` | Retirement Status, Processing a Retirement Message, Receiving (steps 2, 10, 11, 12), Processing a Bundle, Revocation, Rotation |
| T9 (same messages, same status) | `T9_validity_same_for_all`, `T9_status_depends_on_set`, `T9_status_of_set`, `T9_node_status_is_join`, `T9_nodes_same_status`, `T9_every_change_is_a_join`, `T9_node_conflict_always_revokes`, `T9_node_revocation_always_revokes`, `T9_relay_status_is_join`, `T9_relays_same_status`, `T9_relay_node_same_status`, `T9_relay_conflict_always_revokes`, `T9_relay_revocation_always_revokes` | Rotation ("Every party that supports `suite` therefore reaches the same decision"), Retirement Status ("does not depend on the order … nor on the suites"), Security Considerations |
| T9 (successor, hash) | `T9_verified_successor_agreed`, `T9_verify_later_sound`, `T9_honest_successor_verified`, `T9_rotation_only_as_signed`, `T9_successor_collision_accepted`, `T9_agreeing_rotations_same_verification` | Rotation (`rotation_signed_data`, "the successor is verified"), Processing a Retirement Message |
| T9 (relay) | `T9_relay_status_step`, `T9_relay_status_monotone`, `T9_relay_no_bundle_for_retired`, `T9_relay_retire_deletes`, `T9_relay_answers_evidence`, `T9_relay_run_evidence`, `T9_relay_retirement_authentic`, `T9_relay_evidence_at_node`, `T9_relay_evidence_convinces_node`, `T9_relay_answer_at_node`, `T9_fetch_for_successor_learns`, `T9_relay_conflicting_rotations_revoke`, `T9_relay_revoked_final` | Relay Behavior, Retirement Messages at a Relay, Rotation |
| T10 | `T10_own_retirement_permanent`, `T10_retired_outputs`, `T10_rotation_allowed`, `T10_only_first_rotation`, `T10_one_successor`, `T10_no_rotation_once_revoked`, `T10_no_rotation_after_revocation`, `T10_accepted_revocation_noted`, `T10_no_rotation_after_accepted_revocation`, `T10_own_revocation_accepted`, `T10_first_rotation_resent`, `T10_exposed_owner_resends_own_rotation`, `T10_resent_rotation_revokes_holders`, `T10_resent_rotation_alone_gives_own_succession`, `T10_keyholder_revocation_sent`, `T10_retired_signs_no_succession`, `T10_presign_does_not_retire`, `T10_presigned_revocation_sent`, `T10_sending_retires`, `T10_no_key_no_signature`, `T10_key_deadline`, `T10_key_stays_deleted`, `T10_prekey_key_deadlines`, `T10_accepted_within_deadlines`, `T10_sends_only_to_unexpired`, `T10_held_bundles_not_retired`, `T10_no_send_to_retired`, `T10_never_sends_to_retired`, `T10_no_fetch_for_revoked`, `T10_no_outstanding_fetch_for_revoked`, `T10_own_messages_applied`, `T10_own_retirement_accepted`, `T10_own_copy_rejected`, `T10_conflicting_own_rotation`, `T10_sent_kept`, `T10_sequence_increasing`, `T10_prekey_ids_unique`, `T10_follow_bounded`, `T10_follow_only_verified`, `T10_prekey_generated_bounded`, `T10_prekey_lifetime_bounded`, `T10_suite_sends_only_to_unexpired`, `T10_own_rotation_signed` | Retiring One's Own Identity Key, Node State, Prekeys, Sending a Sealed Message, Sequence Numbers, Processing a Retirement Message, Security Considerations (Recovery from compromise) |
| T11 | `T11_no_answer_to_rejected`, `T11_no_answer_to_bundle_or_retirement`, `T11_no_answer_to_ack_or_notice`, `T11_request_answered`, `T11_data_answer`, `T11_answer_sound`, `T11_answer_wellformed`, `T11_suite_answer_by_accepting_key`, `T11_suite_retired_key_no_answer` | Message Exchanges, Inner Message (contents) |
| T12 | `T12_relay_forwards`, `T12_relay_forward_sound`, `T12_relay_no_forward_to_revoked`, `T12_relay_revoked_no_mail`, `T12_forget_frame`, `T12_forget_only_expired`, `T12_relay_forget_one_time`, `T12_relay_forget_one_time_from`, `T12_relay_forget_fresh` | Relay Behavior (storing, forgetting), Retirement Messages at a Relay (last paragraph) |
| T14 | `T14_relay_list_valid`, `T14_relay_list_not_from_retired`, `T14_relay_table_sources`, `T14_last_relay_list_highest`, `T14_sends_to_bundle_relay`, `T14_bundle_within_store_window`, `T14_no_mail_without_publish`, `T14_retrieve_authentic`, `T14_retrieve_by_key_holder`, `T14_challenge_single_use`, `T14_retrieve_not_reusable`, `T14_revoked_cannot_retrieve`, `T14_deleted_only_after_ack`, `T14_push_batch`, `T14_ack_after_processing`, `T14_removed_relay_retrieved`, `T13_unverified_retrieval_rejected`, `T14_relay_table_no_regress`, `T14_stale_relay_list_ignored`, `T14_successor_fetchable`, `T14_one_relay_in_order`, `T14_push_in_order`, `T14_rate_limited_accepted_later`, `T14_removed_relay_retrieved_once_after`, `T14_removed_relay_released`, `T14_unknown_ack_ignored`, `T14_withheld_batch_kept`, `T14_successor_fetchable_later`, `T14_no_batch_while_waiting`, `T14_closed_inert`, `T14_earlier_before_later` | Inner Message (Relay List), Relay Addresses and Contacts, Retrieval Messages, Node State (relay table, relay list), Receiving (steps 7, 10, 12), Relays of a Node, Relay Behavior, Retrieving Stored Messages, Transport, Security Considerations |
| Defects (round thirteen) | none | see "Defects of the present text" |
| T13 | `T13_frame_split`, `T13_frame_sound`, `T13_stream_roundtrip`, `T13_stream_sound`, `T13_stream_injective`, `T13_message_frames`, `T13_datagram_exact`, `T13_datagram_one_message`, `T13_large_message_stream`, `T13_fetch_size`, `T13_bundle_size`, `T13_sealed_size`, `T13_retirement_message_size`, `T13_valid_retirement_size`, `T13_retirement_answer_size`, `T13_retirement_numbers`, `T13_retirement_within_accepted_size`, `T13_verified_rotation_size`, `T13_unverified_fetch_rejected`, `T13_other_messages_any_transport`, `T13_only_fetch_answered`, `T13_run_unverified_fetches_ignored`, `T13_run_only_fetch_answered` | Transport, IANA Considerations (`Nik + Nsig`) |
| Limits | `Limit_notice_has_suite_of_sealed_message`, `Limit_cross_suite_successor_cannot_notify`, `Limit_retired_cannot_acknowledge`, `Limit_reordered_message_rejected`, `Limit_fetch_for_rotated_ends_by_timeout`, `Limit_exposed_prekey_served_until_expiry`, `Limit_exposed_owner_without_means`, `Limit_exposed_owner_without_means_reachable`, `Limit_successor_not_dealt_with`, `Limit_peer_sequence_out_of_reach`, `Limit_sequence_exhausted_no_notice`, `Toy.Limit_relays_reorder_loss`, `Limit_retired_one_time_lost` | see "Documented limitations" below |
| T10 (Node State, own record) | `T10_own_record`, `T10_resend_decided_by_node_state`, `T10_resend_after_conflict_or_revocation`, `T10_no_rotation_signed_when_exposed`, `T10_exposed_node_sends_only_its_copy` | Node State, Retiring One's Own Identity Key, Processing a Retirement Message, Security Considerations ("does not sign a Rotation") |
| T9/T10 (Node State per suite, any number of keys) | `T9_suite_status_is_join`, `T9_suite_retired_sender`, `T9_suite_no_bundle_for_retired`, `T10_suite_no_send_to_retired`, `T9_suite_once_retired`, `T10_suite_own_messages_applied`, `T10_own_message_never_news`, `T10_own_retirement_noted_in_other_key`, `T10_foreign_rotation_exposes_only_retired_key`, `T10_foreign_rotation_after_forget` | Node State, Retirement Status, Processing a Retirement Message, Processing a Bundle, Sending a Sealed Message |
| T9/T10 (supported suite without identity key; delivery) | `T9_keyless_suite_learns`, `T9_suite_fetch_outstanding`, `T9_supported_suite_learns`, `T9_unsupported_suite_rejected`, `T9_keyless_no_sealed`, `T10_keyless_sends_nothing`, `T9_peer_gets_retirement_directly`, `T9_retired_sender_only_revokes` | Node State, Processing a Retirement Message, Retiring One's Own Identity Key, Security Considerations (Retirement) |

## Hypotheses

* `Crypto.validPublicKey` is an abstract predicate for "valid public key for
  the KEM": `Npk` bytes and the FIPS 203 §7.2 check of the ML-KEM encapsulation
  key; the X25519 component can be any 32 bytes.
* `Crypto.Correct C` (correctness only): hash output is 32 bytes; keys,
  signatures and `enc` have the sizes in the size table; `Seal` adds `Nt` bytes;
  `Verify(pk, m, Sign(sk, m)) = true` for generated key pairs;
  `OpenBase(enc, sk, info, aad, ctx.Seal(aad, pt)) = some pt` where
  `(enc, ctx) = SetupBaseS(pk, info)`; generated public keys satisfy `validPublicKey`.
  **Used by T4, T5, the completeness theorems of T9 (`T9_revocation_complete`,
  `T9_rotation_complete`, `T9_second_rotation_complete`,
  `T9_own_revocation_complete`, `T9_notice_complete`, `T9_first_contact_notice`,
  `T9_first_contact_notice_accepted`, `T9_honest_successor_verified`) and
  `T11_answer_wellformed` (size of SHA-256 only).**
* `Unforgeable C signedBy`: a signature that verifies under `pk` was made on data
  in `signedBy s pk`, the data the holder of `pk` signed. This is a symbolic
  model of existential unforgeability (EUF-CMA), which the CryptoVerif
  model in `cryptoverif/` derives from the signature assumptions. **Used by `T6_authentication`, `T6_binding`,
  `T8_prekey_authenticity*`, `T8_bundle_answers_fetch`, `T9_retirement_authentic*`,
  `T9_table_justified*`, `T9_relay_retirement_authentic`,
  `T9_verified_successor_agreed`, `T9_verify_later_sound` and
  `T9_rotation_only_as_signed`.**
* `NodeIdInjective C`: `nodeId s ik = nodeId s ik' → ik = ik'`. This stands in
  for SHA-256 collision resistance. **Used by `T6_authentication`, `T6_binding`,
  `T6_peer_ik_consistent`, `T8_prekey_authenticity_unique` and
  `T9_retirement_authentic_unique`.**
* `SuccessorHashInjective C`: `sha256 a = sha256 b → a = b`. This stands in for
  SHA-256 collision resistance on the `successor` field. **Used only by the
  last part of `T9_rotation_only_as_signed` (the accepted `successor` is, byte
  for byte, the one that the key signed) and by
  `T9_agreeing_rotations_same_verification`.** It is needed there:
  `T9_successor_collision_accepted` shows that a second `successor` with the
  same hash gives a valid Rotation that agrees with the first, with the same
  signature. Nothing else uses it: validity, the status, "same messages, same
  status" and the `new_suite` and `new_node_id` parts of
  `T9_rotation_only_as_signed` hold without it.
* Every other theorem uses no cryptographic hypothesis: T1, T2, T3, T7, the rest
  of T8 and T9 (including the other relay theorems), T10, the rest of T11, T12,
  T13 and all `Limit_*` theorems.
* "Same messages, same status" has no hypothesis on the suites that a party
  supports other than that of `N`. The hypotheses that remain are these.
  A node must be concerned by `N` (rule 2) when it processes the messages:
  `concernedBy C s none N = true` at the start, which a recorded status then
  keeps true. `T9_node_status_is_join`, `T9_nodes_same_status` and
  `T9_relay_node_same_status` are about valid Retirement messages received as
  messages of type 0x05 or 0x06 (`runTrace`); a message carried in a
  Retirement Notice is processed only if the Sealed Message passes steps 1 to
  10 and the rate limit, and each such step is covered by
  `T9_every_change_is_a_join`. Two parties must start from the same status of
  `N` (for example none). `T9_relay_evidence_convinces_node` needs the node
  not to be ahead of the relay (`StatusLe (s.retired N) (some st)`); without
  it the node ends at the relay's status or revoked
  (`T9_relay_evidence_at_node`, `T9_relay_answer_at_node`).
* `T10_resent_rotation_revokes_holders` and
  `T10_resent_rotation_alone_gives_own_succession` need the node's own
  Rotation `R1` to be a valid Rotation of its key. For a Rotation that the
  node built this follows from `Crypto.Correct` (`parse_buildRotation`).
* `T12_relay_forget_one_time` needs event times that never decrease and an
  empty relay at the start (`_from`: the invariant `OtpInv`).
* `T9_concerned_only` needs: no peer record (in the table of any key of the
  suite), no status, no outstanding Fetch and no held Bundle for `N`, and `N`
  is not one of the node's own Node Identifiers.
  `T10_suite_own_messages_applied`, `T10_own_message_never_news` and
  `T10_own_retirement_noted_in_other_key` need `SuiteApplied` at the start
  (for example: no Retirement message sent); `T3_suite_one_time_once` needs
  operation times that never decrease; `T10_prekey_lifetime_bounded` a start
  without prekeys.
  `T10_held_bundles_not_retired`, `T10_no_outstanding_fetch_for_revoked` and
  `T10_own_messages_applied` need their invariant to hold at the start (for
  example: no Bundle held, no Fetch outstanding, no Retirement message sent).
  `T3_node_one_time_once` needs operation times that never decrease.
* T5 builds a toy `Crypto` instance that is correct but insecure (`Toy.crypto`)
  and proves `Toy.crypto_correct`. So the assumptions of T4 and of the T9
  completeness theorems can all hold at once.

## Modelling choices (documented, not silent)

* Node State (`SuiteNode.lean`). A `SuiteNode` is the state of one suite:
  its identity keys (`keys`, each a `KeyState`; a key whose state was deleted
  stays as `KeyState.remnant`, so the list is also "its own Node
  Identifiers"), one retirement table, outstanding Fetches, held Bundles and
  the one-time prekeys used. A `State` (the object of `Node.lean` and
  `Owner.lean`) is the view of one key together with its suite
  (`SuiteNode.view`): the rules are written once, for that view. Two fields
  of `State` carry what the view needs from the other keys: `peersElsewhere`
  (rule 2, first case: "a peer record for `N` in the peer table of one of its
  identity keys of that suite") and `ownIds` ("one of its own Node
  Identifiers", in step 8, rule 2 and the rule on exposure). For a node with
  one key both add nothing, and every earlier theorem is about that case.
  `SuiteNode.recv` processes a Sealed Message with the key named by
  `receiver` (none: rejected, as step 4) and any other message with the
  suite (the view of the first key; Bundles and Retirement messages change
  only shared fields). After an accepted Retirement message for one of its
  own Node Identifiers, the key of that identifier is marked exposed and
  keeps the message (`noteAccepted`), whichever key's view processed it. A
  `PNode` maps each supported suite to its state and an unsupported one to
  `none`; a message of an unsupported suite is rejected. A supported suite in
  which the node has no identity key is a `SuiteNode` with `keys = []`: it
  processes Bundles and Retirement messages with `suiteView` (the suite's
  fields, no key; the field `State.keyless` makes the empty `ikPk` not count
  as an own Node Identifier, so its own Node Identifiers are none), sends
  Fetches (`SuiteOp.fetch`, which any suite state can do: a Fetch carries no
  signature) and has nothing that could send a Sealed Message. `SuiteOp.forgetKey` is the MAY "delete the state of that identity
  key, except the Retirement messages", allowed when the key is retired, has
  no prekey and its identity private key is deleted. A Retirement Notice
  that one key sends for another own key needs that key's permission
  (`othersAllow`). The other suites the node supports are the set
  `otherSuites`; it is used only in the successor check, never in validity or
  in the status.
* Step 10 (`noticeForSender`): a Sealed Message from a retired sender passes
  only if it is a Retirement Notice whose content decodes as a Revocation or
  Rotation of the receiver's suite for the sender itself
  (`retirementSubject`, decoding only; rules 1–3 then decide in step 11).
* Rotation: the decoder does not depend on the supported suites. It reads
  `ik`, `new_suite` (any byte), `new_node_id`, `signature`, and takes the rest
  of the body as `successor`. Validity (`validRotation C X`) is conditions 1
  to 3 and has no argument for the supported suites. A status "rotated" holds
  `new_suite` as a byte, `new_node_id` and `SHA256(successor)`; a claim
  (`RetClaim`) is what a valid message says: revoke, or rotate with these
  three values. Two Rotations agree exactly when their claims are equal.
* "The successor is verified" is `successorVerified C sup X b` (the receiver
  supports `new_suite`, `successor` is a Successor structure of that suite,
  `new_node_id` is the Node Identifier of `new_ik`, the signature of the
  successor verifies). It is not part of the state: the status does not
  record it, and "informs the application … whether the successor is
  verified" is the function `successorVerifiedIn C s M` of the accepted
  message. "MAY verify the successor later, from any copy of a Rotation that
  agrees with the recorded status" is `verifyLater C s M`, which returns no
  state. The application's rule "MUST NOT treat `new_node_id` as the successor
  of `N` unless the successor is verified" is the argument `ver` of
  `followSuccessors`, which stops at a successor that is not verified.
* Step 2: a Bundle (type 0x04) goes to `processBundle`, a Revocation or Rotation
  (0x05, 0x06) to `processRetirement`; any other type except 0x01 is rejected.
  A Bundle carries no Node Identifier, so `processBundle` matches it to the
  outstanding Fetch for `N = SHA256(… || ik)`. Only an accepted message changes
  state. The local timeout (a SHOULD) is the explicit operation `dropFetch`.
* Retirement: `nextStatus` is the status table; `checkRetirement` is rules 1–3,
  with the three cases of rule 2 in `concernedBy` (the third one, "the content
  of a Retirement Notice whose `sender` is `N`", through the argument `via`);
  `applyRetirement` records the status, removes every outstanding Fetch for `N`
  and discards the held Bundles of `N`. A Retirement Notice is checked in step
  11 in the state before step 12 and applied in step 12.
* Own retirement: the model adds `State.own` (claim of the Rotation sent,
  Revocation sent, key treated as exposed, time of first sending or
  accepting, key deleted), `State.presigned`, `State.sent` (the copies of the
  Retirement messages that the node has sent, each with its claim) and
  `State.accepted` (the Retirement messages for its own Node Identifier that
  the node accepted, received directly or in a Retirement Notice), the two
  lists that "Node State" now names. `State.acceptedRevocation` is derived
  from `accepted`; it is not a field.
  * "Before a node sends a Retirement message for its own identity key to any
    party, it applies the message to its own state … for each Retirement
    message that it sends, and keeps a copy of each" is `recordOwn`, applied
    by `revoke`, `rotate` and `resend`, and the append to `sent`.
  * Every accepted Retirement message for the own Node Identifier sets
    `exposed` (`ownExposed`). The rules of "Retiring One's Own Identity Key"
    apply from the first sending or accepting, and the 30-day deadlines count
    from that moment. `exposed` changes no rule: a node that treats its key
    as exposed is under the same rules as one that sent a Retirement message.
* The rules on Rotations.
  * `mayRotate`: a node signs and sends a Rotation only if it has sent no
    Retirement message, has accepted none for its own Node Identifier and
    does not believe the key exposed ("MUST NOT sign a Rotation for an
    identity key when it has reason to believe that the private key has been
    exposed"; "MUST NOT sign with that key … any Rotation"). A node signs and
    sends a Rotation in one step: Rotations signed in advance and not sent
    are not modelled. So the only Rotation that a node ever signs is "the
    first Rotation that it sent".
  * `resend` sends a kept copy again; for a Rotation, `mayResendRotation`
    requires that the copy is the first Rotation that the node sent, that it
    has sent no Revocation and that it has accepted none ("MUST NOT send a
    Rotation for that key other than the first Rotation that it sent for it,
    and MUST NOT send that one after it has sent or accepted a Revocation for
    the key"). Whether the node treats its key as exposed, and whether it
    still holds it, make no difference: this is the "SHOULD send the copy
    that it kept again" of "Processing a Retirement Message".
  * A node never sends a Rotation for its own key that it accepted ("The node
    does not send the Rotation that it accepted"): no operation does it, and
    a Retirement Notice cannot carry it (next point).
  * A Retirement Notice that carries a Retirement message for the node's own
    key is subject to the same rules (`mayInner`, `mayCopy`): it carries only
    a copy of a message that the node has already sent with `revoke`,
    `rotate` or `resend`, and a Rotation only when it may be sent. The
    theorems on what a node sends use `NodeOut.ownClaim`, which covers both
    the message itself and the notice.
  * The model also refuses a Rotation that names the retired identity itself
    (condition 1). `NodeOp.signSuccessor` is the signature of this identity
    as the successor of another one; it is refused once the key is retired.
* Deletions (`housekeep`) are done at the start of every operation, at the last
  moment that the spec allows: a one-time prekey two days after its
  `not_after` (round twelve; before, at `not_after`); a signed prekey 30
  days after it was replaced or 30 days after its `not_after`, whichever comes
  first; every prekey private key and the identity private key 30 days after
  the first Retirement message; expired held Bundles. Key deletion of the
  identity key is a flag (`keyDeleted`); every signing operation is refused
  when it is set.
* A Fetch for a revoked Node Identifier is refused (`nodeOp`, MUST NOT); one
  for a rotated Node Identifier is sent.
* Step 11 rate limit: the node's limit on creating new peer records is an
  abstract oracle `rl : RateLimit` (`State → Nat → Bool`, true = exceeded).
  T4 assumes the sender is already known or `rl rcv now = false`.
* Sender: `sendRun` is the sender model over explicit Bundles
  (`T3_sender_one_time_once`); `nodeRun` sends from the Bundles the node holds,
  and `T3_node_one_time_once` is the same statement for it.
* Prekey Record validity includes `not_after ≤ now + 2592000` (30 days) for
  both kinds. The owner gives both kinds a `not_after` at most 29 days after
  generation (`genSigned`, `genOneTime`).
* The Publish kind constraints are enforced by the decoder.
* Relay:
  * It stores `ik`, the signed prekey (replaced only by one with a later
    `not_after`), and the one-time prekeys in order, each id once.
  * It remembers each one-time `prekey_id` with the `not_after` it was stored
    with; `relayForget` (MAY) drops remembered ids whose `not_after` is before
    now. `relayRun` is a relay that never forgets; `relayRunE` allows it.
  * At Fetch time it deletes expired records (SHOULD) and never puts an expired
    record in a Bundle (MUST).
  * It rejects a Publish for a retired Node Identifier, answers a Fetch for one
    with the stored Retirement messages, and never deletes a status. It makes
    no successor check. On a Revocation it keeps only the Revocation (the MAY
    "delete the Rotations"), so that what it stores is its answer: "the
    Revocation, if it stores one for it, and otherwise the Rotation or the two
    Rotations". A relay that keeps the Rotations gives the same answer.
  * The SHOULDs are modelled as the behaviour of a conforming relay: it
    neither stores nor hands out a Sealed Message for a revoked Node
    Identifier and deletes those it stores. It stores a Sealed Message only
    for a receiver for which it accepted a Publish with a valid signed
    prekey in the last 30 days (`RelayEntry.lastPublish`, the latest such
    time; a Publish is accepted when it is not rejected, that is when the
    Node Identifier is not retired, and only one whose signed prekey is
    valid sets the time). The output `.forward M` of `relaySealed` now only records that
    the relay holds `M`: it reaches the node through retrieval, and a relay
    does not forward to other relays.
  * Retrieval (`Retrieval.lean`) is a state machine per stream connection
    (`Conn`): the last unused Challenge (suite, Node Identifier of the
    Retrieve Request, challenge, time; a new Retrieve Request replaces it —
    "follows a Challenge" is read as "the last one"), the authenticated
    Node Identifier, the batches sent and not yet acknowledged with their
    numbers, the messages sent on the connection and the next batch number.
    A Retrieve is checked as in step 4 (window `now < t + 60`); the
    challenge is then used, and a rejected Retrieve closes the connection.
    An accepted Retrieve gives batch 0, every stored message. A connection
    is used for one retrieval: after an accepted Retrieve, a Retrieve
    Request on it is ignored, so a further Retrieve finds no unused
    Challenge and is rejected by step 4 (closing the connection). A
    Retrieval Ack deletes the messages of the waiting batch with its number
    (by content); one naming no waiting batch is ignored. `connPush` is the
    MAY "send Sealed Messages that arrive later, as further batches,
    numbered 1, 2 and so on", with the stored messages not yet sent on the
    connection, and only when no batch waits for its Ack. `connClose` is the
    node closing the connection after withholding an Ack. `ConnEv`/`connRun`
    interleave messages on one connection, pushes, closing and messages that
    the relay receives from elsewhere. The relay's own addresses `own` and the 32 random bytes of each
    Challenge are inputs. The node side signs `retrieve_signed_data` with its
    identity key and acknowledges a batch after processing every message of
    it (`nodeBatch`), unless it rejected one of them only because of its
    rate limit (`RNode.rateOnly`: rejected with the limit, accepted
    without; the limit acts only in step 11). It keeps the connection open
    then; nothing in the text tells it to close it.
  * The relay table and the sending rule are a layer (`RNode`) over the
    state of a suite: the table is set by a Contact of the suite (which keeps
    the recorded `sequence`), by a Relay List content that the suite accepts
    (step 12) when it is newer than the recorded one, and by an accepted
    Rotation of `N` whose successor is verified, for the successor, when it
    has no entry (`RelayTable.onEvent`); it is not a field of `State`. The
    table is kept per suite, so the successor's entry is recorded only for
    a successor of the same suite. A Bundle is identified by its content (`sameBundle`: identity
    key, signed prekey, and the one-time prekey if one is used): a Sealed
    Message goes to a relay that answered with a Bundle for `N` that agrees
    with the one used.
  * Step 7 for a Relay List: `contentLengthOk 5` asks for the size of the
    smallest RelayList (6 bytes); `relayListContentOk` asks that the content
    decodes as a valid RelayList.
  * `relayRecv` takes the transport; a Fetch over a datagram transport that
    does not verify source addresses is rejected.
* Message Exchanges: `respond` gives the answer to a received byte string; the
  SHOULD (answer a Data Request) is always followed, the MAY (acknowledge Data)
  is the application's choice `App.ack`. Answers are sent with `NodeOp.send`,
  so a retired identity sends none (`Limit_retired_cannot_acknowledge`).

## What the spec changes of the last rounds give

Each defect of the previous rounds has no witness any more; the theorem that
now holds is named.

Round thirteen (the round-twelve findings E1, C8 and C9, as now in the
text):

* **E1, one batch at a time; close after a withheld Ack.** `connPush`
  sends a batch only when no batch waits (`T14_no_batch_while_waiting`;
  `ConnInv` now also says that at most one batch waits); a closed
  connection does nothing (`T14_closed_inert`). A message stored at the
  relay stays stored before every message that the relay accepts later for
  the same recipient, whatever the relay receives, unless the recipient is
  revoked (`T14_earlier_before_later`); batch 0 of the next retrieval is
  every stored message in that order (`T14_retrieve_authentic`), and the
  node processes a batch in order. So withholding an Ack never makes a
  later message of a sender be processed before an earlier stored one, and
  no message is lost to step 10 because of retrieval at one relay (two
  relays: `Toy.Limit_relays_reorder_loss`, stated by the text). The
  round-twelve scenario: no push while batch 0 waits, none after closing,
  batch 0 of the new connection is `[m1, m2]`, both accepted and
  acknowledged, both deleted (`Toy.T5_withheld_then_new_connection`). The
  D1 scenario is restated for one waiting batch
  (`Toy.T5_withheld_ack_keeps_batch`: no push, an Ack for batch 1 ignored,
  `[m1, m3]` accepted on a new connection). `T14_withheld_batch_kept` also
  covers closing.
* **C8, one retrieval per connection.** The model already ignored a
  Retrieve Request after an accepted Retrieve. It ignored a Retrieve too;
  it now sends it to step 4, as the text does: the Challenge was used, so
  it is rejected and the connection closed (`ConnInv`: no Challenge waits
  after an accepted Retrieve; `Toy.T5_retrieval_nonvacuous`). With that,
  `T4_delivery_through_relay` no longer needs `c.session = none`: it is
  stated again for any open connection with a fresh Challenge, as in round
  eleven (its conclusion names batch 0).
* **C9.** Text only; `T7_one_time_held_at_retrieval` already has the
  hypothesis that the key's retirement deletion is not due, and
  `Limit_retired_one_time_lost` is the case the text now excludes.

Round twelve (the round-eleven findings D1, D2, C6 and C7, as now in the
text):

* **D1 + C6, numbered batches.** Retrieval End is `batch, count` (body
  length 8), Retrieval Ack is `batch` (4) (`T1_retrieval_messages`,
  `T1_retrieval_body_lengths`). A message leaves the relay only on a
  Retrieval Ack naming a waiting batch that contained it
  (`T14_deleted_only_after_ack`); an Ack naming no waiting batch changes
  nothing (`T14_unknown_ack_ignored`). The waiting batches of a connection
  have distinct numbers and no message in common (`ConnInv`, kept by every
  step and push), so a batch whose Ack is withheld stays waiting and its
  messages stay stored whatever else happens on the connection and at the
  relay — Acks of other batches, pushes, new messages, Publishes,
  Retirement messages — unless the Node Identifier becomes revoked
  (`T14_withheld_batch_kept`). The round-eleven scenario now keeps `m1`, a
  repeated Ack changes nothing, and `m1` is accepted at the next retrieval
  on a new connection (`Toy.T5_withheld_ack_keeps_batch`). But see (a) E1.
* **D2, two days of grace.** `housekeep` keeps a one-time prekey's private
  key until two days after its `not_after`. `T10_prekey_key_deadlines` and
  `T10_accepted_within_deadlines` state the new deadline,
  `T10_prekey_lifetime_bounded` gives "at most 31 days after it was
  generated" (29 days of validity plus 2). `T7_one_time_held_at_retrieval`:
  with the sender's step 2 (`te < not_after`, sender's clock), arrival at
  the relay at most `d ≤ 1 day` later on the node's clock (clock difference
  plus transit), and a retrieval within a day of arrival, the node still
  holds the private key when it processes the message — unless the key was
  retired and its 30-day deletion is due (`Limit_retired_one_time_lost`;
  see (c) C9). The round-eleven scenario: accepted at `T` and at
  `T + 2 days − 1`, rejected from `T + 2 days` (`Toy.T5_one_time_grace`).
  No loss remains under these hypotheses for a key that is not retired, so
  the old witness is not kept as a limit.
* **C7, verify later.** `ROp.verifyLater` changes only the relay table: if
  the successor `S` of the recorded Rotation of `N` is verified and has no
  entry, it gets the list of `N` without a sequence, and a Fetch for `S`
  goes to its relays (`T14_successor_fetchable_later`);
  `T14_relay_table_sources` has the fifth case.

Round eleven (the round-ten findings A1, B1, B2, B3 and C1–C5, as now in
the text):

* **A1, the relay table across keys.** The table records, per `N`, the
  relay list and the `sequence` of the Relay List it came from. In any run
  of a suite with all its keys, once any key accepted a Relay List from `N`
  with sequence `q`, the recorded sequence of `N` stays at least `q`
  (`T14_relay_table_no_regress`); an older Relay List, accepted by another
  key, changes nothing (`T14_stale_relay_list_ignored`); a Contact keeps
  the sequence (`T14_relay_table_sources`). The round-ten scenario now ends
  with `[a2]`, sequence 2 (`Toy.T5_relay_table_keeps_newest`).
* **B1, one relay.** A relay stores the messages of one recipient as a
  sublist, in order, of what it accepted for it (`T14_one_relay_in_order`),
  hands them out in that order (`connStep`) and pushes them in that order
  (`T14_push_in_order`): through one relay, messages are retrieved in the
  order stored, and the two messages of the round-ten scenario, through one
  relay, are both accepted. Through two relays the loss remains; it is now
  a limit the text states (`Toy.Limit_relays_reorder_loss`).
* **B2, rate-limited message.** The node sends no Retrieval Ack for a
  batch with a message rejected only because of the rate limit
  (`T14_ack_after_processing`, last conjunct). When the limit allows,
  receiving has exactly the outcome without a limit
  (`T14_rate_limited_accepted_later`); a message accepted earlier is
  rejected and the state of the key is unchanged
  (`T3_resent_rejected_unchanged`); a rejection leaves the relay table and
  the Bundle sources unchanged (`RNode.step_recv_reject`). Scenario: no Ack
  at time 2, accepted and acknowledged at time 3, rejected as a replay and
  acknowledged at time 4 (`Toy.T5_rate_limited_retrieved_again`). But on a
  connection where the relay pushes further batches, see finding (a) D1.
* **B3, successor.** After accepting a Rotation of `N` (directly or in a
  Retirement Notice) whose successor `S` is verified, with no entry for
  `S`, the table holds the relay list of `N` for `S` without a sequence,
  and a Fetch for `S` goes to any relay of it
  (`T14_successor_fetchable`, `Toy.T5_successor_fetchable`).
* **C1–C5.** C1: `relayListValid` already required `host_length ≥ 1`.
  C2, C3: `connStep` already kept the last Challenge with the Retrieve
  Request it answered, and matched Retrieval Acks to batches in order,
  deleting the messages of the batch. C4: `KeyRelays` records the time of
  the last retrieval at each relay; a removed relay stays to be retrieved
  until a retrieval at or after `t + 30 days`
  (`T14_removed_relay_retrieved_once_after`) and is released after one
  (`T14_removed_relay_released`). C5: `relayPublish` sets the storage time
  only for a Publish with a valid signed prekey; `T14_no_mail_without_publish`
  now names such a Publish, valid at the time it was received.
* The new SHOULD (retrieve from each relay at least once a day) does not
  prevent the loss that it names: finding (a) D2.

Round ten (where a node receives, how senders reach it, how it retrieves):

* Format. Message types 0x07–0x0B and their bodies are constructors of
  `MsgType`/`Body`, so `T1_message_*` cover them; `T1_relay_address`,
  `T1_relay_list`, `T1_contact`, `T1_retrieval_messages`,
  `T1_retrieval_body_lengths` (`body_length` 32, 32, `Nik + 4 + host_length
  + Nsig`, 4, 4), `retrieveSignedData_inj` (the signed data fix the
  challenge and the address).
* Relay List content: step 7 accepts only a valid RelayList
  (`T14_relay_list_valid`), step 10 never accepts one from a retired sender
  (`T14_relay_list_not_from_retired`). The relay table entry of `N` changes
  only through a Contact for `N` of the suite or a Relay List accepted from
  `N` while `N` is not retired (`T14_relay_table_sources`). For one
  identity key, the last Relay List accepted from `N` is the one with the
  highest sequence (`T14_last_relay_list_highest`); for a table shared by
  two keys of a suite it was not (round-ten finding A1, fixed in round
  eleven).
* Sending rule: every Fetch goes to a relay of the relay list held for `N`,
  every Sealed Message to a relay from which the node earlier accepted a
  Bundle for `N` that agrees with the one used (`T14_sends_to_bundle_relay`).
* Storage rule: a relay stores a Sealed Message only after a Publish for its
  receiver, accepted less than 30 days before (`T14_no_mail_without_publish`);
  for every Bundle that a relay gave, it keeps storing for that receiver
  until the signed prekey of the Bundle expires (`T14_bundle_within_store_window`,
  from the 30-day bound on `not_after` that `validRecord` checks).
* Retrieval: under `Unforgeable`, a batch is handed out only on a Retrieve
  signed by the key of `N` over this connection's last challenge (less than
  60 seconds old) and one of the relay's own addresses, for a Node
  Identifier not revoked (`T14_retrieve_authentic`, with `NodeIdInjective`
  `T14_retrieve_by_key_holder`); a used or expired challenge gives nothing
  (`T14_challenge_single_use`); a Retrieve that the node signed for another
  relay or another challenge is accepted nowhere else
  (`T14_retrieve_not_reusable`); a revoked Node Identifier retrieves nothing
  (`T14_revoked_cannot_retrieve`); a stored message is deleted only by a
  Retrieval Ack for a batch that contained it (`T14_deleted_only_after_ack`,
  `T14_push_batch`); the node acknowledges only after processing
  (`T14_ack_after_processing`); a batch sent again is harmless, each Inner
  Message being accepted at most once (`T3_batch_resend_harmless`).
* Delivery: an honest message sent to a relay where the recipient published
  in the last 30 days is stored, handed out to the recipient's Retrieve and
  accepted (`T4_delivery_through_relay`, `Crypto.Correct` only).
* A removed relay is retrieved from while a sender may hold a Bundle from it
  (`T14_removed_relay_retrieved`).
* Transport: a Retrieve Request or Retrieve over an unverified datagram
  transport gets no answer (`T13_unverified_retrieval_rejected`).
* Non-vacuity: `Toy.T5_relay_list_nonvacuous`, `Toy.T5_retrieval_nonvacuous`.

Round nine (three (b) cases and ten wording points of an independent
review; every one is in the text now):

* **B1, several Fetches for `N`** ("Processing a Bundle"). The model's
  `processBundle` removes one occurrence of `N` from `pendingFetches`
  (`List.erase`), `applyRetirement` removes all (`filter`): that is the
  text's reading. With `k` Fetches for `N` outstanding, a sequence of
  received byte strings has at most `k` accepted Bundles for `N`, and the
  accepted Bundles plus the Fetches still outstanding are at most `k`
  (`T8_bundles_at_most_fetches`, over `bundleRun`, which counts them). An
  accepted Retirement message for `N`, direct or in a notice, leaves no Fetch
  for `N` (`T8_retirement_ends_all_fetches`).
* **B2, "Sending a Sealed Message" steps 1–2.** The model already did this:
  `sendFromBundle` takes a held Bundle (`housekeep` drops those whose signed
  prekey has expired) and `selectPrekey` takes the one-time prekey only if it
  has not expired and is not in `usedOneTime`. Whichever key of a suite
  sends, the prekey has not expired (`T10_suite_sends_only_to_unexpired`;
  per state `T10_sends_only_to_unexpired`). In any run with non-decreasing
  times, which may include `forgetUsed` (forget entries after their
  `not_after`), no two Sealed Messages are encrypted to the same one-time
  prekey (same suite, recipient, `prekey_id`, `not_after`), per state
  (`T3_node_one_time_never_twice`) and across all keys of a suite
  (`T3_suite_one_time_never_twice`).
* **B3/C2, own Rotations.** `nodeOp_rot_origin`: a Rotation in `sent` after
  an operation was there before or is the one signed by that `rotate`, and a
  Rotation sent as type 0x06 is a kept one or comes from `rotate`.
  `SuiteNode.signedRot` collects the Rotations signed by `rotate` operations
  of a run. `T10_own_rotation_signed`: in every run of the state of a suite,
  with any number of keys, every Rotation sent as type 0x06 is one signed in
  the run (or kept at the start), and every Retirement Notice whose content
  is a Rotation for one of the node's own Node Identifiers carries one, both
  when it is signed with the rotated key and when it is signed with another
  key `y` of the suite (through `othersAllow`, `mayCopy` of the rotated
  key, which allows only `sent`). A Rotation that the node accepted and did
  not sign is never sent; a Revocation may be (`mayCopy` allows `accepted`).
* **C4.** After a Revocation the identity private key is held until
  `deleteKey`/`wipe` or the 30-day deadline (`housekeep`,
  `T10_key_deadline`): "MAY keep … until it has sent its Retirement Notices"
  is one of the allowed runs, "SHOULD delete at once" another. No change.
* **C5.** `housekeep` keeps a one-time prekey's private key only while
  `now < not_after` and `receiveDetailed` deletes it on acceptance; that is
  the MUST (`T10_prekey_key_deadlines`, third conjunct; `T7_forward_secrecy`).
  No change.
* **C8, the accepting key answers.** `SuiteNode.answerOp` is the answer
  operation of a suite: `respond`, sent with the key that `stateFor`
  selects. `T11_suite_answer_by_accepting_key`: the answer to a Sealed
  Message accepted by a suite is an operation of the key that accepted it
  (its Node Identifier is the `receiver`), to the `sender`, and never an
  operation of a key with another Node Identifier (the successor of a
  rotated key in particular). A retired key's answer is refused
  (`T11_suite_retired_key_no_answer`).
* **C1, replay per key.** `T3_replay_rejected` is per state, that is per
  identity key; unchanged. Cross-key: a Sealed Message accepted by the state
  of key `x` is rejected by the state of every key of the same suite with
  another Node Identifier (`T3_accepted_by_one_key`; no cryptographic
  hypothesis: step 4 compares `receiver`).
* **C3, C6, C7, C9, C10, IANA**: wording; no model change.

Round eight (a supported suite without identity key; the four wording
points):

* **Former (a) finding.** A node that supports a suite without an identity
  key of it has a state for it. It sends a Fetch for a successor of that
  suite (`T9_suite_fetch_outstanding`) and then accepts the successor's
  Retirement message, recorded in that suite's table, with still no key
  (`T9_keyless_suite_learns`; for the whole node `T9_supported_suite_learns`);
  only messages of unsupported suites are rejected
  (`T9_unsupported_suite_rejected`). Such a state accepts no Sealed Message
  (`T9_keyless_no_sealed`) and sends nothing but Fetches
  (`T10_keyless_sends_nothing`). Closed toy theorem:
  `Toy.T5_keyless_successor_nonvacuous` (a node with a key of 0x01 only that
  supports 0x02 accepts the 0x02 successor's Revocation; the same node not
  supporting 0x02 rejects it).
* **(c2)** "can only make it revoked": `T9_retired_sender_only_revokes`.
* **(c3)** "as long as … the peer accepts its `sequence`": a peer whose
  `last_sequence` for `N` is 2^64 - 1 accepts no Sealed Message from `N`
  (`Limit_peer_sequence_out_of_reach`), and a key at 2^64 - 1 sends none
  (`Limit_sequence_exhausted_no_notice`); the peer still accepts the
  Retirement message itself, as a relay hands it out
  (`T9_peer_gets_retirement_directly`: a peer record makes it concerned,
  whatever its `last_sequence`).
* **(c1), (c4)**: the model already had one table per suite and kept the Node
  Identifier of a deleted key (`KeyState.remnant`).
* The `#eval` checks of round seven are now closed theorems
  (`Toy.T5_two_keys_nonvacuous`, `Toy.T5_own_ids_nonvacuous`,
  `Toy.T5_a2_nonvacuous`).

Round seven (Node State per suite; step-10 exception; prekey lifetimes):

* **Shared table.** In every run of a suite with any number of keys, the
  status of every `N` is the join of the claims of all accepted Retirement
  messages for it, whichever key's view accepted them
  (`T9_suite_status_is_join`).
* **A1/B1.** Once `N` is retired in the shared table, no key accepts a
  Sealed Message from `N` other than a Retirement Notice for `N`
  (`T9_suite_retired_sender`), no Bundle for `N` is accepted
  (`T9_suite_no_bundle_for_retired`), no key sends to `N`
  (`T10_suite_no_send_to_retired`), and `N` stays retired
  (`T9_suite_once_retired`).
* **B2.** Every Retirement message that the node sent for any of its keys
  stays applied to the shared table (`T10_suite_own_messages_applied`); a
  message for an own Node Identifier accepted through any key has a claim
  that none of the node's own messages for that key has
  (`T10_own_message_never_news`), so the node never takes its own message
  as news nor treats a key as exposed because of it. After it sends a
  Revocation or Rotation with key `x`, every copy is rejected in the view of
  every key (`T10_own_retirement_noted_in_other_key`, restated). A
  conflicting foreign Rotation for `x` is accepted, revokes `x`, marks only
  `x` exposed (`T10_foreign_rotation_exposes_only_retired_key`, restated),
  also after the per-key state of `x` was reduced to its remnant
  (`T10_foreign_rotation_after_forget`).
* **Per suite.** A Bundle is processed once with the suite, held once,
  changes no key, and its replay is rejected (`T8_suite_bundle_once`); two
  keys of a suite never encrypt two messages to the same one-time prekey
  before its `not_after` (`T3_suite_one_time_once`).
* **A2 (step-10 exception).** For a retired sender, a Sealed Message is
  accepted exactly when steps 1–9 and 11 hold and its content is a
  Retirement Notice for the sender that rules 1–3 accept
  (`T9_retired_sender_announces`); besides `last_sequence`, its only effect
  is that status change (`T9_retired_sender_announces_effect`); no Data,
  Acknowledgment or Data Request, and no notice for another node, is
  accepted (`T9_retired_sender_announces_only`). The scenario: `A` rotated
  at a peer by an attacker's Rotation, the owner's `R1` in a notice signed
  with `A` gives `A` revoked (`T9_owner_rotation_reaches_holder`). This
  replaces `Limit_retired_sender_cannot_announce`.
* **Prekey lifetimes.** Every prekey a node holds was generated at a time `g`
  of the run with `not_after ≤ g + 29 days` (`T10_prekey_generated_bounded`);
  at any later time it still holds it only if now < g + 29 days (one-time)
  or now < g + 59 days (signed) (`T10_prekey_lifetime_bounded`). Bundles
  hold records with `not_after ≤ now + 30 days` for both kinds
  (`T8_bundle_lifetimes`).
* `#eval` (two keys of one suite): `(true, true, true, false, false, true)`;
  own Node Identifiers: `(true, true, some true, none, false, true)`; A2:
  `(true, true, true, false, false)`.

* **S** (validity depended on the receiver). Validity is the same for every
  party that supports the suite of `N` (`T9_validity_same_for_all`). The
  status that results from valid Retirement messages for `N` is the fold of
  `joinStatus` over their claims, which is commutative and idempotent, so it
  depends only on the set of claims (`T9_status_depends_on_set`); from no
  status it is: none for no message, rotated for one claim "rotate", revoked
  as soon as there is a Revocation or two different claims
  (`T9_status_of_set`). A relay (`T9_relay_status_is_join`) and a node
  concerned by `N` (`T9_node_status_is_join`) compute exactly this, so two
  relays, two nodes, or a relay and a node that process the same set end with
  the same status (`T9_relays_same_status`, `T9_nodes_same_status`,
  `T9_relay_node_same_status`). A node that processes a relay's answer to a
  Fetch ends with the relay's status, with no hypothesis on suites
  (`T9_relay_evidence_convinces_node`). Two Rotations that conflict, or a
  Revocation, among the messages processed give revoked whatever else is
  processed and in whatever order (`T9_node_conflict_always_revokes`,
  `T9_node_revocation_always_revokes`, `T9_relay_conflict_always_revokes`,
  `T9_relay_revocation_always_revokes`). `#eval`: `(true, 2, true, true, 2)`.
* **U** (`successor` was not signed). No party accepts a Rotation of `N` whose
  `new_suite`, `new_node_id` or `SHA256(successor)` differ from one that the
  key of `N` signed (`T9_rotation_only_as_signed`, under `Unforgeable`; the
  `successor` bytes themselves under `SuccessorHashInjective`). A verified
  successor did sign `successor_signed_data` (`T9_verified_successor_agreed`,
  `T9_verify_later_sound`), an honest Rotation is verified by every node that
  supports `new_suite` (`T9_honest_successor_verified`), and two Rotations
  that agree give the same answer to the successor check
  (`T9_agreeing_rotations_same_verification`). The toy instance has no
  `#eval` for this: its `verify` accepts every signature of the right length.
* **V** (`successor` had no bound). A valid Retirement message is at most
  21782 bytes (`T13_valid_retirement_size`), a relay's answer to a Fetch for a
  retired Node Identifier at most 43564 (`T13_retirement_answer_size`), and
  the bound is reached by two Rotations of suite 0x02 with a 16384-byte
  `successor`; `Nik + Nsig` is 96 and 5357 (`T13_retirement_numbers`). Every
  valid Rotation, and every Sealed Message that carries one in a Retirement
  Notice, has a `body_length` of at most 65535
  (`T13_retirement_within_accepted_size`).
* **H** (only the first own message was recorded). Every Retirement message
  that a node sends is applied to its own state, in every run
  (`T10_own_messages_applied`); a Retirement message for its own Node
  Identifier that passes rules 1 to 3 has a claim that none of the messages it
  sent has (`T10_own_retirement_accepted`), and a copy of a message that it
  sent, or any message that agrees with one, is rejected
  (`T10_own_copy_rejected`). The copies are kept (`T10_sent_kept`). A Rotation
  that conflicts with the node's own is accepted, and the node then treats its
  key as exposed (`T10_conflicting_own_rotation`).
  `#eval`: `(true, true, some false, some false, 2)`, and the first four
  values of the `#eval` under K and R.
* **P** ("once the node has replaced its signed prekey"). The text now says
  "once the exposed prekeys have expired". No honest node encrypts to a prekey
  whose `not_after` has passed (`T10_sends_only_to_unexpired`); until then a
  relay can still hand it out, which the spec says
  (`Limit_exposed_prekey_served_until_expiry`).

* **K** and **R** (an exposed owner and a succession that another party
  signed; the pair of Rotations, half delivered). The pair is gone. A node
  that sent its Rotation and then accepts one that conflicts with it treats
  its key as exposed, can send its own copy again, alone, with or without its
  key, and never sends a Rotation with the claim of the one it accepted
  (`T10_exposed_owner_resends_own_rotation`, `T10_first_rotation_resent`).
  More generally a node that has retired its key, exposed or not, sends no
  Rotation other than the first one that it sent, and none at all if it sent
  none (`T10_only_first_rotation`, `T10_rotation_allowed`), so all the
  Rotations that a node sends agree, in every run (`T10_one_successor`, now
  without a condition). At the other parties: a relay or a node that has the
  identity rotated by the other Rotation records it as revoked when the
  node's own arrives (`T10_resent_rotation_revokes_holders`; in any order and
  among other messages `T9_relay_conflict_always_revokes`,
  `T9_node_conflict_always_revokes`); a relay or a concerned node that had
  nothing is left at the succession that the node itself named, not at
  revoked (`T10_resent_rotation_alone_gives_own_succession`). After a
  Revocation that it sent, and after one that it accepted, a node sends no
  Rotation (`T10_no_rotation_once_revoked`,
  `T10_no_rotation_after_revocation`, `T10_accepted_revocation_noted`,
  `T10_no_rotation_after_accepted_revocation`,
  `T10_own_revocation_accepted`). With the key or a Revocation signed in
  advance it sends a Revocation (`T10_keyholder_revocation_sent`,
  `T10_presigned_revocation_sent`, `T9_node_revocation_always_revokes`,
  `T9_relay_revocation_always_revokes`). The residual case is
  `Limit_exposed_owner_without_means`. All of these include Retirement
  Notices signed with the retired key.
  `#eval`: `(true, false, true, some true, true, true, true, false, true, false, true)`.
* **W**. `T9_relay_answer_at_node` is the corrected sentence: the relay's
  status for a node that had none, that status or revoked in every case.
* **Q**. With a Fetch for the successor outstanding, the node ends with the
  relay's status for it (`T9_fetch_for_successor_learns`); without it, the
  Retirement message is rejected (`Limit_successor_not_dealt_with`).
  `#eval`: `(some true, false, false, true, false)`.

Changed statements. Round thirteen: `T4_delivery_through_relay` lost the
hypothesis `c.session = none` added in round twelve (back to the round-eleven
strength). `connStep_cases` and `T14_retrieve_authentic` lost the conjunct
`c.session = none` in the Retrieve cases (a Retrieve is no longer refused
for that reason; it is refused by step 4). `ConnInv` has two more conjuncts
(no Challenge after an accepted Retrieve; at most one waiting batch);
`connPush` checks that no batch waits; `ConnEv` has `close`.
`Toy.T5_retrieval_nonvacuous` again expects the same Retrieve on the
connection to close it; `Toy.T5_withheld_ack_keeps_batch` is restated (no
push while batch 0 waits). `Toy.Defect_withheld_then_pushed_lost` is gone,
replaced by the theorems above. T1–T8 are unchanged in round thirteen apart
from the T4 hypothesis removed.
Round twelve: `Body.retrievalEnd` has `batch` and
`count`, `ConnOut.batch` a batch number, `nodeBatch` takes the batch number
and returns it as the Ack; `T1_retrieval_messages` takes `j k`,
`T1_retrieval_body_lengths` gives 8 for a Retrieval End. `connStep_cases`,
`T14_retrieve_authentic` (also: `c.session = none`, batch 0, `sent`),
`T14_retrieve_by_key_holder`, `T14_challenge_single_use`,
`T14_retrieve_not_reusable`, `T14_revoked_cannot_retrieve`,
`T14_push_batch`, `T14_push_in_order` follow the new `Conn`;
`T14_deleted_only_after_ack` now names the batch by number
(`(k, b) ∈ c.pending`); `T14_ack_after_processing` concludes `k = num`
(the Ack carries the batch number) and `batch.length = count`.
`T4_delivery_through_relay` has a new hypothesis `c.session = none` (the
connection has not retrieved yet): a weaker T4 statement, needed because
the model lets a connection retrieve once (C8 below); its conclusion now
names batch 0. `PrekeyDeadlines` (and so `T10_prekey_key_deadlines`,
`T10_accepted_within_deadlines`) has `now < not_after + twoDays` for a
one-time prekey, and `T10_prekey_lifetime_bounded` `now < g + 29 days +
2 days`, from the new spec deadline. `T14_relay_table_sources` and
`RNode.step_table` have a case for verifying later; `ROp` has
`verifyLater`. `Toy.Defect_skipped_ack_deletes_batch` and
`Toy.Defect_one_time_expires_in_transit` are gone, replaced by the
theorems above. T1–T3 and T5–T8 statements other than the T1 retrieval
statements above are unchanged; T7 gained `T7_one_time_held_at_retrieval`.
Round eleven: `RelayTable` maps to `(relay list,
optional sequence)`, so `T14_relay_table_sources` states the new entries
(a Contact keeps the sequence; a Relay List is recorded only when newer; a
fourth case for the successor of a Rotation), and `T14_sends_to_bundle_relay`
and `RNode.step_toRelay` name the entry `(l, q)`. `T14_ack_after_processing`
has one more conclusion (no message of an acknowledged batch was rejected
only because of the rate limit). `T14_no_mail_without_publish` and
`relayRunAll_lastPublish_origin` have one more conclusion (the Publish has a
valid signed prekey), and `relayStep_pub` one more conjunct, from C5.
`relayListOf` also gives the sequence; `relayListOf_accepted` gives it.
`Toy.Defect_relays_reorder_loss` is now `Toy.Limit_relays_reorder_loss` with
one more component (the one-relay case); `Toy.Defect_relay_table_regresses`,
`Toy.Defect_rate_limited_message_lost` and `Defect_successor_not_fetchable`
are gone, replaced by the theorems above. T1–T8 are unchanged in round
eleven except `T3_resent_rejected_unchanged` (new). Round ten: `HonestSetup` (hypothesis of
`T4_completeness` and `T4_completeness_detailed`) has a new field `rl_ok :
relayListContentOk ctype content = true` — the content of a Relay List must
be a valid RelayList; it holds by definition for every other content type,
so T4 is unchanged for content types 0x01–0x04. `T12_relay_forwards` has a
new hypothesis (a Publish accepted in the last 30 days) and
`T12_relay_forward_sound` a new conclusion (the same), from the new MUST of
"Relay Behavior"; `relaySealed` takes the time. `T12_relay_retrieve` is gone
with the abstract `relayRetrieve` (retrieval is now specified, and messages
are deleted only after a Retrieval Ack; see T14). `contentLengthOk_ge` gives
6 instead of 8 (a RelayList can have 6 bytes); `parseInner` has the step-7
Relay List check; `thirtyDays` moved to `Node.lean`. T1–T3 and T5–T8 are
unchanged. Round nine: none. Only new theorems and definitions
(`NodeOp.isRotate`, `recordOwn_sent`, `nodeOp_rot_origin`,
`SuiteNode.signedRot`, `RotKept`, `housekeep_ownIds`, `nodeOp_sealed_send`,
`SuiteNode.step_rot_signed`, `bundleRun`, `receiveDetailed_fetch_count`,
`SuiteNode.answerOp`). T1–T8 are unchanged in round nine. Round eight: `State` has a new field `keyless` (default
`false`); "one of its own Node Identifiers" counts the key of the state only
when it is not `keyless`. `concernedBy_iff` and `concernedBy_own` changed
with it, and three statements gained the hypothesis that the state is that
of a key: `T9_own_revocation_complete` (`rcv.keyless = false`),
`T10_own_revocation_accepted` (`s.keyless = false`) and the lemma
`nodeStep_recv_own_revocation` (`keyless = false`, or the own Node
Identifier already has a status). Every state built by the earlier
theorems has `keyless = false`. `SuiteNode.recv` processes the messages of
a keyless suite; `SuiteOp` has `fetch`; `T10_keyless_sends_nothing` now
also allows a Fetch. `Defect_successor_in_keyless_suite_unlearnable` is gone
(the spec took the fix). T1–T8 are unchanged in round eight.
Round seven: `T8_bundle_lifetimes` is stronger (the
one-time prekey of a Bundle also has `not_after ≤ now + 30 days`).
`HonestSetup.not_retired` (hypothesis of `T4_completeness`,
`T4_completeness_detailed`) is weaker: the sender is not retired, or the
message is a Retirement Notice for the sender; T4 is therefore stronger.
`T9_accepted_sender_active`, `T9_retired_sender_rejected`,
`T9_retired_never_accepted` and `T9_once_retired` now state the exception
(a retired sender gets through only with a Retirement Notice for itself).
`T9_concerned_only` has two more hypotheses (no peer record in another key's
table, `N` not among the own Node Identifiers) and `T9_concerned_only_trace`
two more disjuncts; `Limit_successor_not_dealt_with` needs `N'` not among
the own Node Identifiers. `T10_own_retirement_noted_in_other_key` and
`T10_foreign_rotation_exposes_only_retired_key` are restated over
`SuiteNode` (any number of keys, one shared table) instead of `Node2`.
`Limit_retired_sender_cannot_announce` is gone (the spec now lets the
notice through). The `TwoKeys.lean` model (`Node2`, `noteOther`) is gone.
Round four: `T9_valid_for_fewer_suites`,
`T9_node_status_order`, `T9_relay_status_order` and
`T9_relay_evidence_node_bound` are gone, because validity no longer depends on
the receiver; `T9_relay_evidence_convinces_node` lost its hypothesis on
suites; `T10_own_messages_recorded` became `T10_own_messages_applied`;
`T13_verified_rotation_size` is now about Rotations whose successor is
verified. Round five: `T10_no_rotation_once_revoked` no longer covers a node
that only treats its key as exposed (the spec now lets it send the pair), and
it, `T10_no_rotation_after_revocation` and `T10_one_successor` now also cover
Rotations carried in Retirement Notices; `T10_one_successor` is for runs at
the end of which the node does not treat its key as exposed. Round six:
`T10_pair_only_when_revoked`, `T10_conflict_accepted_pair_ready`,
`T10_exposed_owner_sends_pair`, `T10_pair_revokes_everywhere` and
`Defect_R_half_of_pair_installs_succession` are gone with the pair;
`T10_rotation_allowed` now says: no Revocation sent, none accepted, and the
Rotation is the first one sent; `T10_no_rotation_once_revoked` also covers a
node that accepted a Revocation; `T10_one_successor` lost its condition on
the final state.

## Defects of the present text

Round thirteen. Class (a): none. Class (b): none. Class (c): none.

What was tried: the E1 rules against every interleaving on one connection
(Acks of unknown or deleted batches, pushes, closing, new messages,
Retirement messages: `T14_withheld_batch_kept`, `T14_no_batch_while_waiting`,
`T14_closed_inert`); a rate-limited message in a batch with accepted
messages of other senders (they are rejected as replays at the next
retrieval, `T3_resent_rejected_unchanged`); a pushed batch with a
rate-limited message (withheld and closed like batch 0); a lost Retrieval
Ack (the batch comes again first in batch 0); the rate limit still exceeded
at the next retrieval (no Ack again, nothing lost); two connections open
for the same Node Identifier (each batch 0 is the stored messages in order;
a later batch on one is a replay on the other); a Retrieve after an
accepted one, and Retrieve Requests before a Retrieve (the last Challenge);
messages to a retired key's one-time prekey (C9, the stated exception);
the grace period against single use and the store window (unchanged since
round twelve); verifying a successor later after a Relay List of the
successor was recorded (nothing changes). Multi-relay reordering remains
the stated limit (`Toy.Limit_relays_reorder_loss`).

The round-twelve findings are in the text now; what holds is listed under
round thirteen above. They read (the witness named there is gone):

Round twelve. Class (a): one. Class (b): none. Class (c): two.

**(a) E1. A withheld Ack followed by a pushed batch from the same sender
loses the withheld message.** "A node SHOULD NOT send the Retrieval Ack of
a batch in which it rejected a message only because its limit on the
creation of new peer records was exceeded …; it retrieves the batch again
later, when the messages that it accepted are rejected as replays and the
others can be accepted"; "On the same connection, the relay MAY then send
Sealed Messages that arrive later, as further batches … A batch contains
only messages that the relay has not yet sent on this connection"; step
10 rejects a `sequence` not greater than `last_sequence`. Scenario
(`Toy.Defect_withheld_then_pushed_lost`): batch 0 `[m1]` (sequence 1 of a
new sender) is rejected under the limit and not acknowledged; `m2`
(sequence 2, same sender) arrives and is pushed as batch 1 when the limit
allows; the node accepts it and acknowledges batch 1; at the next
retrieval the relay sends `[m1]` again and the node rejects it (step 10).
The same two messages in one batch, in order, are both accepted. "the
others can be accepted" is false here. Fix: "A node that does not send the
Retrieval Ack of a batch closes the connection and retrieves again later"
(the relay then sends `m1` and `m2` in order), or "a relay does not push a
further batch on a connection while a batch of it waits for its Retrieval
Ack".

**(c)** C8. The text does not say whether a node may send a second
Retrieve Request and Retrieve on a connection on which a Retrieve was
accepted. If it may, step 5 ("the Sealed Messages that it stores … batch
0") contradicts "A batch contains only messages that the relay has not yet
sent on this connection" and gives two batches the number 0. The model
ignores them; say "one retrieval per connection" or how the second one is
numbered. C9. "A message encrypted to a one-time prekey just before its
`not_after` can then still be decrypted, since the node keeps the private
key for two days after `not_after`" does not hold for a key retired less
than about 30 days before: "MUST delete every prekey private key of that
identity no later than 30 days after it first sent a Retirement message"
comes first (`Limit_retired_one_time_lost`; the identity key is deleted
then too, so the node can no longer retrieve). Add "of a key that is not
retired" or refer to {{retiring}}.

Round twelve, what was tried without a further finding: the grace period
against one-time prekey single use (the sender selects a one-time prekey
only before its `not_after`, so a second message to it after `not_after`
is never sent; the private key is deleted on acceptance, so a replay is
rejected; the relay may forget the `prekey_id` after `not_after`, and the
owner never reuses one); against the relay's store window (a Bundle's
records expire within 30 days of the Publish, `T14_bundle_within_store_window`;
the grace only concerns the node); the forward-secrecy bound (31 days after
generation, `T10_prekey_lifetime_bounded`); an Ack naming an already
deleted batch (ignored); Acks of several batches in any order (each
deletes only its batch); a lost Ack (the batch is sent again on a new
connection, harmless by `T3_resent_rejected_unchanged`); verify later when
the successor already has an entry, or is of another suite (nothing
changes in this model).

The round-eleven findings are in the text now; what holds is listed under
round twelve above. They read (the witnesses named there are gone):

Round eleven. Class (a): two. Class (b): none. Class (c): two.

**(a) D1. A withheld Retrieval Ack makes the next one delete the withheld
batch.** "Retrieving Stored Messages": "On the same connection, the relay
MAY then send further Sealed Messages as they arrive, each batch followed by
a Retrieval End. The Retrieval Acks of a connection answer its batches in
the order in which they were sent, and the relay deletes the messages of
each batch when it receives the matching Retrieval Ack", and "A node SHOULD
NOT send the Retrieval Ack of a batch in which it rejected a message only
because its limit on the creation of new peer records was exceeded; it
retrieves the batch again later". The text does not say that a node that
withholds an Ack stops acknowledging on that connection. Scenario
(`Toy.Defect_skipped_ack_deletes_batch`): key 1 gets the batch `[m1]` and
rejects `m1` only because of the limit, so it sends no Ack; `m3` from
another sender arrives and is pushed as the batch `[m3]`; the limit now
allows, the node accepts `m3` and acknowledges with count 1; the relay
takes that Ack as the one of `[m1]` and deletes `m1`, which the node would
now accept; it keeps `m3`. Every party followed the rules. (With `m3` from
the same sender, `m1` would also be lost to step 10, since the pushed
batch puts `m3` first.) Fix: "A node that does not send the Retrieval Ack
of a batch closes the connection after processing it and retrieves again
later on a new connection", or "a relay does not send a further batch on a
connection while a batch of it waits for its Retrieval Ack", or number the
batches and put the number in the Retrieval Ack.

**(a) D2. A message to a one-time prekey near its expiry cannot be
received, however often the node retrieves.** "Sending a Sealed Message",
step 2: "selects the one-time prekey of the Bundle if there is one, its
`not_after` is greater than now"; "Prekeys": "It MUST delete the private
key of a one-time prekey … no later than when the prekey expires"; the new
"A node SHOULD retrieve from each of its relays at least once a day: a
message encrypted to a one-time prekey cannot be decrypted after the
prekey's `not_after`". Nothing bounds the time between encryption and
`not_after`, so retrieving once a day (or at any rate) does not avoid the
loss. Scenario (`Toy.Defect_one_time_expires_in_transit`): at `T - 1` the
sender's Bundle keeps its one-time prekey (`not_after` `T`) and selects
it; the node accepts the message at `T - 1` and rejects it at `T`, the
next moment it could retrieve. Fix: keep the private key of a one-time
prekey for a grace period, as for signed prekeys ("no later than one day
after the prekey expires", which matches the daily retrieval), or let a
sender select a one-time prekey only if its `not_after` is at least one day
(plus the clock margin) after now, and the relay give one in a Bundle only
then.

**(c)** C6. A Retrieval Ack whose `count` is not that of the oldest batch
waiting for one: the text does not say what the relay does (the model
ignores it, so all later Acks of the connection are ignored too); say
"ignores it" or "closes the connection". C7. B3 applies "when it accepts a
Rotation"; a node that verifies the successor later (the MAY of
"Processing a Retirement Message") records no relay list for it; say
whether the rule also applies then.

Round eleven, what was tried without a further finding: a Contact after a
newer Relay List (the Contact's list is recorded and the sequence kept, so a
later Relay List must be newer still: as the text says); a Relay List from
a retired `N` (rejected at step 10, `T14_relay_list_not_from_retired`); the
successor rule when the successor already has an entry (nothing changes)
and for a Relay List later sent by the successor (recorded, no sequence
was recorded for it); the successor rule with a Rotation carried in a
Retirement Notice (handled as a direct one); a Relay List and a Rotation in
one event (impossible: different content types); retrieval of a rate-limited
batch on a new connection (the relay sends the stored messages in order, so
the others of the same sender come after it); the storage window with a
Publish whose signed prekey is invalid (no longer extends it); the C4 rule
with publications after the removal (the time of the last Publish counts).

The round-ten findings are in the text now; what holds is listed under
round eleven above. They read (the witnesses named there are gone or
renamed in round eleven, see "Changed statements"):

Round ten. Class (a): one. Class (b): three. Class (c): five.

**(a) A1. The relay table regresses with two identity keys of a suite.**
"Node State": the relay table is per suite; "Relays of a Node": "A node
records in its relay table … the relay list of every Relay List content
that it accepts from that Node Identifier. Since `sequence` increases, the
last one accepted is the most recent." Sequences are compared per identity
key (step 10, one peer table per key), so two keys of one suite each accept
the Relay Lists that a sender sent them, in any order across the two keys.
Scenario (`Toy.Defect_relay_table_regresses`): `S` sends its new list
`[a2]` (sequence 2) to key 1 and its old list `[a1]` (sequence 1) to key 2;
the second arrives later; both are accepted and the table ends with `[a1]`.
The node then sends its Fetches and messages for `S` to a relay `S` removed;
after 30 days `S` no longer retrieves there. Fix: "the relay list of a Relay
List content that it accepts from that Node Identifier, with any of its
identity keys, if its `sequence` is greater than that of the last Relay List
content that it recorded for it" (the sender's counter is per identity key,
so its sequences are comparable across the receiver's keys), or keep the
relay table per identity key.

**(b) B1. Messages through two relays arrive out of order.** "To send to
`N`, a node sends its Fetch for `N` to one or more relays … and sends each
Sealed Message to the relay that answered with the Bundle that it uses";
step 10 rejects a `sequence` not greater than `last_sequence`. The text does
not say whether a sender keeps to one relay of a recipient (as "Transport"
says for transports) or in which order a node retrieves at its relays.
Scenario (`Toy.Defect_relays_reorder_loss`): the sender's message 1 is at
relay A, message 2 at relay B; the node retrieves at B, then at A: message 2
is accepted, message 1 rejected, both acknowledged and deleted. No party
broke a rule. Fix: "A sender SHOULD send its messages to one recipient
through one relay of the recipient's relay list, and use another only when
that relay does not answer" (as "Transport" does for transports), or say in
"Security Considerations" that messages sent through two relays can arrive
out of order and that the later one is then rejected.

**(b) B2. A transient rejection becomes a loss.** Step 11: "If the peer
table has no record for `sender` and the node's limit on the rate of
creation of new peer records is exceeded, reject"; "Retrieving Stored
Messages": "After it has processed them, the node sends a Retrieval Ack with
the same count. The relay then deletes those messages." The text does not
decide whether a node may withhold the Retrieval Ack for a batch with a
message it rejected only because of that limit. Scenario
(`Toy.Defect_rate_limited_message_lost`): a first message of a new sender,
rejected under the limit, is acknowledged and deleted; the same message is
accepted a moment later by the same node with the limit not exceeded. Fix:
"A node SHOULD NOT send the Retrieval Ack for a batch in which it rejected a
message only because its limit on new peer records was exceeded; the relay
then sends the batch again", or state that such a message is lost.

**(b) B3. Where to find a successor.** "A node that replaces an identity key
with a Rotation SHOULD publish the prekeys of the successor at the relays of
the relay list of the retired key … so that peers find the successor where
they found the retired key"; "Before an application treats `new_node_id` as
the successor of `N`, the node SHOULD send a Fetch for it"; but "To send to
`N`, a node sends its Fetch for `N` to … relays of the relay list of `N` in
its relay table … A node that has no relay list for `N` cannot send to `N`",
and the relay table is set only by Contacts and Relay Lists. The text does
not say whether a peer may use the relay list of `N` for its successor.
Witness (`Defect_successor_not_fetchable`): with no relay list for the
successor, the node sends no Fetch for it to any relay, and accepting the
Rotation (or any Retirement message) records none. Fix: "When a node accepts
a Rotation of `N` whose successor is verified, it MAY record the relay list
of `N` as that of `new_node_id` if it has none for it", and let the Fetch
for a successor go to the relays of `N`.

**(c)** C1. "A RelayList is valid if …" omits `host_length` ≥ 1, which is a
MUST of the field; say it in the validity rule. C2. Step 4 of "Retrieving
Stored Messages": "follows a Challenge that the relay sent on this
connection" and "the Node Identifier … of the Retrieve Request" do not say
which, if a node sends two Retrieve Requests on one connection; say "the last
Challenge", "the Retrieve Request that it answered". C3. "deletes each batch
when it receives the matching Retrieval Ack": a `count` matches two batches
of the same size; say that Retrieval Acks are matched to batches in order,
and that the relay deletes the messages of the batch (not the first `count`
messages it stores — they differ when two connections retrieve for the same
Node Identifier). C4. "MUST continue to retrieve from a relay that it
removed … until 30 days after it last published prekeys there": a message
stored just before that moment is only collected by a retrieval at or after
it; say "and retrieves there at least once after that moment". C5. "a Node
Identifier for which it has accepted a Publish in the last 30 days": a
Publish whose Prekey Records are all discarded as invalid is accepted (only
a retired Node Identifier is rejected), so anyone can keep the window open
by sending `ik` alone; say "a Publish with a valid signed prekey" if that is
the intent. (Also a consequence, not a defect: a message encrypted to a
one-time prekey and retrieved after its `not_after` cannot be decrypted,
since the private key MUST be deleted then.)

Round ten, what was tried without a further finding: a rotated identity
retrieving (allowed: the relay checks only "not revoked", and owner rules do
not forbid signing a Retrieve; the relay keeps storing for a rotated `N`
until 30 days after its last Publish, which matches the prekey lifetimes);
the storage window against the lifetimes of signed prekeys
(`T14_bundle_within_store_window`); multiple keys per suite with one Relay
List per key (finding A1); the step-11 limit (finding B2; a Relay List from
an unknown sender is under the same limit as any first message); a Revoked
`N` (no retrieval, no storage, `T14_revoked_cannot_retrieve`,
`T12_relay_revoked_no_mail`); Retrieve replay across relays and connections
(`T14_retrieve_not_reusable`); the transport rule for the three answered
messages.

Earlier rounds: none open.

The three (b) cases and ten wording points of the round-nine review are in
the text; what now holds is listed under round nine above.

What was tried in round nine without finding a defect:

* B1 against the relay: a node with `k` Fetches for `N` accepts at most `k`
  Bundles for `N`; a Bundle after a Retirement message for `N` is rejected
  (no Fetch left, and `T9_bundle_not_retired`).
* B2 with forgetting: since step 2 selects a one-time prekey only before its
  `not_after`, forgetting the `usedOneTime` entry after it never allows a
  second message to it; and since Bundles whose signed prekey expired are
  dropped, step 1 never has to fall back to an expired signed prekey.
* B3/C2 with several keys of one suite: a notice for key `x` signed with key
  `y` is checked against `x`'s record (`othersAllow`), so `y` cannot carry
  a Rotation of `x` that `x` did not sign; a Rotation of `x` accepted from
  outside (an attacker holding `x`) is in `x`'s `accepted`, never in its
  `sent`.
* C8 with a rotated key: the rotated key accepts and cannot answer
  (`Limit_retired_cannot_acknowledge`); its successor is another key with
  another Node Identifier, so it never answers in its place. The sender of
  the message gets no Acknowledgment; that is what the text says.
* C1: a message is addressed to one Node Identifier, so the per-key
  replay records of two keys never need to be shared.

The finding of round seven, (a) "a suite without identity key cannot learn
the successor's retirement", and the four (c) points are fixed in the text;
what now holds is listed under round eight above.

What was tried in round eight without finding a defect:

* The supported suite without identity key: it processes Bundles and
  Retirement messages, sends Fetches, has no own Node Identifier, accepts no
  Sealed Message and sends none; adding a key later turns it into an
  ordinary suite state with the same table.
* Links across suites in `PNode`. A Retirement message for a Node Identifier
  `N` is a message of the suite of `N` (the Outer Header `suite`, and `N` is
  the hash of that suite and `ik`), and the content of a Retirement Notice
  must have the suite of the Sealed Message (step 11,
  `Limit_notice_has_suite_of_sealed_message`). So a Retirement message for
  one of the node's own keys only ever reaches the table of that key's
  suite: a cross-suite Rotation of the node's own key is processed in the
  suite of the retired key, where its claim is that of a message the node
  sent (`T10_own_message_never_news`), and never in the successor's suite.
  An own Node Identifier of another suite can equal a Node Identifier of
  this suite only through a SHA-256 collision (the suite byte is hashed).
  A foreign Rotation that names the node's own successor as `new_node_id`
  does not make it the successor: that needs the successor's signature
  (`T9_rotation_only_as_signed`, `T9_verified_successor_agreed`).
* The step-10 exception against "Security Considerations" ("which can only
  make it revoked": `T9_retired_sender_only_revokes`) and against the
  attacker who raised `last_sequence` (`Limit_peer_sequence_out_of_reach`,
  `T9_peer_gets_retirement_directly`).
* A Retirement Notice sent with another key of the same suite (rule 2,
  first case, through any key's peer table), the deletion of a retired key's
  state (its peer table goes, as "The only exception" allows; the table and
  its Node Identifier stay), and step 8 (`sender` equal to `receiver` only:
  a message from another own key is allowed, as the text says).

## Documented limitations

These follow from the rules, and the spec says so; each has a theorem.

* A successor of another suite cannot send a Retirement Notice for its
  predecessor (`Limit_cross_suite_successor_cannot_notify`,
  `Limit_notice_has_suite_of_sealed_message`).
* A retired sender can still deliver Retirement messages for itself in
  Retirement Notices, and nothing else
  (`T9_retired_sender_announces_only`).
* A retired identity sends no answer (`Limit_retired_cannot_acknowledge`).
* A Retirement Notice reaches a peer only while the peer accepts its
  `sequence`: an attacker with a copy of the key can push the peer's
  `last_sequence` to 2^64 - 1 (`Limit_peer_sequence_out_of_reach`), and a key
  whose counter is at 2^64 - 1 sends nothing (`Limit_sequence_exhausted_no_notice`).
  The peer still gets the Retirement message from a relay
  (`T9_peer_gets_retirement_directly`).
* A message that arrives after a later one of the same sender is rejected
  (`Limit_reordered_message_rejected`).
* A Fetch for a rotated `N` whose answer is the Rotation already accepted ends
  only by the local timeout; it has no effect on what the node accepts
  (`Limit_fetch_for_rotated_ends_by_timeout`).
* A relay rejects a Revocation for an `N` that two Rotations revoked
  (`T9_relay_revoked_final`).
* Replacing a signed prekey does not withdraw the one it replaces: a relay
  keeps the stored one when the replacement does not expire later, and
  confidentiality is restored only "once the exposed prekeys have expired"
  (`Limit_exposed_prekey_served_until_expiry`, `T10_sends_only_to_unexpired`).
* A node that accepted a Rotation for its own Node Identifier that it did not
  send, can no longer sign a Revocation, holds none signed in advance and has
  sent no Rotation of its own "has no means to cancel that succession": it
  sends nothing (`Limit_exposed_owner_without_means`, `_reachable`).
* A node that sends its own Rotation again cancels the other succession only
  at the parties that have it; a party that had nothing is left at the
  node's own succession (`T10_resent_rotation_alone_gives_own_succession`).
  A node without its key signs no Retirement Notice
  (`T10_no_key_no_signature`), so "to its peers" is then possible only with
  another identity key of the same suite.
* A node records no status for a successor that it has not dealt with
  (`Limit_successor_not_dealt_with`); a Fetch for the successor makes it
  learn its retirement (`T9_fetch_for_successor_learns`).
* A relay that forgets a one-time `prekey_id` after its `not_after` can store
  the same id again if the owner publishes it again (`#eval` in `Axioms.lean`:
  `[8, 8]`). `T8_relay_one_time_once` is for a relay that never forgets
  (`relayRun`). For a relay that forgets (`relayRunE`) what remains true is
  `T12_relay_forget_one_time`: the second Bundle is sent after the `not_after`
  of the one-time prekey in the first (`T12_relay_forget_fresh`). With the
  owner's rule "`prekey_id` unique per identity key" (`T10_prekey_ids_unique`)
  the second case never arises.
* Retirement is not global, and rule 2 makes a node ignore a Retirement message
  for a Node Identifier that it does not deal with: two nodes that receive the
  same messages can differ for that reason alone (`T9_concerned_only`).

## Not modelled, and limits of what is proved

* Round nine: `T10_own_rotation_signed` is about the state of one suite;
  a node with keys of several suites (`PNode`) has no send operation, so a
  notice for a key of suite X signed with a key of suite Y is not modelled
  (the text allows only the same suite). `T8_bundles_at_most_fetches` is
  over received byte strings without new Fetches in between (each Fetch
  adds one to the bound). `SuiteNode.answerOp` is the answer policy of the
  text, stated as a function; the model's `SuiteOp` lets a run send any
  allowed message with any key, and the theorem says which operation is the
  answer.
* The non-vacuity theorems of the per-suite model are about the concrete
  toy runs (`decide` on the toy instance), not existential statements over
  every correct instance.
* `PNode` does not tie each suite state's `otherSuites` (used in the
  successor check) to the suites that have a state in the `PNode`; a
  consistent node has them equal.
* The prekey-lifetime theorems are about `nodeRun` (one key); a key of a
  `SuiteNode` runs the same `nodeStep` on its view.
* `T5_nonvacuous` covers content types 0x01–0x03. For a Retirement Notice
  (0x04) acceptance is shown by `T9_notice_complete` and
  `T9_first_contact_notice_accepted` (under the conditions of `HonestSetup`) and
  on the toy instance by `Toy.T5_a2_nonvacuous` (a notice from a retired
  sender).
* The security of the algorithms (unforgeability, collision resistance) is a
  hypothesis; confidentiality (HPKE) is not expressible in this symbolic model:
  T7 and `T10_prekey_key_deadlines` state which keys are deleted and when, not
  what an attacker can compute. The claims of "Security Considerations" about
  what an attacker can decrypt, and about quantum-capable attackers, have no
  theorem.
* "PQSM uses a new HPKE context for every message": the randomness of a sender
  is an argument of `buildSealed`; that it is fresh is not expressible.
* "Implementations MUST support suite 0x01": the supported suites are a
  parameter (`State.supports`, `Relay.supported`); the theorems hold for every
  choice, so this requirement is not used and not enforced. A node always
  supports the suite of its own state.
* "Implementations MUST accept messages with a `body_length` up to 65535": the
  decoder puts no bound on `body_length` below 2^32, the size of the field
  (T1 holds for every well-formed message).
* Restarts: the state is a value that is never lost, which is what "including
  across restarts" requires of an implementation.
* A node that starts to support another suite later: `otherSuites` is a field
  of the state that no operation changes. `verifyLater` is a function of the
  state at the time it is called, so the `#eval` changes the field by hand.
* Rotations that a node signs in advance and does not send.
* The forwarding, by a node, of a Revocation of its own key that it accepted
  (the MAY "store the Retirement messages it accepts, and forward them" is
  not used for the node's own key: a conforming choice).
* The relation between two identities of the same node across suites: each
  suite is a separate `SuiteNode`, and a `PNode` only dispatches; the
  theorems on several keys are about one suite. A Retirement Notice signed
  "with another identity key" of the same suite is an operation of that key
  (allowed by `othersAllow` only for a copy that the retired key may send). The rules on what a node sends for its own key
  (`T10_only_first_rotation` and the others) are therefore proved for the
  messages that the state of that key sends: the Retirement messages
  themselves and the Retirement Notices signed with that key.
* A second preimage or collision of SHA-256 on `successor` is a hypothesis
  (`SuccessorHashInjective`), used where stated; without it two Rotations that
  agree can carry different `successor` fields
  (`T9_successor_collision_accepted`), which affects only the successor check.
* SHOULDs about when to act are possible in `nodeRun` but not forced, since a
  run is any sequence of operations: replace the signed prekey every 7 days;
  rotate every 90 days; send the Retirement message to peers; publish the
  successor's prekeys before a Rotation; send a Revocation, or the copy of its
  own Rotation, after accepting a foreign Rotation; Fetch a rotated `N` before trusting its successor; start
  the successor's retirement table as a copy; use one transport per recipient.
* Resource limits of a relay (rate limits on Retirement messages and on
  storage) are implementation policy and are not modelled: the relay model
  accepts every valid message.
* Relays do not exchange messages with each other; a sender reaches a
  recipient's relays through its relay list (`Pqsm/Retrieval.lean`).
* Round thirteen: the node's closing of a connection is the event
  `ConnEv.close`; the relay keeps the waiting batch of a closed connection
  (no Ack). `T14_earlier_before_later` is about one relay run after the
  messages are stored; Acks on other connections of the same Node
  Identifier in between delete only messages the node processed there.
* Round twelve: clocks are one `now` per party step; the clock agreement
  of `T7_one_time_held_at_retrieval` is a hypothesis (`ts ≤ te + d`,
  `d ≤ 1 day`), and "at least once a day" is the hypothesis
  `tr < ts + 1 day`, not a rule of the model. Verifying later is modelled
  for a successor of the suite of the node only (the relay table is per
  suite).
* Round eleven: the relay table is per suite, so the B3 rule is modelled
  for a successor of the same suite only; the "at least once a day"
  retrieval is not a rule of `KeyRelays` (its point is finding D2); the
  rate limit is a function of the state of a key and the time, so "the
  limit allows" is a hypothesis on that function.
* Round ten: the text form of a Contact (`pqsm1:` and base64url) and the
  syntax of `host` (DNS name, IPv4, IPv6) are not modelled; network addresses
  and connections are abstract (the relay's own addresses are a parameter,
  one `Conn` per stream connection, the relay state shared between them);
  node and relay share one clock; the MAY to delete unretrieved messages
  under storage limits, the SHOULD to send the Relay List to peers when it
  changes and the SHOULD to limit the rate of sending to one peer's relays
  are not modelled; the destinations of Publish and Retirement messages
  (the relays of the key) are not tracked by `RNode`. `T14_removed_relay_retrieved`
  is about `KeyRelays`, which is not linked to the prekeys that a key
  publishes: the bound `not_after ≤ t + 30 days` is a hypothesis (it is
  what `validRecord` enforces at the relay at the time of the Publish).
