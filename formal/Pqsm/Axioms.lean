/- Axiom audit of the main theorems (output is printed during `lake build`). -/
import Pqsm.Theorems.Parsing
import Pqsm.Theorems.StateProps
import Pqsm.Theorems.Completeness
import Pqsm.Theorems.NonVacuity
import Pqsm.Theorems.Auth
import Pqsm.Theorems.Prekeys
import Pqsm.Theorems.Sender
import Pqsm.Theorems.Retirement
import Pqsm.Theorems.RelayRetirement
import Pqsm.Theorems.RelayForget
import Pqsm.Theorems.Transport
import Pqsm.Theorems.Owner
import Pqsm.Theorems.Exchange
import Pqsm.Theorems.Limits
import Pqsm.Theorems.SuiteNode
import Pqsm.Theorems.ToySuite
import Pqsm.Theorems.ToyRelay

open Pqsm

-- T1
#print axioms T1_message_decode_encode
#print axioms T1_message_encode_decode
#print axioms T1_message_injective
#print axioms T1_sealed
#print axioms T1_publish
#print axioms T1_fetch
#print axioms T1_bundle
#print axioms T1_inner
#print axioms T1_record
#print axioms T1_content
#print axioms T1_header_checks
#print axioms T1_sealed_body_length
#print axioms T1_publish_body_length
#print axioms T1_bundle_body_length
#print axioms T1_fetch_body_length
#print axioms T1_decode_any_receiver
#print axioms T1_successor
-- T2
#print axioms T2_reject_unchanged
#print axioms T2_accept_frame
#print axioms T2_bundle_frame
#print axioms T2_retirement_frame
-- T3
#print axioms T3_replay_rejected
#print axioms T3_sequences_increasing
#print axioms T3_one_time_prekey_used_once
#print axioms T3_peer_records_persist
#print axioms T3_sender_one_time_once
#print axioms T3_sender_one_time_once_nodup
#print axioms sendRun_otp_fresh
#print axioms validateBundle_sendable
-- T4
#print axioms T4_completeness
#print axioms T4_completeness_detailed
-- T5
#print axioms Toy.T5_nonvacuous
-- T6
#print axioms T6_authentication
#print axioms T6_binding
#print axioms T6_peer_ik_consistent
-- T7
#print axioms T7_forward_secrecy
#print axioms T7_no_readd
-- T8
#print axioms T8_prekey_authenticity
#print axioms T8_prekey_authenticity_unique
#print axioms T8_bundle_answers_fetch
#print axioms T8_bundle_replay_rejected
#print axioms T8_bundle_after_timeout
#print axioms T8_bundle_replay_rejected_after_timeouts
#print axioms T8_bundle_lifetimes
#print axioms T8_relay_forward
#print axioms T8_relay_one_time_once
#print axioms T8_relay_one_time_once_from
#print axioms T8_relay_no_expired

-- T9–T13 (retirement, owner side, exchanges, relay
-- mailbox, transport)
#print axioms T1_revocation
#print axioms T1_rotation
#print axioms T1_revocation_body_length
#print axioms T1_rotation_body_length
#print axioms T9_accepted_sender_active
#print axioms T9_retired_sender_rejected
#print axioms T9_status_monotone_step
#print axioms T9_status_monotone
#print axioms T9_retired_never_accepted
#print axioms T9_once_retired
#print axioms T9_retirement_authentic
#print axioms T9_retirement_authentic_unique
#print axioms T9_table_justified_step
#print axioms T9_table_justified
#print axioms T9_reject_unchanged
#print axioms T9_notice_checked
#print axioms T9_notice_rejected
#print axioms T9_retirement_frame
#print axioms T9_concerned_only
#print axioms T9_concerned_only_trace
#print axioms T9_bundle_not_retired
#print axioms T9_no_bundle_once_retired
#print axioms T9_no_send_to_retired
#print axioms T9_rules_complete
#print axioms T9_equivocation_check
#print axioms T9_equivocation_revokes
#print axioms T9_same_rotation_rejected
#print axioms T9_revocation_revokes
#print axioms T9_revoked_final
#print axioms T9_revocation_complete
#print axioms T9_rotation_complete
#print axioms T9_second_rotation_complete
#print axioms T9_own_revocation_complete
#print axioms T9_notice_complete
#print axioms T9_relay_status_step
#print axioms T9_relay_status_monotone
#print axioms T9_relay_no_bundle_for_retired
#print axioms T9_relay_retire_deletes
#print axioms T9_relay_answers_evidence
#print axioms T9_relay_run_evidence
#print axioms T9_relay_evidence_convinces_node
#print axioms T12_relay_forwards
#print axioms T12_relay_forward_sound
#print axioms T12_relay_no_forward_to_revoked
#print axioms T12_relay_revoked_no_mail
#print axioms T12_forget_frame
#print axioms T12_forget_only_expired
#print axioms T12_relay_forget_one_time
#print axioms T12_relay_forget_one_time_from
#print axioms T12_relay_forget_fresh
#print axioms T13_frame_split
#print axioms T13_frame_sound
#print axioms T13_stream_roundtrip
#print axioms T13_stream_sound
#print axioms T13_stream_injective
#print axioms T13_message_frames
#print axioms T13_datagram_exact
#print axioms T13_datagram_one_message
#print axioms T13_large_message_stream
#print axioms T13_fetch_size
#print axioms T13_bundle_size
#print axioms T13_sealed_size
#print axioms T13_unverified_fetch_rejected
#print axioms T13_other_messages_any_transport
#print axioms T13_only_fetch_answered
#print axioms T13_run_unverified_fetches_ignored
#print axioms T13_run_only_fetch_answered
#print axioms T10_own_retirement_permanent
#print axioms T10_retired_outputs
#print axioms T10_one_successor
#print axioms T10_presign_does_not_retire
#print axioms T10_presigned_revocation_sent
#print axioms T10_sending_retires
#print axioms T10_no_key_no_signature
#print axioms T10_key_deadline
#print axioms T10_key_stays_deleted
#print axioms T10_held_bundles_not_retired
#print axioms T10_no_send_to_retired
#print axioms T10_never_sends_to_retired
#print axioms T10_sequence_increasing
#print axioms T10_prekey_ids_unique
#print axioms T10_follow_bounded
#print axioms T3_node_one_time_once
#print axioms T3_node_one_time_fresh
#print axioms T11_no_answer_to_rejected
#print axioms T11_no_answer_to_bundle_or_retirement
#print axioms T11_no_answer_to_ack_or_notice
#print axioms T11_request_answered
#print axioms T11_data_answer
#print axioms T11_answer_sound
#print axioms T11_answer_wellformed
#print axioms T13_retirement_message_size
#print axioms Toy.T9_nonvacuous_revocation
#print axioms Toy.T9_nonvacuous_rotation
#print axioms Toy.T9_nonvacuous_equivocation

-- Rule 2, deadlines, relay, owner
#print axioms T9_conflicting_rotations_revoke
#print axioms T9_first_contact_notice
#print axioms T9_first_contact_notice_accepted
#print axioms T9_relay_conflicting_rotations_revoke
#print axioms T9_relay_retirement_authentic
#print axioms T9_relay_revoked_final
#print axioms T10_no_rotation_once_revoked
#print axioms T10_no_rotation_after_revocation
#print axioms T10_retired_signs_no_succession
#print axioms T10_prekey_key_deadlines
#print axioms T10_accepted_within_deadlines
#print axioms T10_no_fetch_for_revoked
#print axioms T10_no_outstanding_fetch_for_revoked
#print axioms T13_verified_rotation_size
-- Validity is the same for every receiver; the status depends only on the
-- set of valid Retirement messages processed
#print axioms T9_validity_same_for_all
#print axioms T9_status_depends_on_set
#print axioms T9_status_of_set
#print axioms T9_node_status_is_join
#print axioms T9_nodes_same_status
#print axioms T9_every_change_is_a_join
#print axioms T9_relay_status_is_join
#print axioms T9_relays_same_status
#print axioms T9_relay_node_same_status
#print axioms T9_relay_evidence_at_node
#print axioms T9_node_conflict_always_revokes
#print axioms T9_node_revocation_always_revokes
#print axioms T9_relay_conflict_always_revokes
#print axioms T9_relay_revocation_always_revokes
-- The successor check, and what the hash in `rotation_signed_data` gives
#print axioms T9_verified_successor_agreed
#print axioms T9_verify_later_sound
#print axioms T9_honest_successor_verified
#print axioms T9_rotation_only_as_signed
#print axioms T9_successor_collision_accepted
#print axioms T9_agreeing_rotations_same_verification
#print axioms T10_follow_only_verified
-- The node's own Retirement messages
#print axioms T10_own_messages_applied
#print axioms T10_own_retirement_accepted
#print axioms T10_own_copy_rejected
#print axioms T10_conflicting_own_rotation
#print axioms T10_sent_kept
#print axioms T10_sends_only_to_unexpired
-- Sizes
#print axioms T13_valid_retirement_size
#print axioms T13_retirement_answer_size
#print axioms T13_retirement_numbers
#print axioms T13_retirement_within_accepted_size
-- Documented limitations
#print axioms Limit_notice_has_suite_of_sealed_message
#print axioms Limit_cross_suite_successor_cannot_notify
#print axioms Limit_retired_cannot_acknowledge
#print axioms Limit_reordered_message_rejected
#print axioms Limit_fetch_for_rotated_ends_by_timeout
#print axioms Limit_exposed_prekey_served_until_expiry
#print axioms Limit_exposed_owner_without_means
#print axioms Limit_exposed_owner_without_means_reachable
#print axioms Limit_successor_not_dealt_with
-- A node that accepts a Retirement message for its own key: which Rotation
-- it may still send; the relay's answer at a node; a Fetch for a successor
#print axioms T10_rotation_allowed
#print axioms T10_only_first_rotation
#print axioms T10_accepted_revocation_noted
#print axioms T10_no_rotation_after_accepted_revocation
#print axioms T10_own_revocation_accepted
#print axioms T10_first_rotation_resent
#print axioms T10_exposed_owner_resends_own_rotation
#print axioms T10_keyholder_revocation_sent
#print axioms T10_resent_rotation_revokes_holders
#print axioms T10_resent_rotation_alone_gives_own_succession
#print axioms T9_relay_answer_at_node
#print axioms T9_fetch_for_successor_learns
-- The node's own retirement in its Node State; two identity keys of one suite
#print axioms T10_own_record
#print axioms T10_resend_decided_by_node_state
#print axioms T10_no_rotation_signed_when_exposed
#print axioms T10_resend_after_conflict_or_revocation
#print axioms T10_own_retirement_noted_in_other_key
#print axioms T10_foreign_rotation_exposes_only_retired_key
#print axioms T10_exposed_node_sends_only_its_copy
-- the Node State split per suite and per key; the step-10 exception
#print axioms T9_suite_status_is_join
#print axioms T9_suite_retired_sender
#print axioms T9_suite_no_bundle_for_retired
#print axioms T10_suite_no_send_to_retired
#print axioms T9_suite_once_retired
#print axioms T9_retired_sender_announces
#print axioms T9_retired_sender_announces_effect
#print axioms T9_retired_sender_announces_only
#print axioms T9_owner_rotation_reaches_holder
#print axioms T10_foreign_rotation_after_forget
#print axioms T10_suite_own_messages_applied
#print axioms T10_own_message_never_news
#print axioms T3_suite_one_time_once
#print axioms T8_suite_bundle_once
#print axioms T10_prekey_generated_bounded
#print axioms T10_prekey_lifetime_bounded
-- A supported suite without identity key; delivery limits
#print axioms T9_keyless_suite_learns
#print axioms T9_suite_fetch_outstanding
#print axioms T9_supported_suite_learns
#print axioms T9_unsupported_suite_rejected
#print axioms T9_keyless_no_sealed
#print axioms T10_keyless_sends_nothing
#print axioms Limit_peer_sequence_out_of_reach
#print axioms Limit_sequence_exhausted_no_notice
#print axioms T9_peer_gets_retirement_directly
#print axioms T9_retired_sender_only_revokes
-- Own Rotations, one-time prekeys and Fetches per suite; answers by the
-- accepting key
#print axioms T10_own_rotation_signed
#print axioms T3_node_one_time_never_twice
#print axioms T3_suite_one_time_never_twice
#print axioms T10_suite_sends_only_to_unexpired
#print axioms T8_bundles_at_most_fetches
#print axioms T8_retirement_ends_all_fetches
#print axioms T3_accepted_by_one_key
#print axioms T11_suite_answer_by_accepting_key
#print axioms T11_suite_retired_key_no_answer
-- Relay addresses, relay lists, Contacts and retrieval ("Relays and
-- Prekey Distribution")
#print axioms T1_relay_address
#print axioms T1_relay_list
#print axioms T1_contact
#print axioms T1_retrieval_messages
#print axioms T1_retrieval_body_lengths
#print axioms T14_relay_list_valid
#print axioms T14_relay_list_not_from_retired
#print axioms T14_relay_table_sources
#print axioms T14_last_relay_list_highest
#print axioms T14_sends_to_bundle_relay
#print axioms T14_bundle_within_store_window
#print axioms T14_no_mail_without_publish
#print axioms T14_retrieve_authentic
#print axioms T14_retrieve_by_key_holder
#print axioms T14_challenge_single_use
#print axioms T14_retrieve_not_reusable
#print axioms T14_revoked_cannot_retrieve
#print axioms T14_deleted_only_after_ack
#print axioms T14_push_batch
#print axioms T13_unverified_retrieval_rejected
#print axioms T3_batch_resend_harmless
#print axioms T14_ack_after_processing
#print axioms T14_removed_relay_retrieved
#print axioms T4_delivery_through_relay
#print axioms Toy.T5_relay_list_nonvacuous
#print axioms Toy.T5_retrieval_nonvacuous
-- Relay table order, rate limits, removed relays, successor relays,
-- delivery order
#print axioms T14_relay_table_no_regress
#print axioms T14_stale_relay_list_ignored
#print axioms T14_rate_limited_accepted_later
#print axioms T3_resent_rejected_unchanged
#print axioms T14_removed_relay_retrieved_once_after
#print axioms T14_removed_relay_released
#print axioms T14_successor_fetchable
#print axioms T14_one_relay_in_order
#print axioms T14_push_in_order
#print axioms Toy.T5_relay_table_keeps_newest
#print axioms Toy.Limit_relays_reorder_loss
#print axioms Toy.T5_rate_limited_retrieved_again
#print axioms Toy.T5_successor_fetchable
-- Unknown Retrieval Acks, withheld batches, one-time prekeys in transit
#print axioms T14_unknown_ack_ignored
#print axioms T14_withheld_batch_kept
#print axioms T14_successor_fetchable_later
#print axioms T7_one_time_held_at_retrieval
#print axioms Limit_retired_one_time_lost
#print axioms Toy.T5_withheld_ack_keeps_batch
#print axioms Toy.T5_one_time_grace
-- One batch at a time per connection; closed connections; per-suite toy
-- instances
#print axioms T14_no_batch_while_waiting
#print axioms T14_closed_inert
#print axioms T14_earlier_before_later
#print axioms Toy.T5_withheld_then_new_connection
#print axioms Toy.T5_two_keys_nonvacuous
#print axioms Toy.T5_own_ids_nonvacuous
#print axioms Toy.T5_a2_nonvacuous
#print axioms Toy.T5_keyless_successor_nonvacuous

-- Executable sanity checks on the toy instance (not proofs):
-- the 6 (prekey kind × content type) combinations are accepted …
#eval Toy.demo
-- … and a replay of each accepted message is rejected (expect all `false`).
#eval [Toy.preSigned, Toy.preOneTime].flatMap fun p => [1, 2, 3].map fun ct =>
  let M := (buildSealed Toy.crypto Toy.sender (Toy.receiver.ownId Toy.crypto) p.kind p.prekeyId
    p.pk ct (Toy.contentFor ct) []).2
  match receive Toy.crypto (fun _ _ => false) 0 Toy.receiver M with
  | some (s', _) => (receive Toy.crypto (fun _ _ => false) 0 s' M).isSome
  | none => true
-- Rate limit (step 11): with the limit exceeded, a message from an unknown
-- sender is rejected, but once the sender is known (after one acceptance
-- with the limit not exceeded) a later message from it is accepted
-- (expect `(false, true)`).
#eval
  let p := Toy.preSigned
  let mk (snd : State) := (buildSealed Toy.crypto snd (Toy.receiver.ownId Toy.crypto) p.kind
    p.prekeyId p.pk 1 (Toy.contentFor 1) []).2
  let M1 := mk Toy.sender
  let M2 := mk { Toy.sender with sequence := 5 }
  ((receive Toy.crypto (fun _ _ => true) 0 Toy.receiver M1).isSome,
   match receive Toy.crypto (fun _ _ => false) 0 Toy.receiver M1 with
   | some (s', _) => (receive Toy.crypto (fun _ _ => true) 0 s' M2).isSome
   | none => false)
-- Publish → Fetch → Bundle: the relay answers; the Bundle is accepted by the
-- node that sent the Fetch, rejected by a node with no outstanding Fetch, and
-- rejected when replayed (expect `(true, false, false)`).
#eval
  let C := Toy.crypto
  let N := Toy.receiver.ownId C
  let rec_ (p : Prekey) : PrekeyRecord :=
    ⟨p.kind, p.prekeyId, p.notAfter, p.pk, List.replicate 64 0⟩
  let pub : PublishBody := ⟨Toy.receiver.ikPk, rec_ Toy.preSigned, 1, [rec_ Toy.preOneTime]⟩
  let pubMsg := encodeMessage
    ⟨⟨1, .publish, .s01, 0, ((publishCodec .s01).enc pub).length⟩, .publish pub⟩
  let R0 : Relay := ⟨fun s => s == .s01, fun _ _ => RelayEntry.empty⟩
  let f := sendFetch Toy.sender N
  match (relayRun C R0 [(1999999000, pubMsg), (1999999001, f.2)]).2 with
  | [(_, s, _, b)] =>
    let M := bundleMessage s b
    match receive C (fun _ _ => false) 1999999002 f.1 M with
    | some (s1, _) => (true, (receive C (fun _ _ => false) 1999999002 Toy.sender M).isSome, (receive C (fun _ _ => false) 1999999003 s1 M).isSome)
    | none => (false, false, false)
  | _ => (false, false, false)

-- Retirement (toy instance; not proofs).
-- A node that has a peer record for the sender accepts the sender's Revocation
-- and the sender's Rotation. After the Revocation: revoked, and a later Sealed
-- Message from the sender is rejected. After the Rotation: retired, a later
-- Sealed Message from the sender is rejected, the same Rotation again is
-- rejected, and a Rotation to another successor gives revoked. Without any
-- Retirement message the later Sealed Message is accepted.
-- (expect `(some (true, false), some (true, false, false, some true), true)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let p := Toy.preSigned
  let mk (snd : State) (ct : Nat) (content : Bytes) :=
    (buildSealed C snd (Toy.receiver.ownId C) p.kind p.prekeyId p.pk ct content []).2
  let N := Toy.sender.ownId C
  let isRev (o : Option RetStatus) : Bool := match o with | some .revoked => true | _ => false
  let rev := buildRevocation C .s01 [1] Toy.ikS
  let rot (r : Bytes) := buildRotation C .s01 [1] Toy.ikS .s01 r (C.sigKeyGen .s01 r).2
  let later := mk { Toy.sender with sequence := 5 } 1 (Toy.contentFor 1)
  match receive C rl 0 Toy.receiver (mk Toy.sender 1 (Toy.contentFor 1)) with
  | some (s1, _) =>
    let sRev : Option State := (receive C rl 0 s1 rev).map Prod.fst
    let sRot : Option State := (receive C rl 0 s1 (rot [8])).map Prod.fst
    (sRev.map fun (s : State) => (isRev (s.retired N), (receive C rl 0 s later).isSome),
     sRot.map fun (s : State) =>
        ((s.retired N).isSome, (receive C rl 0 s later).isSome,
         (receive C rl 0 s (rot [8])).isSome,
         ((receive C rl 0 s (rot [7])).map Prod.fst).map fun (r : State) => isRev (r.retired N)),
     (receive C rl 0 s1 later).isSome)
  | none => (none, none, false)
-- Rule 2, third case: a Retirement Notice that the retiring node sends as its
-- first message to a node is accepted, and so is the same notice after
-- another accepted message from it (expect `(true, true)`).
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let p := Toy.preSigned
  let mk (snd : State) (ct : Nat) (content : Bytes) :=
    (buildSealed C snd (Toy.receiver.ownId C) p.kind p.prekeyId p.pk ct content []).2
  let rev := buildRevocation C .s01 [1] Toy.ikS
  ((receive C rl 0 Toy.receiver (mk Toy.sender 4 rev)).isSome,
   match receive C rl 0 Toy.receiver (mk Toy.sender 1 (Toy.contentFor 1)) with
   | some (s1, _) => (receive C rl 0 s1 (mk { Toy.sender with sequence := 5 } 4 rev)).isSome
   | none => false)
-- Two honest-format Rotations that conflict: the owner of N
-- (suite 0x01) rotates to a successor of suite 0x02; a holder of the key
-- signs a Rotation to a successor of suite 0x01. A relay that supports both
-- suites has N revoked and answers a Fetch with the two Rotations. A node
-- that supports only suite 0x01 and a node that supports both suites, which
-- receive that answer, both end with N revoked.
-- (expect `(true, 2, true, true, true)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let N := Toy.sender.ownId C
  let isRev (o : Option RetStatus) : Bool := match o with | some .revoked => true | _ => false
  let r1 := buildRotation C .s01 [1] Toy.ikS .s02 [8] (C.sigKeyGen .s02 [8]).2
  let r2 := buildRotation C .s01 [1] Toy.ikS .s01 [7] (C.sigKeyGen .s01 [7]).2
  let R0 : Relay := ⟨fun _ => true, fun _ _ => RelayEntry.empty⟩
  let f := sendFetch Toy.receiver N
  let run := relayRunAll C R0 [(1, r1), (2, r2), (3, f.2)]
  let answer : List Bytes :=
    run.2.flatMap fun x => match x.2.2.2 with | .retirement ms => ms | _ => []
  let node := (runTrace C rl f.1 (answer.map fun M => (4, M))).1
  let both := (runTrace C rl { f.1 with otherSuites := fun _ => true }
    (answer.map fun M => (4, M))).1
  (isRev (run.1.store .s01 N).retStatus, answer.length, isRev (node.retired N),
   (node.retired N).isSome, isRev (both.retired N))
-- A Rotation without a Successor structure: the holder of the key of N (suite 0x01) signs a
-- Rotation to a successor of suite 0x02 whose `successor` field is not a
-- Successor structure, and a complete Rotation to a successor of suite 0x01.
-- Both are valid for every party. A relay that supports only suite 0x01 has
-- N revoked and answers a Fetch with both; a node that supports both suites
-- and receives that answer ends with N revoked too. The relay then rejects
-- the Revocation of the owner: it still stores the two Rotations.
-- (expect `(true, 2, true, true, 2)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let N := Toy.sender.ownId C
  let isRev (o : Option RetStatus) : Bool := match o with | some .revoked => true | _ => false
  let ra := buildRotationWith C .s01 [1] Toy.ikS .s02 (C.sigKeyGen .s02 [8]).2 [0]
  let rb := buildRotation C .s01 [1] Toy.ikS .s01 [7] (C.sigKeyGen .s01 [7]).2
  let rev := buildRevocation C .s01 [1] Toy.ikS
  let R0 : Relay := ⟨fun s => s == .s01, fun _ _ => RelayEntry.empty⟩
  let f := sendFetch Toy.receiver N
  let run := relayRunAll C R0 [(1, ra), (2, rb), (3, f.2)]
  let answer : List Bytes :=
    run.2.flatMap fun x => match x.2.2.2 with | .retirement ms => ms | _ => []
  let both := (runTrace C rl { f.1 with otherSuites := fun _ => true }
    (answer.map fun M => (4, M))).1
  (isRev (run.1.store .s01 N).retStatus, answer.length, isRev (both.retired N),
   (both.retired N).isSome, (((relayStep C 5 run.1 rev).1).store .s01 N).retMsgs.length)
-- A Rotation whose `successor` field was replaced has no check here. Its
-- rejection rests on the signature of the retired key over the hash of
-- `successor` (`T9_rotation_only_as_signed`, under `Unforgeable`), and the
-- toy `verify` accepts every signature of the right length.
-- The successor check: a node that supports only suite 0x01 accepts the
-- honest Rotation to a successor of suite 0x02 and reports the successor as
-- not verified; a node that supports both suites reports it as verified; the
-- first node, once it supports suite 0x02, verifies the successor later from
-- the same copy, which it rejects as a Retirement message (no change of
-- status). (expect `(true, false, true, true, false)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let N := Toy.sender.ownId C
  let honest := buildRotation C .s01 [1] Toy.ikS .s02 [8] (C.sigKeyGen .s02 [8]).2
  let f := sendFetch Toy.receiver N
  let both : State := { f.1 with otherSuites := fun _ => true }
  match receive C rl 4 f.1 honest with
  | some (s1, _) =>
    let later : State := { s1 with otherSuites := fun _ => true }
    (true, successorVerifiedIn C f.1 honest, successorVerifiedIn C both honest,
     (verifyLater C later honest).isSome, (receive C rl 5 later honest).isSome)
  | none => (false, false, false, false, false)
-- A Retirement message about the node's own Node Identifier (rule 2, second
-- case): accepted without any Fetch, and the node then treats its key as
-- exposed. (expect `(true, some true, true)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let own := Toy.receiver.ownId C
  let rev := buildRevocation C .s01 [2] Toy.ikR
  match receive C rl 0 Toy.receiver rev with
  | some (s1, _) => (true, s1.own.map OwnRet.exposed, (s1.retired own).isSome)
  | none => (false, none, false)
-- A node sends a Rotation and then a Revocation of its
-- own key; each is applied to its own state, so its own Node Identifier is
-- rotated, then revoked. When its own Revocation comes back it rejects it and
-- does not treat its key as exposed. It keeps a copy of both.
-- (expect `(true, true, some false, some false, 2)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let own := Toy.receiver.ownId C
  let isRot (o : Option RetStatus) : Bool := match o with | some (.rotated ..) => true | _ => false
  let isRev (o : Option RetStatus) : Bool := match o with | some .revoked => true | _ => false
  let s1 := (nodeStep C rl 10 Toy.receiver (.rotate .s01 [7] (C.sigKeyGen .s01 [7]).2 false)).1
  let r2 := nodeStep C rl 20 s1 .revoke
  match r2.2 with
  | some (.revocation M) =>
    let s3 := (nodeStep C rl 30 r2.1 (.recv M)).1
    (isRot (s1.retired own), isRev (r2.1.retired own), r2.1.own.map OwnRet.exposed,
     s3.own.map OwnRet.exposed, s3.sent.length)
  | _ => (false, false, none, none, 0)
-- The owner and a Rotation that conflicts with its own: a node sends a
-- Rotation of its own key; it can send its copy again; its own Rotation,
-- when it comes back, is rejected; a Rotation to another successor, signed
-- with a copy of its key, is accepted: its own Node Identifier is revoked
-- and the node treats its key as exposed. It then sends its own Rotation
-- again, alone, also after it has deleted its key. A relay that had only
-- the other Rotation and receives the node's own has the identity revoked; a
-- relay that had nothing has it rotated to the successor that the node
-- named. Once the node has sent a Revocation it does not send its Rotation
-- again; nor once it has accepted a Revocation that another party signed.
-- The states after the conflicting Rotation and after the Revocation have
-- the same status of the node's own Node Identifier and the same messages
-- sent (last value).
-- (expect `(true, false, true, some true, true, true, true, false, true, false, true)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let own := Toy.receiver.ownId C
  let isRev (o : Option RetStatus) : Bool := match o with | some .revoked => true | _ => false
  let r1 := nodeStep C rl 10 Toy.receiver (.rotate .s01 [7] (C.sigKeyGen .s01 [7]).2 false)
  let other := buildRotation C .s01 [2] Toy.ikR .s01 [6] (C.sigKeyGen .s01 [6]).2
  let foreignRev := buildRevocation C .s01 [2] Toy.ikR
  match r1.2 with
  | some (.rotation _ nn _ M) =>
    let s2 := (nodeStep C rl 20 r1.1 (.recv other)).1
    let s3 := (nodeStep C rl 21 s2 .deleteKey).1
    let p1 := nodeStep C rl 25 s3 (.resend 0)
    let R0 : Relay := ⟨fun (x : Suite) => x == Suite.s01, fun _ _ => RelayEntry.empty⟩
    let sent : List Bytes := [p1.2].filterMap fun (o : Option NodeOut) =>
      match o with | some (.rotation _ _ _ X) => some X | _ => none
    let relayA := (relayRunAll C R0 ((5, other) :: sent.map fun X => (30, X))).1
    let relayB := (relayRunAll C R0 (sent.map fun X => (30, X))).1
    let toOwn (o : Option RetStatus) : Bool :=
      match o with | some (.rotated _ n _) => n == nn | _ => false
    let s4 := (nodeStep C rl 22 s2 .revoke).1
    let s5 := (nodeStep C rl 20 r1.1 (.recv foreignRev)).1
    ((nodeStep C rl 15 r1.1 (.resend 0)).2.isSome, (receive C rl 15 r1.1 M).isSome,
     isRev (s2.retired own), s2.own.map OwnRet.exposed,
     p1.2.isSome, isRev (relayA.store .s01 own).retStatus,
     toOwn (relayB.store .s01 own).retStatus && nn == nodeId C .s01 (C.sigKeyGen .s01 [7]).2,
     (nodeStep C rl 27 s4 (.resend 0)).2.isSome, s5.acceptedRevocation,
     (nodeStep C rl 28 s5 (.resend 0)).2.isSome,
     isRev (s5.retired own) &&
       s5.sent.map (fun (x : RetClaim × Bytes) => x.2) == s2.sent.map (fun (x : RetClaim × Bytes) => x.2))
  | _ => (false, false, false, none, false, false, false, false, false, false, false)
-- A node that never retired its key accepts a Rotation of its own key that
-- another party signed, and deletes its key without sending a Revocation: it
-- can send nothing (the residual case). A node that has a status "rotated"
-- for a peer and sends a Fetch for the successor accepts the Revocation of
-- the successor; without the Fetch it rejects it.
-- (expect `(some true, false, false, true, false)`)
#eval
  let C := Toy.crypto
  let rl : RateLimit := fun _ _ => false
  let other := buildRotation C .s01 [2] Toy.ikR .s01 [6] (C.sigKeyGen .s01 [6]).2
  let s1 := (nodeStep C rl 10 Toy.receiver (.recv other)).1
  let s2 := (nodeStep C rl 11 s1 .deleteKey).1
  let revSucc := buildRevocation C .s01 [6] (C.sigKeyGen .s01 [6]).2
  let N' := nodeId C .s01 (C.sigKeyGen .s01 [6]).2
  let w := (sendFetch Toy.sender N').1
  (s1.own.map OwnRet.exposed, (nodeStep C rl 12 s2 .revoke).2.isSome,
   (nodeStep C rl 12 s2 (.resend 0)).2.isSome,
   (receive C rl 13 w revSucc).isSome, (receive C rl 13 Toy.sender revSucc).isSome)
-- The relay MAY forget a one-time `prekey_id` after its `not_after`. The
-- `prekey_id`s of the one-time prekeys handed out when the owner publishes
-- the same id again: never forgetting, one Bundle carries it; after
-- forgetting, two Bundles carry the same id (the second after the first
-- record's `not_after`). Third run: a Fetch received in a datagram from an
-- unverified source address is not answered and consumes nothing.
-- (expect `([8], [8, 8], [8])`)
#eval
  let C := Toy.crypto
  let N := Toy.receiver.ownId C
  let rec_ (kind id na : Nat) (seed : UInt8) : PrekeyRecord :=
    ⟨kind, id, na, Toy.pad 1216 [seed], List.replicate 64 0⟩
  let pubMsg (otpNa : Nat) (seed : UInt8) : Bytes :=
    let pub : PublishBody := ⟨Toy.receiver.ikPk, rec_ 1 7 2000000000 3, 1, [rec_ 2 8 otpNa seed]⟩
    encodeMessage ⟨⟨1, .publish, .s01, 0, ((publishCodec .s01).enc pub).length⟩, .publish pub⟩
  let R0 : Relay := ⟨fun s => s == .s01, fun _ _ => RelayEntry.empty⟩
  let f := (sendFetch Toy.sender N).2
  let ids (evs : List RelayEvent) : List Nat :=
    (relayRunE C R0 evs).2.filterMap fun x =>
      match x.2.2.2 with
      | .bundle b => b.oneTimePrekey.map (·.prekeyId)
      | _ => none
  let t := 1999999000
  (ids [.msg .stream t (pubMsg (t + 100) 4), .msg .stream (t + 10) f,
        .msg .stream (t + 210) (pubMsg (t + 900) 5), .msg .stream (t + 220) f],
   ids [.msg .stream t (pubMsg (t + 100) 4), .msg .stream (t + 10) f,
        .forget (t + 200) (fun _ _ _ => true),
        .msg .stream (t + 210) (pubMsg (t + 900) 5), .msg .stream (t + 220) f],
   ids [.msg .stream t (pubMsg (t + 100) 4), .msg (.datagram false) (t + 10) f,
        .msg .stream (t + 20) f])

-- The per-suite checks (two keys of one suite, own Node Identifiers, the
-- step-10 exception, a successor in a suite without identity key) are
-- closed theorems: `Toy.T5_two_keys_nonvacuous`, `Toy.T5_own_ids_nonvacuous`,
-- `Toy.T5_a2_nonvacuous`, `Toy.T5_keyless_successor_nonvacuous`
-- (`Pqsm/Theorems/ToySuite.lean`).
