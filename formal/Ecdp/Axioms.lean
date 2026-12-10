/- Axiom audit of the main theorems (output is printed during `lake build`). -/
import Ecdp.Theorems.Parsing
import Ecdp.Theorems.StateProps
import Ecdp.Theorems.Completeness
import Ecdp.Theorems.NonVacuity
import Ecdp.Theorems.Auth
import Ecdp.Theorems.Prekeys
import Ecdp.Theorems.Sender

open Ecdp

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
-- T2
#print axioms T2_reject_unchanged
#print axioms T2_accept_frame
#print axioms T2_bundle_frame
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
