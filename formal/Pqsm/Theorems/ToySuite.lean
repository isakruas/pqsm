/-
  T5 for the per-suite model: closed theorems on the toy instance
  (`Toy.crypto`, which satisfies `Crypto.Correct`), proved by `decide`
  (evaluation by the kernel, no compiled code). They replace the `#eval`
  checks of round seven: two identity keys of one suite, the node's own Node
  Identifiers, the A2 scenario, and a successor in a suite without identity
  key.
-/
import Pqsm.Theorems.NonVacuity
import Pqsm.Theorems.SuiteNode

namespace Pqsm
namespace Toy

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def rl0 : RateLimit := fun _ _ => false

def isRev (o : Option RetStatus) : Bool := match o with | some .revoked => true | _ => false

/-- A second signed prekey, for the second identity key. -/
def pre2 : Prekey := ⟨1, 9, 2000000000, pad 1216 [6], [6]⟩

/-- Two identity keys of suite 0x01: `key1` (that of `receiver`) and `key2`. -/
def key1 : KeyState := { ikPk := ikR, ikSk := [2], prekeys := [preSigned, preOneTime] }
def key2 : KeyState := { ikPk := (crypto.sigKeyGen .s01 [5]).2, ikSk := [5], prekeys := [pre2] }
def twoKeys : SuiteNode := { suite := .s01, keys := [key1, key2] }

/-- A Data message from `sender` (with `sequence` q+1) to key `k`, encrypted
    to its prekey `p`. -/
def dataTo (q : Nat) (k : KeyState) (p : Prekey) : Bytes :=
  (buildSealed crypto { sender with sequence := q } (nodeId crypto .s01 k.ikPk) p.kind p.prekeyId
    p.pk 1 (contentFor 1) []).2

def senderRev : Bytes := buildRevocation crypto .s01 [1] ikS

/-- Run: Data to key 2 only, then the sender's Revocation; then the results
    of later Data messages. -/
def twoKeysCheck : Option (Bool × Bool × Bool × Bool) :=
  match twoKeys.recv crypto rl0 0 (dataTo 0 key2 pre2) with
  | some (n1, _) =>
    match n1.recv crypto rl0 0 senderRev with
    | some (n2, _) =>
      some (isRev (n2.retired (sender.ownId crypto)),
        (n2.recv crypto rl0 0 (dataTo 5 key1 preSigned)).isSome,
        (n2.recv crypto rl0 0 (dataTo 5 key2 pre2)).isSome,
        (n1.recv crypto rl0 0 (dataTo 5 key1 preSigned)).isSome)
    | none => none
  | none => none

/-- T5 (two identity keys of one suite; rule 2 "a peer record for `N` in the
    peer table of one of its identity keys of that suite"; the shared table).
    The sender writes to key 2 only; its Revocation is accepted with the state
    of the suite, the sender is revoked, and a later Data message is rejected
    at key 1 and at key 2 (before the Revocation, key 1 accepts it). -/
theorem T5_two_keys_nonvacuous : twoKeysCheck = some (true, false, false, true) := by decide

/-- The node rotates key 1 itself, then receives a conflicting Rotation of
    key 1 signed by another holder of its private key. -/
def ownIdCheck : Option (Bool × Bool × Option Bool × Option Bool × Bool) :=
  let N1 := nodeId crypto .s01 ikR
  let r := twoKeys.step crypto rl0 0 (.key 0 (.rotate .s01 [8] (crypto.sigKeyGen .s01 [8]).2 false))
  let own : Bytes := match r.2 with | some (.rotation _ _ _ M) => M | _ => []
  let foreign := buildRotation crypto .s01 [2] ikR .s01 [7] (crypto.sigKeyGen .s01 [7]).2
  match r.1.recv crypto rl0 1 foreign with
  | some (n2, _) =>
    some ((r.1.retired N1).isSome, isRev (n2.retired N1),
      (n2.keys[0]?.bind (·.own)).map (fun (o : OwnRet) => o.exposed),
      (n2.keys[1]?.bind (·.own)).map (fun (o : OwnRet) => o.exposed),
      (n2.recv crypto rl0 2 own).isSome)
  | none => none

/-- T5 (own Node Identifiers, two keys): the node's own Rotation of key 1 is
    applied to the shared table; a conflicting Rotation that it did not send
    is accepted, revokes key 1, marks key 1 (and not key 2) exposed; the
    node's own Rotation is then rejected (not news). -/
theorem T5_own_ids_nonvacuous :
    ownIdCheck = some (true, true, some true, none, false) := by decide

def mkNotice (q ct : Nat) (content : Bytes) : Bytes :=
  (buildSealed crypto { sender with sequence := q } (receiver.ownId crypto) preSigned.kind
    preSigned.prekeyId preSigned.pk ct content []).2

/-- The A2 scenario: `A` (`sender`) rotated at the peer by a Rotation that
    another holder of A's key signed; the owner's `R1` in a Retirement Notice
    signed with `A`. -/
def a2Check : Option (Bool × Bool × Bool × Bool × Bool) :=
  let A := sender.ownId crypto
  let byE := buildRotation crypto .s01 [1] ikS .s01 [7] (crypto.sigKeyGen .s01 [7]).2
  let R1 := buildRotation crypto .s01 [1] ikS .s01 [8] (crypto.sigKeyGen .s01 [8]).2
  let other := buildRevocation crypto .s01 [9] (crypto.sigKeyGen .s01 [9]).2
  match receive crypto rl0 0 receiver (mkNotice 0 1 (contentFor 1)) with
  | some (s1, _) =>
    match receive crypto rl0 0 s1 byE with
    | some (s2, _) =>
      match receive crypto rl0 0 s2 (mkNotice 5 4 R1) with
      | some (s3, _) =>
        some ((s1.retired A).isNone, (s2.retired A).isSome, isRev (s3.retired A),
          (receive crypto rl0 0 s2 (mkNotice 5 1 (contentFor 1))).isSome,
          (receive crypto rl0 0 s2 (mkNotice 5 4 other)).isSome)
      | none => none
    | none => none
  | none => none

/-- T5 (A2, step-10 exception): the peer accepts the owner's Rotation in a
    notice signed with the retired key and has `A` revoked; a Data message
    from `A` and a notice from `A` for another node are rejected. -/
theorem T5_a2_nonvacuous : a2Check = some (true, true, true, false, false) := by decide

/-- A node with an identity key of suite 0x01, supporting suite 0x02 without
    an identity key of it, with a Fetch outstanding there for a successor `S`
    of suite 0x02, and the same node not supporting 0x02. -/
def succS : Bytes := nodeId crypto .s02 (crypto.sigKeyGen .s02 [8]).2
def succRev : Bytes := buildRevocation crypto .s02 [8] (crypto.sigKeyGen .s02 [8]).2
def suite1 : SuiteNode := { suite := .s01, otherSuites := fun _ => true, keys := [key1] }
def keyless2 : SuiteNode := { suite := .s02, pendingFetches := [succS] }
def withKeyless : PNode := ⟨fun X => if X = .s01 then some suite1 else some keyless2⟩
def without2 : PNode := ⟨fun X => if X = .s01 then some suite1 else none⟩

def keylessCheck : Bool × Option Bool × Option Bool × Bool :=
  ((without2.recv crypto rl0 0 succRev).isSome,
   (withKeyless.recv crypto rl0 0 succRev).map fun r => isRev ((r.1.suites .s02).bind (·.retired succS)),
   (withKeyless.recv crypto rl0 0 succRev).map fun r => ((r.1.suites .s02).map (·.keys.isEmpty)).getD false,
   (keyless2.recv crypto rl0 0 (dataTo 0 key1 preSigned)).isSome)

/-- T5 (a successor in a suite without identity key; spec "Node State" and
    `T9_keyless_suite_learns`): the node that supports suite 0x02 without an
    identity key of it accepts the Revocation of the successor and records it
    in the state of suite 0x02, which still has no key; a node that does not
    support 0x02 rejects it; the keyless state accepts no Sealed Message. -/
theorem T5_keyless_successor_nonvacuous : keylessCheck = (false, some true, some true, false) := by
  decide

end Toy
end Pqsm
