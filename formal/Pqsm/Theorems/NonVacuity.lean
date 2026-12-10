/-
  T5: non-vacuity. A concrete (insecure, toy) instance of `Crypto` satisfying
  `Crypto.Correct`, and concrete sender/receiver states, for which a message of
  each content type, encrypted to a prekey of each kind, is accepted by the full
  node receive function. This shows that the MUST rules of "Receiving a Sealed
  Message" are jointly satisfiable.
-/
import Pqsm.Theorems.Completeness
import Pqsm.Theorems.Retirement

namespace Pqsm
namespace Toy

/-- Right-pad with zeros / truncate to exactly `n` bytes. -/
def pad (n : Nat) (x : Bytes) : Bytes := (x ++ List.replicate n 0).take n

@[simp] theorem pad_length (n : Nat) (x : Bytes) : (pad n x).length = n := by
  simp [pad]

/-- A toy instance: functionally correct, cryptographically worthless. -/
def crypto : Crypto where
  sha256 x := pad 32 x.reverse
  sigKeyGen s r := (r, pad (Nik s) (0x01 :: r))
  sign s _ _ := List.replicate (Nsig s) 0
  verify s _ _ sig := sig.length == Nsig s
  kemKeyGen s r := (r, pad (Npk s) r)
  validPublicKey s pk := pk.length == Npk s
  setupBaseS s pk _ _ := (pad (Nenc s) pk, pk)
  ctxSeal s _ _ pt := pt ++ List.replicate (Nt s) 0
  openBase s _ _ _ _ ct :=
    if Nt s ≤ ct.length then some (ct.take (ct.length - Nt s)) else none

theorem crypto_correct : crypto.Correct where
  sha256_length x := pad_length _ _
  ik_length s r := pad_length _ _
  sig_length s r m := by simp [crypto]
  verify_sign s r m := by simp [crypto]
  pk_length s r := pad_length _ _
  pk_valid s r := by simp [crypto]
  enc_length s pk info r := pad_length _ _
  seal_length s ctx aad pt := by simp [crypto]
  open_seal s r info rand aad pt := by simp [crypto]

theorem nodeId_s01 (ik : Bytes) (h : ik.length = 32) : nodeId crypto .s01 ik = ik.reverse := by
  simp only [nodeId, crypto, nodeIdInput, pad, List.reverse_append, List.append_assoc]
  rw [List.take_append_of_le_length (by simp [h])]
  exact List.take_of_length_le (by simp [h])

def ikS : Bytes := pad 32 [1, 1]
def ikR : Bytes := pad 32 [1, 2]

/-- Receiver: holds a signed prekey (kind 1, id 7) and a one-time prekey (kind 2, id 8). -/
def preSigned : Prekey := ⟨1, 7, 2000000000, pad 1216 [3], [3]⟩
def preOneTime : Prekey := ⟨2, 8, 2000000000, pad 1216 [4], [4]⟩

def receiver : State :=
  { suite := .s01, ikPk := ikR, ikSk := [2], prekeys := [preSigned, preOneTime],
    sequence := 0, peers := fun _ => none, pendingFetches := [], usedOneTime := [] }

def sender : State :=
  { suite := .s01, ikPk := ikS, ikSk := [1], prekeys := [], sequence := 0,
    peers := fun _ => none, pendingFetches := [], usedOneTime := [] }

def contentFor : Nat → Bytes
  | 2 => List.replicate 41 0       -- Acknowledgment, status 0x00
  | _ => List.replicate 32 7       -- Data (data_id only) / Data Request

theorem setup (p : Prekey) (hp : p = preSigned ∨ p = preOneTime) (ct : Nat)
    (hct : ct = 1 ∨ ct = 2 ∨ ct = 3) :
    HonestSetup crypto sender receiver p ct (contentFor ct) := by
  have hS : sender.ownId crypto = ikS.reverse := nodeId_s01 _ (pad_length 32 _)
  have hR : receiver.ownId crypto = ikR.reverse := nodeId_s01 _ (pad_length 32 _)
  refine ⟨rfl, ⟨[1], rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
  · rcases hp with rfl | rfl
    · exact ⟨[3], rfl, rfl⟩
    · exact ⟨[4], rfl, rfl⟩
  · rcases hp with rfl | rfl <;> rfl
  · rcases hp with rfl | rfl <;> decide
  · rcases hp with rfl | rfl <;> decide
  · rcases hct with rfl | rfl | rfl <;> rfl
  · rcases hct with rfl | rfl | rfl <;> rfl
  · rcases hct with rfl | rfl | rfl <;> rfl
  · intro h2; subst h2; decide
  · intro r hr; cases hr
  · rw [hS]; decide
  · rw [hS, hR]; decide
  · rcases hct with rfl | rfl | rfl <;> decide
  · intro h4; rcases hct with rfl | rfl | rfl <;> cases h4

/-- T5 (non-vacuity): for each content type (Data, Acknowledgment, Data Request)
    and each prekey kind (signed 0x01, one-time 0x02), there is a correct crypto
    instance, a receiver state and a byte string that the receiver accepts (at
    any time `now`), with that content type and that prekey kind. -/
theorem T5_nonvacuous (ct kind now : Nat) (hct : ct = 1 ∨ ct = 2 ∨ ct = 3)
    (hkind : kind = 1 ∨ kind = 2) :
    ∃ (C : Crypto) (rl : RateLimit) (rcv : State) (M : Bytes) (rcv' : State) (a : Accepted),
      C.Correct ∧ receiveDetailed C rl now rcv M = some (rcv', .sealed a) ∧
      a.inner.contentType = ct ∧ a.body.prekeyKind = kind ∧
      receive C rl now rcv M = some (rcv', .delivered a.delivery) := by
  have key : ∀ p : Prekey, (p = preSigned ∨ p = preOneTime) → p.kind = kind →
      ∃ (C : Crypto) (rl : RateLimit) (rcv : State) (M : Bytes) (rcv' : State) (a : Accepted),
      C.Correct ∧ receiveDetailed C rl now rcv M = some (rcv', .sealed a) ∧
      a.inner.contentType = ct ∧ a.body.prekeyKind = kind ∧
      receive C rl now rcv M = some (rcv', .delivered a.delivery) := by
    intro p hp hk
    have h := (receiveDetailed_sealed_iff (now := now)).mpr
      (T4_completeness_detailed crypto crypto_correct [] (fun _ _ => false) now (setup p hp ct hct)
        (Or.inr rfl))
    refine ⟨crypto, fun _ _ => false, receiver, _, _, _, crypto_correct, h, rfl, hk, ?_⟩
    simp only [receive, h, Option.map_some, Event.outcome]
  rcases hkind with rfl | rfl
  · exact key preSigned (Or.inl rfl) rfl
  · exact key preOneTime (Or.inr rfl) rfl

/-- Executable check (not a proof): the six combinations are accepted. -/
def demo : List Bool :=
  [preSigned, preOneTime].flatMap fun p => [1, 2, 3].map fun ct =>
    let M := (buildSealed crypto sender (receiver.ownId crypto) p.kind p.prekeyId p.pk ct
      (contentFor ct) []).2
    (receive crypto (fun _ _ => false) 0 receiver M).isSome

/-! ## T9 is not vacuous -/

/-- The Node Identifier of the toy identity key generated from `[9]`. -/
def retiredId : Bytes := nodeId crypto .s01 (crypto.sigKeyGen .s01 [9]).2

/-- A node that has sent a Fetch for `retiredId`. -/
def watcher : State := { receiver with pendingFetches := [retiredId] }

theorem watcher_concerned : concernedBy crypto watcher none retiredId = true :=
  concernedBy_iff.mpr (Or.inl (by simp [State.concerned, watcher]))

theorem toyId (r : Bytes) (h : ((crypto.sigKeyGen .s01 r).2).length = 32) :
    nodeId crypto .s01 (crypto.sigKeyGen .s01 r).2 = (crypto.sigKeyGen .s01 r).2.reverse :=
  nodeId_s01 _ h

theorem toyId_ne_8_9 : nodeId crypto .s01 (crypto.sigKeyGen .s01 [8]).2
    ≠ nodeId crypto .s01 (crypto.sigKeyGen .s01 [9]).2 := by
  rw [toyId [8] (pad_length 32 _), toyId [9] (pad_length 32 _)]
  decide

theorem toyId_ne_7_9 : nodeId crypto .s01 (crypto.sigKeyGen .s01 [7]).2
    ≠ nodeId crypto .s01 (crypto.sigKeyGen .s01 [9]).2 := by
  rw [toyId [7] (pad_length 32 _), toyId [9] (pad_length 32 _)]
  decide

theorem toyId_ne_7_8 : nodeId crypto .s01 (crypto.sigKeyGen .s01 [7]).2
    ≠ nodeId crypto .s01 (crypto.sigKeyGen .s01 [8]).2 := by
  rw [toyId [7] (pad_length 32 _), toyId [8] (pad_length 32 _)]
  decide

/-- T9 (non-vacuity, Revocation): there is a correct crypto instance, a node
    and a byte string that the node accepts as a Revocation. -/
theorem T9_nonvacuous_revocation (now : Nat) :
    ∃ (C : Crypto) (rl : RateLimit) (rcv : State) (M N : Bytes), C.Correct ∧
      receive C rl now rcv M = some (applyRetirement C now rcv N .revoked, .retirement N .revoked) :=
  ⟨crypto, fun _ _ => false, watcher, _, _, crypto_correct,
    T9_revocation_complete crypto_correct now watcher [9] watcher_concerned
      (by simp [watcher, receiver])⟩

/-- T9 (non-vacuity, Rotation): there is a correct crypto instance, a node and
    a byte string that the node accepts as a Rotation. -/
theorem T9_nonvacuous_rotation (now : Nat) :
    ∃ (C : Crypto) (rl : RateLimit) (rcv : State) (M N : Bytes) (ns : Nat) (nn hh : Bytes),
      C.Correct ∧
      receive C rl now rcv M
        = some (applyRetirement C now rcv N (.rotated ns nn hh),
            .retirement N (.rotated ns nn hh)) :=
  ⟨crypto, fun _ _ => false, watcher, _, _, _, _, _, crypto_correct,
    T9_rotation_complete crypto_correct now watcher [9] .s01 [8]
      (Or.inr toyId_ne_8_9) watcher_concerned (by simp [watcher, receiver])⟩

/-- T9 (non-vacuity, conflict): there is a node that has a Node Identifier
    rotated and accepts a second Rotation for it, which conflicts with the
    first, after which it is revoked. -/
theorem T9_nonvacuous_equivocation (now : Nat) :
    ∃ (C : Crypto) (rl : RateLimit) (rcv : State) (M N : Bytes) (ns : Nat) (nn hh : Bytes),
      C.Correct ∧ rcv.retired N = some (.rotated ns nn hh) ∧
      receive C rl now rcv M = some (applyRetirement C now rcv N .revoked, .retirement N .revoked) := by
  refine ⟨crypto, fun _ _ => false,
    applyRetirement crypto now watcher retiredId
      (.rotated 1 (nodeId crypto .s01 (crypto.sigKeyGen .s01 [8]).2) []),
    buildRotation crypto .s01 (crypto.sigKeyGen .s01 [9]).1 (crypto.sigKeyGen .s01 [9]).2 .s01
      (crypto.sigKeyGen .s01 [7]).1 (crypto.sigKeyGen .s01 [7]).2,
    retiredId, 1, nodeId crypto .s01 (crypto.sigKeyGen .s01 [8]).2, [], crypto_correct,
    by simp [applyRetirement], ?_⟩
  exact T9_second_rotation_complete crypto_correct now _ [9] .s01 [7] 1
    (nodeId crypto .s01 (crypto.sigKeyGen .s01 [8]).2) [] (Or.inr toyId_ne_7_9)
    (by simp [applyRetirement, retiredId, watcher, receiver]) (fun h => toyId_ne_7_8 h.2.1)

end Toy
end Pqsm
