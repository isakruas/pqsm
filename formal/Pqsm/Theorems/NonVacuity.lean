/-
  T5: non-vacuity. A concrete (insecure, toy) instance of `Crypto` satisfying
  `Crypto.Correct`, and concrete sender/receiver states, for which a message of
  each content type, encrypted to a prekey of each kind, is accepted by the full
  node receive function. This shows that the MUST rules of "Receiving a Sealed
  Message" are jointly satisfiable.
-/
import Pqsm.Theorems.Completeness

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
  refine ⟨rfl, ⟨[1], rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · rcases hp with rfl | rfl
    · exact ⟨[3], rfl, rfl⟩
    · exact ⟨[4], rfl, rfl⟩
  · rcases hp with rfl | rfl <;> rfl
  · rcases hp with rfl | rfl <;> decide
  · rcases hp with rfl | rfl <;> decide
  · rcases hct with rfl | rfl | rfl <;> rfl
  · rcases hct with rfl | rfl | rfl <;> rfl
  · intro h2; subst h2; decide
  · intro r hr; cases hr
  · rw [hS]; decide
  · rw [hS, hR]; decide
  · rcases hct with rfl | rfl | rfl <;> decide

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

end Toy
end Pqsm
