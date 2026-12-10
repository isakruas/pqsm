import Pqsm.Receive

namespace Pqsm

/-- Process a sequence of received (time, byte string) pairs with
    `receiveDetailed`; returns the final state and the list of accepted Sealed
    Messages, in order (accepted Bundles update the state only). -/
def runTrace (C : Crypto) (rl : RateLimit) : State → List (Nat × Bytes) → State × List Accepted
  | s, [] => (s, [])
  | s, (now, M) :: Ms =>
    match receiveDetailed C rl now s M with
    | some (s', .sealed a) => let r := runTrace C rl s' Ms; (r.1, a :: r.2)
    | some (s', .bundle _ _) => runTrace C rl s' Ms
    | none => runTrace C rl s Ms

theorem findPrekey_some {l : List Prekey} {k i : Nat} {p : Prekey}
    (h : findPrekey l k i = some p) : p ∈ l ∧ p.kind = k ∧ p.prekeyId = i := by
  unfold findPrekey at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp⟩

theorem findPrekey_none_of {l : List Prekey} {k i : Nat}
    (h : ∀ p ∈ l, ¬ (p.kind = k ∧ p.prekeyId = i)) : findPrekey l k i = none := by
  unfold findPrekey
  rw [List.find?_eq_none]
  intro p hp
  simpa [Bool.and_eq_true, beq_iff_eq] using h p hp

theorem deleteOneTime_sublist (l : List Prekey) (k i : Nat) :
    (deleteOneTime l k i).Sublist l := by
  unfold deleteOneTime; split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem deleteOneTime_absent (l : List Prekey) (i : Nat) :
    ∀ p ∈ deleteOneTime l 2 i, ¬ (p.kind = 2 ∧ p.prekeyId = i) := by
  intro p hp
  simp [deleteOneTime, List.mem_filter] at hp
  exact fun ⟨h1, h2⟩ => hp.2.elim (· h1) (· h2)

theorem updatePeers_self (peers : Bytes → Option PeerRecord) (S ik : Bytes) (q : Nat) :
    ∃ r, updatePeers peers S ik q S = some r ∧ r.lastSequence = q := by
  simp only [updatePeers]
  cases peers S <;> simp

theorem updatePeers_other (peers : Bytes → Option PeerRecord) (S ik : Bytes) (q : Nat)
    (n : Bytes) (hn : n ≠ S) : updatePeers peers S ik q n = peers n := by
  simp [updatePeers, hn]

end Pqsm
