/-
  T10: the honest node as an actor (`Pqsm/Owner.lean`): the owner side of
  retirement (spec "Retiring One's Own Identity Key"), held Bundles and
  sending (spec "Sending a Sealed Message", "Processing a Retirement Message"),
  sequence numbers and prekey identifiers. No cryptographic hypothesis.
-/
import Pqsm.Owner
import Pqsm.Theorems.Sender
import Pqsm.Theorems.Retirement

namespace Pqsm

variable {C : Crypto} {rl : RateLimit}

/-! ## What is kept of the node's own retirement -/

/-- From `a` to `b`, the node's own retirement is kept: if the key was retired
    it still is, since the same time, with the same successor (or none), and
    what was deleted, exposed or revoked still is. -/
def OwnKeeps (a b : Option OwnRet) : Prop :=
  ∀ o, a = some o → ∃ o', b = some o' ∧ o'.since = o.since ∧ o'.successor = o.successor ∧
    (o.keyDeleted = true → o'.keyDeleted = true) ∧ (o.exposed = true → o'.exposed = true) ∧
    (o.sentRevocation = true → o'.sentRevocation = true)

theorem OwnKeeps.refl (a : Option OwnRet) : OwnKeeps a a :=
  fun o h => ⟨o, h, rfl, rfl, id, id, id⟩

theorem OwnKeeps.trans {a b c : Option OwnRet} (h1 : OwnKeeps a b) (h2 : OwnKeeps b c) :
    OwnKeeps a c := by
  intro o ho
  obtain ⟨o1, h1', e1, s1, k1, x1, r1⟩ := h1 o ho
  obtain ⟨o2, h2', e2, s2, k2, x2, r2⟩ := h2 o1 h1'
  exact ⟨o2, h2', e2.trans e1, s2.trans s1, fun h => k2 (k1 h),
    fun h => x2 (x1 h), fun h => r2 (r1 h)⟩

theorem OwnKeeps.ne_none {a b : Option OwnRet} (h : OwnKeeps a b) (ha : a ≠ none) : b ≠ none := by
  cases ha' : a with
  | none => exact absurd ha' ha
  | some o =>
    obtain ⟨o', ho', -⟩ := h o ha'
    rw [ho']; simp

theorem ownExposed_keeps (now : Nat) (a : Option OwnRet) :
    OwnKeeps a (some (ownExposed now a)) := by
  intro o ho
  subst ho
  exact ⟨_, rfl, rfl, rfl, id, fun _ => rfl, id⟩

/-! ## What a received message leaves unchanged -/

theorem recv_facts {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) :
    s'.suite = s.suite ∧ s'.ikPk = s.ikPk ∧ s'.sequence = s.sequence ∧
    s'.nextPrekeyId = s.nextPrekeyId ∧ s'.usedOneTime = s.usedOneTime ∧
    s'.replaced = s.replaced ∧ OwnKeeps s.own s'.own ∧
    ((∀ x ∈ s.bundles, s.retired x.1 = none) → ∀ x ∈ s'.bundles, s'.retired x.1 = none) ∧
    (s'.own = s.own ∨ s'.own = some (ownExposed now s.own)) ∧
    (∀ N, s'.retired N = some .revoked → N ∈ s'.pendingFetches →
      s.retired N = some .revoked ∧ N ∈ s.pendingFetches) := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hr⟩
  · obtain ⟨-, rfl⟩ := receive_iff.mp hs
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · rw [acceptState_own]
      split
      · split
        · exact ownExposed_keeps _ _
        · exact OwnKeeps.refl _
      · exact OwnKeeps.refl _
    · intro hI x hx
      rw [acceptState_bundles] at hx
      rw [acceptState_retired]
      cases hr : a.retirement with
      | none => rw [hr] at hx; exact hI x hx
      | some p =>
        obtain ⟨N, st⟩ := p
        rw [hr] at hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        have : x.1 ≠ N := by simpa using hx2
        simp only [this, ↓reduceIte]
        exact hI x hx1
    · rw [acceptState_own]
      split
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inl rfl
    · intro N' h1 h2
      rw [acceptState_retired] at h1
      rw [acceptState_pendingFetches] at h2
      cases hr : a.retirement with
      | none => rw [hr] at h1 h2; exact ⟨h1, h2⟩
      | some p =>
        obtain ⟨N, st⟩ := p
        rw [hr] at h1 h2
        obtain ⟨h3, h4⟩ := List.mem_filter.mp h2
        have : N' ≠ N := by simpa using h4
        simp only [this, ↓reduceIte] at h1
        exact ⟨h1, h3⟩
  · obtain ⟨rfl, -, -, hN⟩ := processBundle_some hb
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, OwnKeeps.refl _, ?_, Or.inl rfl,
      fun N' h1 h2 => ⟨h1, List.mem_of_mem_erase h2⟩⟩
    intro hI x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hI x hx
    · exact hN
  · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [applyRetirement]
      split
      · exact ownExposed_keeps _ _
      · exact OwnKeeps.refl _
    · intro hI x hx
      simp only [applyRetirement] at hx ⊢
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      have : x.1 ≠ N := by simpa using hx2
      simp only [this, ↓reduceIte]
      exact hI x hx1
    · simp only [applyRetirement]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro N' h1 h2
      simp only [applyRetirement] at h1 h2
      obtain ⟨h3, h4⟩ := List.mem_filter.mp h2
      have : N' ≠ N := by simpa using h4
      simp only [this, ↓reduceIte] at h1
      exact ⟨h1, h3⟩

theorem recv_retired_mono {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) (N : Bytes) (hN : s.retired N ≠ none) :
    s'.retired N ≠ none := by
  have := (T9_status_monotone_step (C := C) (rl := rl) now s M N).1 hN
  simpa only [stepState, h] using this

/-! ## The deletions that are due -/

theorem housekeep_own (now : Nat) (s : State) : OwnKeeps s.own (housekeep now s).own := by
  intro o ho
  simp only [housekeep, ho, Option.map_some]
  split
  · exact ⟨_, rfl, rfl, rfl, fun _ => rfl, id, id⟩
  · exact ⟨o, rfl, rfl, rfl, id, id, id⟩

theorem housekeep_own_none (now : Nat) (s : State) :
    (housekeep now s).own = none ↔ s.own = none := by
  simp [housekeep]

theorem liveOtp_spec (now : Nat) (b : BundleBody) :
    (liveOtp now b).signedPrekey = b.signedPrekey ∧
    ∀ o, (liveOtp now b).oneTimePrekey = some o → now < o.notAfter := by
  unfold liveOtp
  cases h : b.oneTimePrekey with
  | none => exact ⟨rfl, fun o ho => by rw [h] at ho; cases ho⟩
  | some o' =>
    simp only
    split
    · rename_i hl
      exact ⟨rfl, fun o ho => by rw [h] at ho; cases ho; exact hl⟩
    · exact ⟨rfl, fun o ho => by simp [stripOtp] at ho⟩

theorem pruneBundle_some {now : Nat} {x y : Bytes × BundleBody} (h : pruneBundle now x = some y) :
    y.1 = x.1 ∧ y.2.signedPrekey.kind = 1 ∧ ∀ o, y.2.oneTimePrekey = some o → now < o.notAfter := by
  unfold pruneBundle at h
  split at h
  · rename_i hk
    cases h
    obtain ⟨h1, h2⟩ := liveOtp_spec now x.2
    exact ⟨rfl, by rw [h1]; exact hk.1, h2⟩
  · cases h

theorem pruneBundle_fresh {now : Nat} {x y : Bytes × BundleBody} (h : pruneBundle now x = some y) :
    now < y.2.signedPrekey.notAfter := by
  unfold pruneBundle at h
  split at h
  · rename_i hk
    cases h
    rw [(liveOtp_spec now x.2).1]
    exact hk.2
  · cases h

theorem housekeep_bundles {now : Nat} {s : State} {y : Bytes × BundleBody}
    (hy : y ∈ (housekeep now s).bundles) :
    (∃ x ∈ s.bundles, y.1 = x.1) ∧ y.2.signedPrekey.kind = 1 ∧
    ∀ o, y.2.oneTimePrekey = some o → now < o.notAfter := by
  simp only [housekeep, List.mem_filterMap] at hy
  obtain ⟨x, hx, hp⟩ := hy
  obtain ⟨h1, h2, h3⟩ := pruneBundle_some hp
  exact ⟨⟨x, hx, h1⟩, h2, h3⟩

theorem housekeep_hasKey_deadline {now : Nat} {s : State} {o : OwnRet} (ho : s.own = some o)
    (hd : o.since + thirtyDays ≤ now) : (housekeep now s).hasKey = false := by
  simp [housekeep, State.hasKey, ho, hd]

theorem housekeep_hasKey {now : Nat} {s : State} (h : s.hasKey = false) :
    (housekeep now s).hasKey = false := by
  unfold State.hasKey at h ⊢
  cases ho : s.own with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h
    simp only [housekeep, ho, Option.map_some]
    split
    · rfl
    · exact h

/-! ## Applying one's own Retirement messages -/

theorem recordOwn_cases (C : Crypto) (s : State) (c : RetClaim) :
    (nextStatus c (s.retired (s.ownId C)) = none ∧ recordOwn C s c = s) ∨
    ∃ st, nextStatus c (s.retired (s.ownId C)) = some st ∧
      recordOwn C s c =
        { s with retired := fun n => if n = s.ownId C then some st else s.retired n
                 pendingFetches := s.pendingFetches.filter (fun n => n != s.ownId C)
                 bundles := s.bundles.filter (fun x => x.1 != s.ownId C) } := by
  unfold recordOwn
  split
  · rename_i st hst
    exact Or.inr ⟨st, hst, rfl⟩
  · rename_i hst
    exact Or.inl ⟨hst, rfl⟩

theorem recordOwn_frame (C : Crypto) (s : State) (c : RetClaim) :
    (recordOwn C s c).suite = s.suite ∧ (recordOwn C s c).ikPk = s.ikPk ∧
    (recordOwn C s c).sequence = s.sequence ∧ (recordOwn C s c).nextPrekeyId = s.nextPrekeyId ∧
    (recordOwn C s c).usedOneTime = s.usedOneTime ∧ (recordOwn C s c).own = s.own ∧
    (recordOwn C s c).sent = s.sent := by
  rcases recordOwn_cases C s c with ⟨-, h⟩ | ⟨st, -, h⟩ <;> rw [h] <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recordOwn_held (C : Crypto) (s : State) (c : RetClaim)
    (hI : ∀ x ∈ s.bundles, s.retired x.1 = none) :
    ∀ x ∈ (recordOwn C s c).bundles, (recordOwn C s c).retired x.1 = none := by
  rcases recordOwn_cases C s c with ⟨-, h⟩ | ⟨st, -, h⟩ <;> rw [h]
  · exact hI
  · intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    have : x.1 ≠ s.ownId C := by simpa using hx2
    simp only [this, ↓reduceIte]
    exact hI x hx1

theorem recordOwn_retired (C : Crypto) (s : State) (c : RetClaim) (N : Bytes)
    (hN : s.retired N ≠ none) : (recordOwn C s c).retired N ≠ none := by
  rcases recordOwn_cases C s c with ⟨-, h⟩ | ⟨st, -, h⟩ <;> rw [h]
  · exact hN
  · simp only
    split
    · simp
    · exact hN

/-- After `recordOwn`, no Fetch is outstanding for a revoked Node Identifier,
    if that held before. -/
theorem recordOwn_fetch (C : Crypto) (s : State) (c : RetClaim)
    (hI : ∀ N, s.retired N = some .revoked → N ∉ s.pendingFetches) :
    ∀ N, (recordOwn C s c).retired N = some .revoked → N ∉ (recordOwn C s c).pendingFetches := by
  rcases recordOwn_cases C s c with ⟨-, h⟩ | ⟨st, -, h⟩ <;> rw [h]
  · exact hI
  · intro N h1 h2
    obtain ⟨h3, h4⟩ := List.mem_filter.mp h2
    have : N ≠ s.ownId C := by simpa using h4
    simp only [this, ↓reduceIte] at h1
    exact hI N h1 h3

/-! ## One operation -/

/-- When a node whose own retirement is `o` may send a Rotation with claim
    `c` ("MUST NOT send a Rotation for that key other than the first Rotation
    that it sent for it, and MUST NOT send that one after it has sent or
    accepted a Revocation for the key"): it has sent no Revocation, it has
    accepted none, and the Rotation is the first one that it sent. Whether
    the node treats its key as exposed makes no difference. -/
def RotAllowed (s : State) (o : OwnRet) (c : Nat × Bytes × Bytes) : Prop :=
  o.sentRevocation = false ∧ s.acceptedRevocation = false ∧ o.successor = some c

/-- When a node may send, in a Retirement Notice, the Retirement message `M`
    for its own Node Identifier, with claim `cl`: a Revocation that it sent,
    or that it accepted; or a Rotation that it sent and that is allowed. -/
def CopyAllowed (s : State) (cl : RetClaim) (M : Bytes) : Prop :=
  ∃ o, s.own = some o ∧
    match cl with
    | .revoke =>
      ((RetClaim.revoke, M) ∈ s.sent ∧ o.sentRevocation = true) ∨ (RetClaim.revoke, M) ∈ s.accepted
    | .rotate ns nn h => (RetClaim.rotate ns nn h, M) ∈ s.sent ∧ RotAllowed s o (ns, nn, h)

/-! ### Lists of Retirement messages -/

theorem hasRevocation_append (l l' : List (RetClaim × Bytes)) :
    hasRevocation (l ++ l') = (hasRevocation l || hasRevocation l') := by
  induction l with
  | nil => simp [hasRevocation]
  | cons p l ih =>
    obtain ⟨c, M⟩ := p
    cases c with
    | revoke => simp [hasRevocation]
    | rotate ns nn h => simpa [hasRevocation] using ih

theorem hasRevocation_iff {l : List (RetClaim × Bytes)} :
    hasRevocation l = true ↔ ∃ M, (RetClaim.revoke, M) ∈ l := by
  induction l with
  | nil => simp [hasRevocation]
  | cons p l ih =>
    obtain ⟨c, M⟩ := p
    cases c with
    | revoke => simp [hasRevocation]
    | rotate ns nn h => simp [hasRevocation, ih]

theorem firstRotation_append_revoke (l : List (RetClaim × Bytes)) (M : Bytes) :
    firstRotation (l ++ [(.revoke, M)]) = firstRotation l := by
  induction l with
  | nil => simp [firstRotation]
  | cons p l ih =>
    obtain ⟨c, M'⟩ := p
    cases c with
    | revoke => simpa [firstRotation] using ih
    | rotate ns nn h => simp [firstRotation]

/-- What an operation produced, in terms of the state `s` in which it was done
    and the state `s'` after it. -/
def OutFacts (C : Crypto) (now : Nat) (s s' : State) : Option NodeOut → Prop
  | some (.sealed N ct c b r q _) =>
    (N, b) ∈ s.bundles ∧ r = selectPrekey s N b ∧
    s'.usedOneTime = (sendFromBundle C s N b ct c []).1.usedOneTime ∧
    q = s.sequence + 1 ∧ s'.sequence = q ∧ q < 18446744073709551616 ∧
    s.retired N = none ∧ s.hasKey = true ∧ (s.own ≠ none → ct = 4 ∧ ownNotice C s c = true) ∧
    (ct = 4 → ∀ cl, parseRetirement C (fun _ => true) s.suite c = some (s.ownId C, cl) →
      CopyAllowed s cl c)
  | some .forgot => s'.usedOneTime = (forgetExpired s now).usedOneTime
  | some (.prekey _ id) =>
    s'.usedOneTime = s.usedOneTime ∧ id = s.nextPrekeyId ∧ s'.nextPrekeyId = id + 1 ∧
    id < 4294967296 ∧ s.own = none
  | some (.publish _) => s'.usedOneTime = s.usedOneTime ∧ s.own = none
  | some (.rotation ns nn h M) =>
    s'.usedOneTime = s.usedOneTime ∧
    (s.own = none ∨ (RetClaim.rotate ns nn h, M) ∈ s.sent) ∧
    (∃ o', s'.own = some o' ∧ (s.own = none →
      o'.successor = some (ns, nn, h) ∧ o'.sentRevocation = false ∧ o'.exposed = false)) ∧
    (∀ o, s.own = some o → RotAllowed s o (ns, nn, h))
  | some (.revocation M) =>
    s'.usedOneTime = s.usedOneTime ∧ (∃ o', s'.own = some o' ∧ o'.sentRevocation = true) ∧
    (s.hasKey = true ∨ s.presigned = some M ∨ (RetClaim.revoke, M) ∈ s.sent)
  | some (.successorSig _ _ _) => s'.usedOneTime = s.usedOneTime ∧ s.own = none
  | _ => s'.usedOneTime = s.usedOneTime

/-- What every operation respects. -/
structure OpFacts (C : Crypto) (now : Nat) (op : NodeOp) (s s' : State) (out : Option NodeOut) :
    Prop where
  suite : s'.suite = s.suite
  ikPk : s'.ikPk = s.ikPk
  seq_le : s.sequence ≤ s'.sequence
  pid_le : s.nextPrekeyId ≤ s'.nextPrekeyId
  own : OwnKeeps s.own s'.own
  held : (∀ x ∈ s.bundles, s.retired x.1 = none) → ∀ x ∈ s'.bundles, s'.retired x.1 = none
  retired : ∀ N, s.retired N ≠ none → s'.retired N ≠ none
  fetch : (∀ N, s.retired N = some .revoked → N ∉ s.pendingFetches) →
    ∀ N, s'.retired N = some .revoked → N ∉ s'.pendingFetches
  out : OutFacts C now s s' out

theorem OpFacts.refused (C : Crypto) (now : Nat) (op : NodeOp) (s : State) :
    OpFacts C now op s s none :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
    fun h => h, rfl⟩

theorem mayInner_spec {s : State} {ct : Nat} {c : Bytes} (h : mayInner C s ct c = true) :
    s.own ≠ none → ct = 4 ∧ ownNotice C s c = true := by
  unfold mayInner at h
  split at h
  · rename_i N cl hp
    split at h
    · rename_i hc
      intro _
      refine ⟨hc.1, ?_⟩
      unfold ownNotice
      rw [hp]
      simp [hc.2]
    · intro hn
      exact absurd (Option.isNone_iff_eq_none.mp h) hn
  · intro hn
    exact absurd (Option.isNone_iff_eq_none.mp h) hn

theorem mayRotate_spec {s : State} {be : Bool} (h : mayRotate s be = true) :
    be = false ∧ s.own = none := by
  simp only [mayRotate, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  exact h

theorem mayResendRotation_spec {s : State} {ns : Nat} {nn hh : Bytes}
    (h : mayResendRotation s ns nn hh = true) :
    ∃ o, s.own = some o ∧ o.successor = some (ns, nn, hh) ∧ RotAllowed s o (ns, nn, hh) := by
  unfold mayResendRotation at h
  split at h
  · rename_i o ho
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨o, ho, h.2, h.1.1, h.1.2, h.2⟩
  · cases h

theorem mayCopy_spec {s : State} {cl : RetClaim} {M : Bytes} (h : mayCopy s cl M = true) :
    CopyAllowed s cl M := by
  unfold mayCopy at h
  split at h
  · rename_i o ho
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨o, ho, h⟩
  · rename_i ns nn hh o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨o', ho', -, hA⟩ := mayResendRotation_spec h.2
    exact ⟨o', ho', h.1, hA⟩
  · cases h

theorem mayInner_copy {s : State} {ct : Nat} {c : Bytes} {cl : RetClaim}
    (h : mayInner C s ct c = true) (h4 : ct = 4)
    (hp : parseRetirement C (fun _ => true) s.suite c = some (s.ownId C, cl)) :
    CopyAllowed s cl c := by
  unfold mayInner at h
  rw [hp] at h
  simp only at h
  split at h
  · exact mayCopy_spec h
  · rename_i hn
    exact absurd ⟨h4, trivial⟩ hn

theorem nodeOp_facts (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    OpFacts C now op s (nodeOp C rl now s op).1 (nodeOp C rl now s op).2 := by
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e h
      obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, -, h10⟩ := recv_facts h
      have h9 : ∀ N, s.retired N ≠ none → s'.retired N ≠ none := recv_retired_mono h
      exact ⟨h1, h2, Nat.le_of_eq h3.symm, Nat.le_of_eq h4.symm, h7, h8, h9,
        fun hI N hr hm => hI N (h10 N hr hm).1 (h10 N hr hm).2, h5⟩
    · exact OpFacts.refused ..
  | fetch N =>
    simp only [nodeOp]
    split
    · exact OpFacts.refused ..
    · rename_i hN
      refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
        ?_, rfl⟩
      intro hI N' hr hm
      simp only [sendFetch, List.mem_cons] at hr hm
      rcases hm with rfl | hm
      · exact hN hr
      · exact hI N' hr hm
  | dropFetch N =>
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
      fun hI N' hr hm => hI N' hr (List.mem_of_mem_erase hm), rfl⟩
  | discard N =>
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _,
      fun h x hx => h x (List.mem_filter.mp hx).1, fun _ h => h, fun h => h, rfl⟩
  | forgetUsed =>
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
      fun h => h, rfl⟩
  | genSigned rand na =>
    simp only [nodeOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_succ _, OwnKeeps.refl _, fun h => h, fun _ h => h,
        fun h => h, ⟨rfl, rfl, rfl, hc.1.1.2, hc.1.1.1⟩⟩
    · exact OpFacts.refused ..
  | genOneTime rand na =>
    simp only [nodeOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_succ _, OwnKeeps.refl _, fun h => h, fun _ h => h,
        fun h => h, ⟨rfl, rfl, rfl, hc.1.1.2, hc.1.1.1⟩⟩
    · exact OpFacts.refused ..
  | publish ids =>
    simp only [nodeOp]
    split
    · rename_i sp ho _
      split
      · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
          fun h => h, ⟨rfl, ho⟩⟩
      · exact OpFacts.refused ..
    · exact OpFacts.refused ..
  | send N ct content rand =>
    simp only [nodeOp]
    split
    · rename_i x hx
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
        obtain ⟨⟨⟨hk, hm⟩, hr⟩, hq⟩ := hc
        have hxm : x ∈ s.bundles := List.mem_of_find?_eq_some hx
        have hxN : x.1 = N := by simpa using List.find?_some hx
        refine ⟨rfl, rfl, Nat.le_succ _, Nat.le_refl _, OwnKeeps.refl _, ?_, fun _ h => h,
          fun h => h, ?_⟩
        · intro hI y hy
          simp only at hy
          split at hy
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            have : (if (z.1 == N) = true then (z.1, stripUsed (selectPrekey s N x.2) z.2) else z).1
                = z.1 := by split <;> rfl
            rw [this]
            exact hI z hz
          · exact hI y hy
        · refine ⟨?_, rfl, rfl, rfl, rfl, hq, hr, hk, mayInner_spec hm,
            fun h4 cl hp => mayInner_copy hm h4 hp⟩
          rw [← hxN]
          exact hxm
      · exact OpFacts.refused ..
    · exact OpFacts.refused ..
  | presign =>
    simp only [nodeOp]
    split
    · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
        fun h => h, rfl⟩
    · exact OpFacts.refused ..
  | revoke =>
    simp only [nodeOp]
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := recordOwn_frame C s .revoke
    split
    · rename_i M hM
      refine ⟨f1, f2, Nat.le_of_eq f3.symm, Nat.le_of_eq f4.symm, ?_, recordOwn_held C s _,
        recordOwn_retired C s _, recordOwn_fetch C s _, ⟨f5, ?_, ?_⟩⟩
      · intro o ho
        simp only [ho]
        exact ⟨_, rfl, rfl, rfl, id, id, fun _ => rfl⟩
      · cases ho : s.own with
        | none => exact ⟨_, rfl, rfl⟩
        | some o => exact ⟨_, rfl, rfl⟩
      · cases hp : s.presigned with
        | some M' => rw [hp] at hM; exact Or.inr (Or.inl hM)
        | none =>
          rw [hp] at hM
          simp only at hM
          split at hM
          · rename_i hk; exact Or.inl hk
          · cases hM
    · exact OpFacts.refused ..
  | rotate ns newSk newPk be =>
    simp only [nodeOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨-, hs⟩ := mayRotate_spec hc.1
      obtain ⟨f1, f2, f3, f4, f5, -⟩ := recordOwn_frame C s
        (.rotate ns.toByte (nodeId C ns newPk) (C.sha256 (newPk ++
          signSuccessor C s.suite (s.ownId C) ns newSk (nodeId C ns newPk))))
      refine ⟨f1, f2, Nat.le_of_eq f3.symm, Nat.le_of_eq f4.symm, ?_, recordOwn_held C s _,
        recordOwn_retired C s _, recordOwn_fetch C s _,
        ⟨f5, Or.inl hs, ⟨_, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, ?_⟩⟩
      · intro o ho
        rw [hs] at ho; cases ho
      · intro o ho
        rw [hs] at ho; cases ho
    · exact OpFacts.refused ..
  | resend i =>
    simp only [nodeOp]
    split
    · rename_i M hM
      have hmem : (RetClaim.revoke, M) ∈ s.sent := List.mem_of_getElem? hM
      obtain ⟨f1, f2, f3, f4, f5, -⟩ := recordOwn_frame C s .revoke
      refine ⟨f1, f2, Nat.le_of_eq f3.symm, Nat.le_of_eq f4.symm, ?_, recordOwn_held C s _,
        recordOwn_retired C s _, recordOwn_fetch C s _, ⟨f5, ?_, Or.inr (Or.inr hmem)⟩⟩
      · intro o ho
        simp only [ho]
        exact ⟨_, rfl, rfl, rfl, id, id, fun _ => rfl⟩
      · cases ho : s.own with
        | none => exact ⟨_, rfl, rfl⟩
        | some o => exact ⟨_, rfl, rfl⟩
    · rename_i ns nn hh M hM
      have hmem : (RetClaim.rotate ns nn hh, M) ∈ s.sent := List.mem_of_getElem? hM
      split
      · rename_i hc
        obtain ⟨o, ho, -, hA⟩ := mayResendRotation_spec hc
        obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := recordOwn_frame C s (.rotate ns nn hh)
        refine ⟨f1, f2, Nat.le_of_eq f3.symm, Nat.le_of_eq f4.symm, ?_, recordOwn_held C s _,
          recordOwn_retired C s _, recordOwn_fetch C s _,
          ⟨f5, Or.inr hmem,
            ⟨o, by rw [f6]; exact ho, fun hn => by rw [ho] at hn; cases hn⟩, ?_⟩⟩
        · rw [f6]; exact OwnKeeps.refl _
        · intro o' ho'
          rw [ho] at ho'; cases ho'
          exact hA
      · exact OpFacts.refused ..
    · exact OpFacts.refused ..
  | signSuccessor X nid =>
    simp only [nodeOp]
    split
    · rename_i hc
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, OwnKeeps.refl _, fun h => h, fun _ h => h,
        fun h => h, ⟨rfl, by simpa using hc⟩⟩
    · exact OpFacts.refused ..
  | deleteKey =>
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, ?_, fun h => h, fun _ h => h,
      fun h => h, rfl⟩
    intro o ho
    simp only [nodeOp, ho, Option.map_some]
    exact ⟨_, rfl, rfl, rfl, fun _ => rfl, id, id⟩
  | wipe =>
    simp only [nodeOp]
    split
    · rename_i o ho
      split
      · refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, ?_, fun h => h, fun _ h => h,
          fun h => h, rfl⟩
        intro o' ho'
        rw [ho] at ho'
        cases ho'
        exact ⟨_, rfl, rfl, rfl, fun _ => rfl, id, id⟩
      · exact OpFacts.refused ..
    · exact OpFacts.refused ..

theorem nodeStep_facts (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    OpFacts C now op (housekeep now s) (nodeStep C rl now s op).1 (nodeStep C rl now s op).2 :=
  nodeOp_facts C rl now (housekeep now s) op

theorem nodeRun_cons (C : Crypto) (rl : RateLimit) (s : State) (now : Nat) (op : NodeOp)
    (rest : List (Nat × NodeOp)) :
    nodeRun C rl s ((now, op) :: rest) =
      ((nodeRun C rl (nodeStep C rl now s op).1 rest).1,
       ((nodeStep C rl now s op).2.map fun o => (now, o)).toList
         ++ (nodeRun C rl (nodeStep C rl now s op).1 rest).2) := rfl

theorem nodeStep_own (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    OwnKeeps s.own (nodeStep C rl now s op).1.own :=
  (housekeep_own now s).trans (nodeStep_facts C rl now s op).own

theorem recordOwn_accepted (C : Crypto) (s : State) (c : RetClaim) :
    (recordOwn C s c).accepted = s.accepted := by
  rcases recordOwn_cases C s c with ⟨-, h⟩ | ⟨st, -, h⟩ <;> rw [h]

/-- A node that has accepted a Revocation for its own key stays so. -/
theorem nodeOp_accepted (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (h : s.acceptedRevocation = true) : (nodeOp C rl now s op).1.acceptedRevocation = true := by
  have h' : hasRevocation s.accepted = true := h
  cases op <;> simp only [nodeOp] <;> (repeat' split) <;>
    first
    | exact h
    | (simp only [State.acceptedRevocation, recordOwn_accepted]; exact h')
    | (simp only [State.acceptedRevocation, hasRevocation_append, h', Bool.true_or])

theorem nodeStep_accepted (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (h : s.acceptedRevocation = true) : (nodeStep C rl now s op).1.acceptedRevocation = true :=
  nodeOp_accepted C rl now (housekeep now s) op h

theorem ownNotice_congr {s t : State} (h1 : t.suite = s.suite) (h2 : t.ikPk = s.ikPk) (c : Bytes) :
    ownNotice C t c = ownNotice C s c := by
  unfold ownNotice State.ownId
  rw [h1, h2]

/-! ## T10.1: after it retires its key -/

/-- T10 (the retirement of one's own key is permanent). In any sequence of
    operations, a node that has retired its identity key (it sent a Retirement
    message, or accepted one for its own Node Identifier that it did not send)
    stays in that position, since the same time, and the successor it named,
    if any, stays the same. -/
theorem T10_own_retirement_permanent (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), OwnKeeps s.own (nodeRun C rl s ops).1.own
  | [], s => OwnKeeps.refl _
  | (now, op) :: rest, s => by
    rw [nodeRun_cons]
    exact (nodeStep_own C rl now s op).trans (T10_own_retirement_permanent C rl rest _)

/-- What a node that has retired its identity key may still produce: no Prekey
    Record, no Publish, no new prekey, no signature over
    `successor_signed_data`; no Sealed Message other than a Retirement Notice
    that carries a Retirement message for its own Node Identifier; no Rotation
    unless it has sent one before and has sent no Revocation (which Rotation,
    and that it has accepted no Revocation either: `T10_rotation_allowed`). -/
def RetiredOut (C : Crypto) (s : State) (o : OwnRet) : NodeOut → Prop
  | .publish _ => False
  | .prekey _ _ => False
  | .successorSig _ _ _ => False
  | .sealed _ ct c _ _ _ _ => ct = 4 ∧ ownNotice C s c = true
  | .rotation _ _ _ _ => o.sentRevocation = false ∧ o.successor ≠ none
  | _ => True

theorem RotAllowed.successor {s : State} {o : OwnRet} {c : Nat × Bytes × Bytes}
    (h : RotAllowed s o c) : o.successor ≠ none := by
  rw [h.2.2]; simp

theorem nodeStep_retired_out (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (o : OwnRet) (ho : s.own = some o) (out : NodeOut)
    (h : (nodeStep C rl now s op).2 = some out) : RetiredOut C s o out := by
  have hf := (nodeStep_facts C rl now s op).out
  rw [h] at hf
  obtain ⟨o1, ho1, -, hs1, -, hx1, hr1⟩ := housekeep_own now s o ho
  have hne : (housekeep now s).own ≠ none := by rw [ho1]; simp
  cases out with
  | publish M => exact absurd hf.2 hne
  | prekey k id => exact absurd hf.2.2.2.2 hne
  | successorSig X nid sig => exact absurd hf.2 hne
  | sealed N ct c b r q M => exact hf.2.2.2.2.2.2.2.2.1 hne
  | rotation ns nn hh M =>
    have hA := hf.2.2.2 o1 ho1
    refine ⟨?_, by rw [← hs1]; exact hA.successor⟩
    cases hb : o.sentRevocation with
    | false => rfl
    | true => have := hA.1; rw [hr1 hb] at this; cases this
  | event e => trivial
  | fetch M => trivial
  | forgot => trivial
  | revocation M => trivial

/-- T10 (spec "From the moment it sends a Retirement message for an identity
    key to any party, or accepts one for it that it did not send, a node: MUST
    NOT sign with that key any Prekey Record, any Rotation, any
    `successor_signed_data`, or any Inner Message other than a Retirement
    Notice that carries a Retirement message for that key; … MUST NOT publish
    prekeys of that identity"). In any sequence of operations of a node that
    has retired its identity key, everything it produces satisfies
    `RetiredOut`. -/
theorem T10_retired_outputs (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State) (o : OwnRet), s.own = some o →
    ∀ y ∈ (nodeRun C rl s ops).2, RetiredOut C s o y.2
  | [], _, _, _, y, hy => by simp [nodeRun] at hy
  | (now, op) :: rest, s, o, ho, y, hy => by
    rw [nodeRun_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    rcases hy with ⟨out, hout, rfl⟩ | hy
    · exact nodeStep_retired_out C rl now s op o ho out hout
    · obtain ⟨o1, ho1, -, hs1, -, hx1, hr1⟩ := nodeStep_own C rl now s op o ho
      have ih := T10_retired_outputs C rl rest _ o1 ho1 y hy
      have hf := nodeStep_facts C rl now s op
      cases hy2 : y.2 with
      | publish M => rw [hy2] at ih; exact ih
      | prekey k id => rw [hy2] at ih; exact ih
      | successorSig X nid sig => rw [hy2] at ih; exact ih
      | sealed N ct c b r q M =>
        rw [hy2] at ih
        have hc := ownNotice_congr (C := C) (s := s) (t := (nodeStep C rl now s op).1)
          hf.suite hf.ikPk c
        exact ⟨ih.1, by rw [← hc]; exact ih.2⟩
      | rotation ns nn hh M =>
        rw [hy2] at ih
        obtain ⟨h1, h3⟩ := ih
        refine ⟨?_, by rw [← hs1]; exact h3⟩
        cases hb : o.sentRevocation with
        | false => rfl
        | true => rw [hr1 hb] at h1; cases h1
      | event e => trivial
      | fetch M => trivial
      | forgot => trivial
      | revocation M => trivial

/-! ### Which Retirement messages for its own key a node sends -/

theorem ownClaim_congr {s t : State} (h1 : t.suite = s.suite) (h2 : t.ikPk = s.ikPk)
    (o : NodeOut) : o.ownClaim C t = o.ownClaim C s := by
  have hid : t.ownId C = s.ownId C := by unfold State.ownId; rw [h1, h2]
  cases o <;> first | rfl | (simp only [NodeOut.ownClaim]; rw [hid, h1])

theorem ownClaim_step (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (o : NodeOut) : o.ownClaim C (nodeStep C rl now s op).1 = o.ownClaim C s :=
  ownClaim_congr (nodeStep_facts C rl now s op).suite (nodeStep_facts C rl now s op).ikPk o

theorem ownClaim_sealed {s : State} {N : Bytes} {ct : Nat} {c : Bytes} {b : BundleBody}
    {r : PrekeyRecord} {q : Nat} {M : Bytes} {cl : RetClaim}
    (h : (NodeOut.sealed N ct c b r q M).ownClaim C s = some cl) :
    ct = 4 ∧ parseRetirement C (fun _ => true) s.suite c = some (s.ownId C, cl) := by
  simp only [NodeOut.ownClaim] at h
  split at h
  · rename_i h4
    split at h
    · rename_i N' cl' hp
      split at h
      · rename_i hN
        cases h
        exact ⟨h4, by rw [hp, hN]⟩
      · cases h
    · cases h
  · cases h

/-- One operation, done in the state `t`: an output that sends a Revocation
    for the node's own key (directly or in a Retirement Notice) leaves the
    node with "Revocation sent", or it is one that the node accepted; an output that sends a Rotation for it is
    either the first Rotation of a node that had not retired its key, or is
    allowed by `RotAllowed` in `t`. -/
theorem nodeOp_claim (C : Crypto) (rl : RateLimit) (now : Nat) (t : State) (op : NodeOp)
    (out : NodeOut) (h : (nodeOp C rl now t op).2 = some out) :
    (out.ownClaim C t = some .revoke →
      ∃ o', (nodeOp C rl now t op).1.own = some o' ∧
        (o'.sentRevocation = true ∨ (nodeOp C rl now t op).1.acceptedRevocation = true)) ∧
    (∀ ns nn hh, out.ownClaim C t = some (.rotate ns nn hh) →
      (∃ o', (nodeOp C rl now t op).1.own = some o' ∧ (t.own = none →
        o'.successor = some (ns, nn, hh) ∧ o'.sentRevocation = false ∧ o'.exposed = false)) ∧
      ∀ o, t.own = some o → RotAllowed t o (ns, nn, hh)) := by
  have hF := nodeOp_facts C rl now t op
  have hf := hF.out
  rw [h] at hf
  cases out with
  | revocation M =>
    refine ⟨fun _ => ?_, fun ns nn hh e => ?_⟩
    · obtain ⟨o', ho', hr'⟩ := hf.2.1
      exact ⟨o', ho', Or.inl hr'⟩
    · cases e
  | rotation ns nn hh M =>
    refine ⟨fun e => ?_, fun ns' nn' hh' e => ?_⟩
    · cases e
    · cases e
      exact hf.2.2
  | sealed N ct c b r q M =>
    refine ⟨fun e => ?_, fun ns nn hh e => ?_⟩
    · obtain ⟨h4, hp⟩ := ownClaim_sealed e
      obtain ⟨o, ho, hr⟩ := hf.2.2.2.2.2.2.2.2.2 h4 _ hp
      obtain ⟨o', ho', -, -, -, -, hr'⟩ := hF.own o ho
      refine ⟨o', ho', ?_⟩
      rcases hr with ⟨-, hr⟩ | hr
      · exact Or.inl (hr' hr)
      · exact Or.inr (nodeOp_accepted C rl now t op (hasRevocation_iff.mpr ⟨_, hr⟩))
    · obtain ⟨h4, hp⟩ := ownClaim_sealed e
      obtain ⟨o, ho, -, hr⟩ := hf.2.2.2.2.2.2.2.2.2 h4 _ hp
      obtain ⟨o', ho', -⟩ := hF.own o ho
      refine ⟨⟨o', ho', fun hn => by rw [ho] at hn; cases hn⟩, fun o2 ho2 => ?_⟩
      rw [ho] at ho2; cases ho2
      exact hr
  | publish M => refine ⟨fun e0 => ?_, fun _ _ _ e0 => ?_⟩ <;> cases e0
  | prekey k id => refine ⟨fun e0 => ?_, fun _ _ _ e0 => ?_⟩ <;> cases e0
  | successorSig X nid sig => refine ⟨fun e0 => ?_, fun _ _ _ e0 => ?_⟩ <;> cases e0
  | event e => refine ⟨fun e0 => ?_, fun _ _ _ e0 => ?_⟩ <;> cases e0
  | fetch M => refine ⟨fun e0 => ?_, fun _ _ _ e0 => ?_⟩ <;> cases e0
  | forgot => refine ⟨fun e0 => ?_, fun _ _ _ e0 => ?_⟩ <;> cases e0

/-- T10 (spec "MUST NOT send a Rotation for that key other than the first
    Rotation that it sent for it, and MUST NOT send that one after it has sent
    or accepted a Revocation for the key"). Whenever a node that has retired
    its key (`o`, in the state in which the operation is done) sends a
    Rotation for that key, directly or in a Retirement Notice, `RotAllowed`
    holds: it has sent no Revocation, it has accepted none, and the Rotation
    is the first one that it sent. -/
theorem T10_rotation_allowed (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (out : NodeOut) (h : (nodeStep C rl now s op).2 = some out) {ns : Nat} {nn hh : Bytes}
    (hc : out.ownClaim C s = some (.rotate ns nn hh)) (o : OwnRet)
    (ho : (housekeep now s).own = some o) : RotAllowed (housekeep now s) o (ns, nn, hh) :=
  ((nodeOp_claim C rl now (housekeep now s) op out h).2 ns nn hh hc).2 o ho

/-- T10 (no Rotation after a Revocation, sent or accepted). A node that has
    retired its key and has sent a Revocation for it, or has accepted one,
    sends no Rotation for that key in any later sequence of operations: not
    the copy that it kept, and not in a Retirement Notice. -/
theorem T10_no_rotation_once_revoked (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State) (o : OwnRet), s.own = some o →
    (o.sentRevocation = true ∨ s.acceptedRevocation = true) →
    ∀ y ∈ (nodeRun C rl s ops).2, ∀ ns nn hh, y.2.ownClaim C s ≠ some (.rotate ns nn hh)
  | [], _, _, _, _, y, hy => by simp [nodeRun] at hy
  | (now, op) :: rest, s, o, ho, hr, y, hy => by
    rw [nodeRun_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    intro ns nn hh hc
    rcases hy with ⟨out, hout, rfl⟩ | hy
    · obtain ⟨o1, ho1, -, -, -, -, hr1⟩ := housekeep_own now s o ho
      obtain ⟨h1, h2, -⟩ := T10_rotation_allowed C rl now s op out hout hc o1 ho1
      rcases hr with hr | hr
      · rw [hr1 hr] at h1; cases h1
      · have h2' : s.acceptedRevocation = false := h2
        rw [hr] at h2'; cases h2'
    · obtain ⟨o2, ho2, -, -, -, -, hr2⟩ := nodeStep_own C rl now s op o ho
      exact T10_no_rotation_once_revoked C rl rest _ o2 ho2
        (hr.imp hr2 (nodeStep_accepted C rl now s op)) y hy ns nn hh
        ((ownClaim_step C rl now s op _).trans hc)

/-- T10 (spec "MUST NOT send that one after it has sent … a Revocation for the
    key"). In the list of everything that an honest node produces, in any
    sequence of operations from any state, nothing that sends a Rotation for
    its own key comes after something that sends a Revocation for it; both
    include Retirement Notices. (After a Revocation that it accepted:
    `T10_no_rotation_after_accepted_revocation`.) -/
theorem T10_no_rotation_after_revocation (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
    (nodeRun C rl s ops).2.Pairwise fun a b =>
      a.2.ownClaim C s = some .revoke → ∀ ns nn hh, b.2.ownClaim C s ≠ some (.rotate ns nn hh)
  | [], _ => by simp [nodeRun]
  | (now, op) :: rest, s => by
    rw [nodeRun_cons]
    have hf := nodeStep_facts C rl now s op
    have ih := T10_no_rotation_after_revocation C rl rest (nodeStep C rl now s op).1
    have ih' : (nodeRun C rl (nodeStep C rl now s op).1 rest).2.Pairwise fun a b =>
        a.2.ownClaim C s = some .revoke →
          ∀ ns nn hh, b.2.ownClaim C s ≠ some (.rotate ns nn hh) :=
      ih.imp fun {a b} hab ha ns nn hh hb =>
        hab ((ownClaim_step C rl now s op _).trans ha) ns nn hh
          ((ownClaim_step C rl now s op _).trans hb)
    cases hout : (nodeStep C rl now s op).2 with
    | none => exact ih'
    | some out =>
      simp only [Option.map_some, Option.toList_some, List.singleton_append]
      refine List.Pairwise.cons ?_ ih'
      intro y hy ha ns nn hh hb
      simp only at ha
      obtain ⟨o', ho', hs'⟩ := (nodeOp_claim C rl now (housekeep now s) op out hout).1 ha
      exact T10_no_rotation_once_revoked C rl rest _ o' ho' hs' y hy ns nn hh
        ((ownClaim_step C rl now s op _).trans hb)

/-- T10 (spec "MUST NOT send a Rotation for that key other than the first
    Rotation that it sent for it"; "The node does not send the Rotation that
    it accepted"). A node that has retired its key (by a message that it
    sent, or because it accepted one that it did not send and so treats the
    key as exposed) sends, in any later sequence of operations, directly or
    in Retirement Notices, no Rotation for that key other than the first one
    that it sent (`o.successor`). In particular a node that has sent no
    Rotation of its own sends none, and a node never sends a Rotation for its
    own key that it accepted and that conflicts with its own. -/
theorem T10_only_first_rotation (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State) (o : OwnRet), s.own = some o →
    ∀ y ∈ (nodeRun C rl s ops).2, ∀ ns nn hh,
      y.2.ownClaim C s = some (.rotate ns nn hh) → o.successor = some (ns, nn, hh)
  | [], _, _, _, y, hy => by simp [nodeRun] at hy
  | (now, op) :: rest, s, o, ho, y, hy => by
    rw [nodeRun_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    intro ns nn hh hc
    rcases hy with ⟨out, hout, rfl⟩ | hy
    · obtain ⟨o1, ho1, -, hs1, -, -, -⟩ := housekeep_own now s o ho
      obtain ⟨-, -, h3⟩ := T10_rotation_allowed C rl now s op out hout hc o1 ho1
      rw [← hs1]; exact h3
    · obtain ⟨o2, ho2, -, hs2, -, -, -⟩ := nodeStep_own C rl now s op o ho
      rw [← hs2]
      exact T10_only_first_rotation C rl rest _ o2 ho2 y hy ns nn hh
        ((ownClaim_step C rl now s op _).trans hc)

/-- T10 (an honest node never sends two Rotations that conflict; spec "MUST
    NOT send a Rotation for that key other than the first Rotation that it
    sent for it"). In any sequence of operations, from any state, all the
    Rotations for its own key that the node sent, directly or in Retirement
    Notices, agree: they have the same `new_suite`, `new_node_id` and
    `SHA256(successor)`. This holds also for a node that treats its key as
    exposed. -/
theorem T10_one_successor (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
    ∀ y ∈ (nodeRun C rl s ops).2, ∀ y' ∈ (nodeRun C rl s ops).2, ∀ c c' : Nat × Bytes × Bytes,
      y.2.ownClaim C s = some (.rotate c.1 c.2.1 c.2.2) →
      y'.2.ownClaim C s = some (.rotate c'.1 c'.2.1 c'.2.2) → c = c'
  | [], _, y, hy, _, _ => by simp [nodeRun] at hy
  | (now, op) :: rest, s, y, hy, y', hy' => by
    rw [nodeRun_cons] at hy hy'
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy hy'
    intro c c' hc hc'
    have hf := nodeStep_facts C rl now s op
    -- after a step that sends a Rotation with claim `c`, the node has sent it
    have key : ∀ out, (nodeStep C rl now s op).2 = some out → ∀ c : Nat × Bytes × Bytes,
        out.ownClaim C s = some (.rotate c.1 c.2.1 c.2.2) →
        ∃ o', (nodeStep C rl now s op).1.own = some o' ∧ o'.successor = some c := by
      intro out hout c hc
      obtain ⟨⟨o', ho', h0⟩, hA⟩ := (nodeOp_claim C rl now (housekeep now s) op out hout).2 _ _ _ hc
      cases ho1 : (housekeep now s).own with
      | none => exact ⟨o', ho', (h0 ho1).1⟩
      | some o1 =>
        obtain ⟨o3, ho3, -, hs3, -, -, -⟩ := hf.own o1 ho1
        exact ⟨o3, ho3, by rw [hs3]; exact (hA o1 ho1).2.2⟩
    rcases hy with ⟨out, hout, rfl⟩ | hy <;> rcases hy' with ⟨out', hout', rfl⟩ | hy'
    · rw [hout] at hout'; cases hout'
      rw [hc] at hc'
      obtain ⟨c1, c2, c3⟩ := c
      obtain ⟨d1, d2, d3⟩ := c'
      simp only [Option.some.injEq, RetClaim.rotate.injEq] at hc'
      obtain ⟨rfl, rfl, rfl⟩ := hc'
      rfl
    · obtain ⟨o', ho', hs'⟩ := key out hout c hc
      have := T10_only_first_rotation C rl rest _ o' ho' y' hy' _ _ _
        ((ownClaim_step C rl now s op _).trans hc')
      rw [hs'] at this
      exact Option.some.inj this
    · obtain ⟨o', ho', hs'⟩ := key out' hout' c' hc'
      have := T10_only_first_rotation C rl rest _ o' ho' y hy _ _ _
        ((ownClaim_step C rl now s op _).trans hc)
      rw [hs'] at this
      exact (Option.some.inj this).symm
    · exact T10_one_successor C rl rest _ y hy y' hy' c c'
        ((ownClaim_step C rl now s op _).trans hc)
        ((ownClaim_step C rl now s op _).trans hc')

/-- T10 (spec "MUST NOT sign with that key … any `successor_signed_data`"). A
    node that has retired its identity key does not sign, with that key, the
    statement that makes it the successor of another identity. -/
theorem T10_retired_signs_no_succession (C : Crypto) (rl : RateLimit)
    (ops : List (Nat × NodeOp)) (s : State) (o : OwnRet) (ho : s.own = some o) :
    ∀ y ∈ (nodeRun C rl s ops).2, ∀ X nid sig, y.2 ≠ .successorSig X nid sig := by
  intro y hy X nid sig he
  have h := T10_retired_outputs C rl ops s o ho y hy
  rw [he] at h
  exact h

/-! ## T10.2: the Revocation signed in advance -/

/-- T10 (spec "A node SHOULD sign a Revocation when it generates an identity key
    pair, and store it apart from the private key, without sending it").
    Signing a Revocation in advance sends nothing and does not retire the key:
    a node that had not retired its key still has not. -/
theorem T10_presign_does_not_retire (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (h : s.own = none) :
    (nodeStep C rl now s .presign).2 = none ∧ (nodeStep C rl now s .presign).1.own = none ∧
    (nodeStep C rl now s .presign).1.presigned
      = some (buildRevocation C s.suite s.ikSk s.ikPk) := by
  have h' : (housekeep now s).own = none := (housekeep_own_none now s).mpr h
  simp only [nodeStep, nodeOp, State.hasKey, h', ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial | exact h'

/-- T10 (spec "It can then revoke the key after it has lost the private key, and
    it can revoke a key that it has already replaced with a Rotation"). A node
    that stored a Revocation sends exactly that Revocation when it revokes,
    whether or not it still holds the identity private key and whether or not
    it sent a Rotation before; from then on its key is retired. -/
theorem T10_presigned_revocation_sent (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (M : Bytes) (h : s.presigned = some M) :
    (nodeStep C rl now s .revoke).2 = some (.revocation M) ∧
    (nodeStep C rl now s .revoke).1.own ≠ none := by
  have h' : (housekeep now s).presigned = some M := h
  simp only [nodeStep, nodeOp, h']
  refine ⟨?_, ?_⟩ <;> first | rfl | trivial | simp

/-- T10 (sending retires). A Revocation or a Rotation that the node sends
    retires its key: from then on `T10_retired_outputs` applies. -/
theorem T10_sending_retires (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (out : NodeOut) (h : (nodeStep C rl now s op).2 = some out)
    (hk : (∃ M, out = .revocation M) ∨ ∃ ns nn hh M, out = .rotation ns nn hh M) :
    (nodeStep C rl now s op).1.own ≠ none := by
  have hf := (nodeStep_facts C rl now s op).out
  rw [h] at hf
  rcases hk with ⟨M, rfl⟩ | ⟨ns, nn, hh, M, rfl⟩
  · obtain ⟨o', ho', -⟩ := hf.2.1
    rw [ho']; simp
  · obtain ⟨o', ho', -⟩ := hf.2.2.1
    rw [ho']; simp

/-! ## T10.3: the identity private key -/

/-- What a node that no longer holds its identity private key may still
    produce: nothing signed with it, except a Revocation that it had signed in
    advance, and the copies that it kept of the Retirement messages that it
    sent. -/
def KeylessOut (s : State) : NodeOut → Prop
  | .publish _ => False
  | .prekey _ _ => False
  | .sealed .. => False
  | .rotation ns nn h M => (RetClaim.rotate ns nn h, M) ∈ s.sent
  | .successorSig .. => False
  | .revocation M => s.presigned = some M ∨ (RetClaim.revoke, M) ∈ s.sent
  | _ => True

/-- T10 (no key, no signature). A node that has deleted its identity private
    key signs nothing: no Prekey Record, no Inner Message, no Rotation; the only
    Retirement messages it can still send are the Revocation that it signed in
    advance and the copies of those that it already sent. -/
theorem T10_no_key_no_signature (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (op : NodeOp) (hk : (housekeep now s).hasKey = false) (out : NodeOut)
    (h : (nodeStep C rl now s op).2 = some out) : KeylessOut s out := by
  have hf := (nodeStep_facts C rl now s op).out
  rw [h] at hf
  have hown : (housekeep now s).own ≠ none := by
    intro h0
    simp [State.hasKey, h0] at hk
  cases out with
  | publish M => exact absurd hf.2 hown
  | prekey k id => exact absurd hf.2.2.2.2 hown
  | sealed N ct c b r q M => rw [hf.2.2.2.2.2.2.2.1] at hk; cases hk
  | rotation ns nn hh M =>
    rcases hf.2.1 with h1 | h1
    · exact absurd h1 hown
    · exact h1
  | successorSig X nid sig => exact absurd hf.2 hown
  | revocation M =>
    rcases hf.2.2 with h1 | h1
    · rw [h1] at hk; cases hk
    · exact h1
  | event e => trivial
  | fetch M => trivial
  | forgot => trivial

/-- T10 (spec "MUST delete it no later than 30 days after it first sent the
    Retirement message"). From 30 days after a node first sent a Retirement
    message for its key (or accepted one that it did not send), it no longer
    holds the identity private key, and `T10_no_key_no_signature` applies to
    every operation. -/
theorem T10_key_deadline (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (o : OwnRet) (ho : s.own = some o) (hd : o.since + thirtyDays ≤ now) (out : NodeOut)
    (h : (nodeStep C rl now s op).2 = some out) : KeylessOut s out :=
  T10_no_key_no_signature C rl now s op (housekeep_hasKey_deadline ho hd) out h

/-- T10 (the key stays deleted). -/
theorem T10_key_stays_deleted (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (hk : s.hasKey = false) : (nodeStep C rl now s op).1.hasKey = false := by
  unfold State.hasKey at hk ⊢
  cases ho : s.own with
  | none => rw [ho] at hk; cases hk
  | some o =>
    rw [ho] at hk
    obtain ⟨o', ho', -, -, hd, -⟩ := nodeStep_own C rl now s op o ho
    rw [ho']
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hk ⊢
    exact hd hk

/-! ## T10.4: held Bundles and sending -/

/-- "No Bundle is held for a retired Node Identifier." -/
def HeldOk (s : State) : Prop := ∀ x ∈ s.bundles, s.retired x.1 = none

theorem housekeep_heldOk {now : Nat} {s : State} (h : HeldOk s) : HeldOk (housekeep now s) := by
  intro y hy
  obtain ⟨⟨x, hx, hxy⟩, -⟩ := housekeep_bundles hy
  rw [hxy]
  exact h x hx

/-- T10 (held Bundles; spec "discards every Bundle and Prekey Record of `N` that
    it holds", "A node MUST reject a Bundle unless … `N` is not retired"). In
    any sequence of operations of a node that starts with no Bundle held for a
    retired Node Identifier (for example with no Bundle at all), the node never
    holds a Bundle for a retired Node Identifier. -/
theorem T10_held_bundles_not_retired (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), HeldOk s → HeldOk (nodeRun C rl s ops).1
  | [], _, h => h
  | (now, op) :: rest, s, h => by
    rw [nodeRun_cons]
    exact T10_held_bundles_not_retired C rl rest _
      ((nodeStep_facts C rl now s op).held (housekeep_heldOk h))

/-- T10 (spec "A sender MUST NOT send a Sealed Message to a Node Identifier that
    is retired"). A Sealed Message that an honest node sends goes to a Node
    Identifier that is not retired in the node's state at that moment, and is
    built from a Bundle that the node holds for it, whose signed prekey has not
    expired and whose one-time prekey, if any, has not expired. -/
theorem T10_no_send_to_retired (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (N : Bytes) (ct : Nat) (c : Bytes) (b : BundleBody) (r : PrekeyRecord) (q : Nat) (M : Bytes)
    (h : (nodeStep C rl now s op).2 = some (.sealed N ct c b r q M)) :
    s.retired N = none ∧ (∃ x ∈ s.bundles, x.1 = N) ∧ b.signedPrekey.kind = 1 ∧
    (∀ o, b.oneTimePrekey = some o → now < o.notAfter) ∧ r = selectPrekey s N b := by
  have hf := (nodeStep_facts C rl now s op).out
  rw [h] at hf
  obtain ⟨⟨x, hx, hxy⟩, h2, h3⟩ := housekeep_bundles hf.1
  exact ⟨hf.2.2.2.2.2.2.1, ⟨x, hx, hxy.symm⟩, h2, h3, hf.2.1⟩

theorem nodeStep_retired_mono (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (N : Bytes) (h : s.retired N ≠ none) : (nodeStep C rl now s op).1.retired N ≠ none :=
  (nodeStep_facts C rl now s op).retired N h

/-- T10 (over a run). Once `N` is retired for a node, in any later sequence of
    operations the node sends no Sealed Message to `N`. -/
theorem T10_never_sends_to_retired (C : Crypto) (rl : RateLimit) (N : Bytes) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), s.retired N ≠ none →
    ∀ y ∈ (nodeRun C rl s ops).2, ∀ ct c b r q M, y.2 ≠ .sealed N ct c b r q M
  | [], _, _, y, hy => by simp [nodeRun] at hy
  | (now, op) :: rest, s, h, y, hy => by
    rw [nodeRun_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    rcases hy with ⟨out, hout, rfl⟩ | hy
    · intro ct c b r q M he
      simp only at he
      subst he
      exact h (T10_no_send_to_retired C rl now s op N ct c b r q M hout).1
    · exact T10_never_sends_to_retired C rl N rest _ (nodeStep_retired_mono C rl now s op N h) y hy

/-! ## T10.5: sequence numbers and prekey identifiers -/

/-- The `sequence` of a Sealed Message that the node produced. -/
def seqOut : Nat × NodeOut → Option Nat
  | (_, .sealed _ _ _ _ _ q _) => some q
  | _ => none

theorem nodeRun_seq_above (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
    ∀ q ∈ (nodeRun C rl s ops).2.filterMap seqOut, s.sequence < q ∧ q < 18446744073709551616
  | [], _, q, hq => by simp [nodeRun] at hq
  | (now, op) :: rest, s, q, hq => by
    rw [nodeRun_cons, List.filterMap_append, List.mem_append] at hq
    have hf := nodeStep_facts C rl now s op
    have hle : s.sequence ≤ (nodeStep C rl now s op).1.sequence := hf.seq_le
    rcases hq with hq | hq
    · obtain ⟨y, hy, hyq⟩ := List.mem_filterMap.mp hq
      simp only [Option.mem_toList, Option.map_eq_some_iff] at hy
      obtain ⟨out, hout, rfl⟩ := hy
      have ho := hf.out
      rw [hout] at ho
      cases out with
      | sealed N ct c b r q' M =>
        simp only [seqOut, Option.some.injEq] at hyq
        subst hyq
        have h1 : q' = s.sequence + 1 := ho.2.2.2.1
        exact ⟨by omega, ho.2.2.2.2.2.1⟩
      | _ => simp [seqOut] at hyq
    · have := nodeRun_seq_above C rl rest _ q hq
      exact ⟨by omega, this.2⟩

/-- T10 (spec "Sequence Numbers": "The `sequence` of each Inner Message a node
    sends MUST be strictly greater than the `sequence` of every Inner Message it
    previously sent with the same identity key", "A node MUST NOT send a
    `sequence` greater than 2^64 - 1"). In any sequence of operations, the
    sequence numbers of the Sealed Messages that an honest node sends are
    strictly increasing, greater than its counter at the start, and less than
    2^64 = 18446744073709551616. A node whose counter has reached 2^64 - 1
    sends no Sealed Message. -/
theorem T10_sequence_increasing (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
    ((nodeRun C rl s ops).2.filterMap seqOut).Pairwise (· < ·) ∧
    ∀ q ∈ (nodeRun C rl s ops).2.filterMap seqOut, s.sequence < q ∧ q < 18446744073709551616
  | [], _ => by simp [nodeRun]
  | (now, op) :: rest, s => by
    refine ⟨?_, nodeRun_seq_above C rl _ s⟩
    rw [nodeRun_cons, List.filterMap_append]
    have ih := (T10_sequence_increasing C rl rest (nodeStep C rl now s op).1).1
    cases hout : (nodeStep C rl now s op).2 with
    | none => exact ih
    | some out =>
      cases out with
      | sealed N ct c b r q M =>
        simp only [Option.map_some, Option.toList_some, List.filterMap_cons, seqOut,
          List.filterMap_nil, List.singleton_append]
        refine List.Pairwise.cons ?_ ih
        intro q' hq'
        have ho := (nodeStep_facts C rl now s op).out
        rw [hout] at ho
        have := (nodeRun_seq_above C rl rest _ q' hq').1
        rw [ho.2.2.2.2.1] at this
        exact this
      | _ => exact ih

/-- The `prekey_id` of a prekey that the node generated. -/
def prekeyOut : Nat × NodeOut → Option Nat
  | (_, .prekey _ id) => some id
  | _ => none

theorem nodeRun_pid_above (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
    ∀ i ∈ (nodeRun C rl s ops).2.filterMap prekeyOut, s.nextPrekeyId ≤ i ∧ i < 4294967296
  | [], _, i, hi => by simp [nodeRun] at hi
  | (now, op) :: rest, s, i, hi => by
    rw [nodeRun_cons, List.filterMap_append, List.mem_append] at hi
    have hf := nodeStep_facts C rl now s op
    have hle : s.nextPrekeyId ≤ (nodeStep C rl now s op).1.nextPrekeyId := hf.pid_le
    rcases hi with hi | hi
    · obtain ⟨y, hy, hyi⟩ := List.mem_filterMap.mp hi
      simp only [Option.mem_toList, Option.map_eq_some_iff] at hy
      obtain ⟨out, hout, rfl⟩ := hy
      have ho := hf.out
      rw [hout] at ho
      cases out with
      | prekey k id =>
        simp only [prekeyOut, Option.some.injEq] at hyi
        subst hyi
        have h1 : id = s.nextPrekeyId := ho.2.1
        exact ⟨by omega, ho.2.2.2.1⟩
      | _ => simp [prekeyOut] at hyi
    · have := nodeRun_pid_above C rl rest _ i hi
      exact ⟨by omega, this.2⟩

/-- T10 (spec "Prekeys": "an identifier `prekey_id`, a `uint32` chosen by the
    owner, unique among all prekeys ever generated by the owner for the
    identity key"). In any sequence of operations, the identifiers of the
    prekeys that an honest node generates, of both kinds, are strictly
    increasing, hence pairwise different, and less than 2^32 = 4294967296. A
    node that has used all the values generates no more prekeys (it then
    replaces its identity key with a Rotation). -/
theorem T10_prekey_ids_unique (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
    ((nodeRun C rl s ops).2.filterMap prekeyOut).Pairwise (· < ·) ∧
    ∀ i ∈ (nodeRun C rl s ops).2.filterMap prekeyOut, s.nextPrekeyId ≤ i ∧ i < 4294967296
  | [], _ => by simp [nodeRun]
  | (now, op) :: rest, s => by
    refine ⟨?_, nodeRun_pid_above C rl _ s⟩
    rw [nodeRun_cons, List.filterMap_append]
    have ih := (T10_prekey_ids_unique C rl rest (nodeStep C rl now s op).1).1
    cases hout : (nodeStep C rl now s op).2 with
    | none => exact ih
    | some out =>
      cases out with
      | prekey k id =>
        simp only [Option.map_some, Option.toList_some, List.filterMap_cons, prekeyOut,
          List.filterMap_nil, List.singleton_append]
        refine List.Pairwise.cons ?_ ih
        intro i hi
        have ho := (nodeStep_facts C rl now s op).out
        rw [hout] at ho
        have := (nodeRun_pid_above C rl rest _ i hi).1
        rw [ho.2.2.1] at this
        omega
      | _ => exact ih

/-! ## T10.6: the sender theorems, for the node that sends from held Bundles -/

/-- The sender-side event of something the node produced. -/
def sendEventOut : Nat × NodeOut → Option SendEvent
  | (t, .sealed N ct c b _ _ _) => some (.send t N b ct c [])
  | (t, .forgot) => some (.forget t)
  | _ => none

/-- The log entry of a Sealed Message the node produced: (time, suite,
    recipient, Prekey Record it was encrypted to), as in `sendRun`. -/
def sealedOut (X : Suite) : Nat × NodeOut → Option (Nat × Suite × Bytes × PrekeyRecord)
  | (t, .sealed N _ _ _ r _ _) => some (t, X, N, r)
  | _ => none

theorem selectPrekey_congr {s t : State} (h1 : s.suite = t.suite)
    (h2 : s.usedOneTime = t.usedOneTime) (N : Bytes) (b : BundleBody) :
    selectPrekey s N b = selectPrekey t N b := by
  unfold selectPrekey State.usedOTP
  rw [h1, h2]

theorem sendFromBundle_used (C : Crypto) (s : State) (N : Bytes) (b : BundleBody) (ct : Nat)
    (c rnd : Bytes) :
    (sendFromBundle C s N b ct c rnd).1.usedOneTime =
      if (selectPrekey s N b).kind = 2 then
        (s.suite, N, (selectPrekey s N b).prekeyId, (selectPrekey s N b).notAfter) :: s.usedOneTime
      else s.usedOneTime := rfl

theorem sendFromBundle_used_congr (C : Crypto) {s t : State} (h1 : s.suite = t.suite)
    (h2 : s.usedOneTime = t.usedOneTime) (N : Bytes) (b : BundleBody) (ct : Nat) (c rnd rnd' : Bytes) :
    (sendFromBundle C s N b ct c rnd).1.usedOneTime
      = (sendFromBundle C t N b ct c rnd').1.usedOneTime := by
  rw [sendFromBundle_used, sendFromBundle_used, selectPrekey_congr h1 h2, h1, h2]

/-- The log of `sendRun` depends only on the suite and on the one-time prekeys
    remembered. -/
theorem sendRun_congr (C : Crypto) : ∀ (evs : List SendEvent) (s t : State),
    s.suite = t.suite → s.usedOneTime = t.usedOneTime → (sendRun C s evs).2 = (sendRun C t evs).2
  | [], _, _, _, _ => rfl
  | .send now N b ct c rnd :: rest, s, t, h1, h2 => by
    simp only [sendRun]
    rw [selectPrekey_congr h1 h2, h1,
      sendRun_congr C rest (sendFromBundle C s N b ct c rnd).1 (sendFromBundle C t N b ct c rnd).1
        h1 (sendFromBundle_used_congr C h1 h2 N b ct c rnd rnd)]
  | .forget now :: rest, s, t, h1, h2 => by
    simp only [sendRun]
    exact sendRun_congr C rest _ _ h1 (by simp only [forgetExpired]; rw [h2])

/-- The Sealed Messages of a node run are those of the sender model `sendRun`
    over the Bundles the node sent from. -/
theorem nodeRun_sendRun (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s t : State), s.suite = t.suite →
    s.usedOneTime = t.usedOneTime →
    (nodeRun C rl s ops).2.filterMap (sealedOut s.suite)
      = (sendRun C t ((nodeRun C rl s ops).2.filterMap sendEventOut)).2
  | [], _, _, _, _ => rfl
  | (now, op) :: rest, s, t, h1, h2 => by
    rw [nodeRun_cons, List.filterMap_append, List.filterMap_append]
    have hf := nodeStep_facts C rl now s op
    have hsu : (nodeStep C rl now s op).1.suite = s.suite := hf.suite
    have ho := hf.out
    have h1' : (housekeep now s).suite = t.suite := h1
    have h2' : (housekeep now s).usedOneTime = t.usedOneTime := h2
    have same : (nodeStep C rl now s op).1.usedOneTime = s.usedOneTime →
        (nodeRun C rl (nodeStep C rl now s op).1 rest).2.filterMap (sealedOut s.suite)
          = (sendRun C t ((nodeRun C rl (nodeStep C rl now s op).1 rest).2.filterMap
              sendEventOut)).2 := by
      intro hu
      have ih := nodeRun_sendRun C rl rest (nodeStep C rl now s op).1 t (hsu.trans h1) (hu.trans h2)
      rw [hsu] at ih
      exact ih
    cases hout : (nodeStep C rl now s op).2 with
    | none => rw [hout] at ho; exact same ho
    | some out =>
      rw [hout] at ho
      cases out with
      | sealed N ct c b r q M =>
        have ih := nodeRun_sendRun C rl rest (nodeStep C rl now s op).1
          (sendFromBundle C t N b ct c []).1 (hsu.trans h1)
          (ho.2.2.1.trans (sendFromBundle_used_congr C h1' h2' N b ct c [] []))
        rw [hsu] at ih
        simp only [Option.map_some, Option.toList_some, List.filterMap_cons, sealedOut,
          sendEventOut, List.filterMap_nil, List.singleton_append, sendRun]
        rw [ih, h1, ho.2.1, selectPrekey_congr h1' h2']
      | forgot =>
        have ih := nodeRun_sendRun C rl rest (nodeStep C rl now s op).1 (forgetExpired t now)
          (hsu.trans h1) (ho.trans (by simp only [forgetExpired]; rw [h2']))
        rw [hsu] at ih
        simp only [Option.map_some, Option.toList_some, List.filterMap_cons, sealedOut,
          sendEventOut, List.filterMap_nil, List.singleton_append, sendRun, List.nil_append]
        exact ih
      | event e => exact same ho
      | fetch M => exact same ho
      | prekey k id => exact same ho.1
      | publish M => exact same ho.1
      | revocation M => exact same ho.1
      | rotation ns nn hh M => exact same ho.1
      | successorSig X nid sig => exact same ho.1

theorem nodeRun_times (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), ∀ y ∈ (nodeRun C rl s ops).2,
      ∃ op, (y.1, op) ∈ ops
  | [], _, y, hy => by simp [nodeRun] at hy
  | (now, op) :: rest, s, y, hy => by
    rw [nodeRun_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    rcases hy with ⟨out, -, rfl⟩ | hy
    · exact ⟨op, List.mem_cons_self ..⟩
    · obtain ⟨op', h⟩ := nodeRun_times C rl rest _ y hy
      exact ⟨op', List.mem_cons_of_mem _ h⟩

theorem sendEventOut_time {y : Nat × NodeOut} {e : SendEvent} (h : sendEventOut y = some e) :
    e.time = y.1 := by
  obtain ⟨t, o⟩ := y
  cases o <;> first
    | (simp only [sendEventOut, Option.some.injEq] at h; subst h; rfl)
    | cases h

/-- The sends of a node run whose times never decrease are well-behaved in the
    sense of `SendOk`. -/
theorem nodeRun_sendOk (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), ops.Pairwise (fun a b => a.1 ≤ b.1) →
    SendOk ((nodeRun C rl s ops).2.filterMap sendEventOut)
  | [], _, _ => trivial
  | (now, op) :: rest, s, hp => by
    rw [nodeRun_cons, List.filterMap_append]
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hp
    have ih := nodeRun_sendOk C rl rest (nodeStep C rl now s op).1 hrest
    have htimes : ∀ e' ∈ (nodeRun C rl (nodeStep C rl now s op).1 rest).2.filterMap sendEventOut,
        now ≤ e'.time := by
      intro e' he'
      obtain ⟨y, hy, hye⟩ := List.mem_filterMap.mp he'
      obtain ⟨op', hop'⟩ := nodeRun_times C rl rest _ y hy
      rw [sendEventOut_time hye]
      exact hhead _ hop'
    cases hout : (nodeStep C rl now s op).2 with
    | none => exact ih
    | some out =>
      cases out with
      | sealed N ct c b r q M =>
        obtain ⟨-, -, hk, hl, -⟩ := T10_no_send_to_retired C rl now s op N ct c b r q M hout
        show SendOk (SendEvent.send now N b ct c [] :: _)
        exact ⟨htimes, ⟨by rw [hk]; decide, hl⟩, ih⟩
      | forgot =>
        show SendOk (SendEvent.forget now :: _)
        exact ⟨htimes, trivial, ih⟩
      | _ => exact ih

/-- T3 for the node that sends from the Bundles it holds (spec "A sender MUST
    NOT encrypt two messages to the same one-time prekey", with forgetting
    after `not_after` allowed). In any sequence of operations whose times never
    decrease, if an honest node encrypts two Sealed Messages (in this order) to
    the same one-time prekey (suite, recipient, `prekey_id`), then the second is
    sent strictly after the `not_after` of the record used for the first. This
    is `T3_sender_one_time_once`, for the Bundles that the node itself accepted
    and held. -/
theorem T3_node_one_time_once (C : Crypto) (rl : RateLimit) (s : State)
    (ops : List (Nat × NodeOp)) (hp : ops.Pairwise (fun a b => a.1 ≤ b.1)) :
    ((nodeRun C rl s ops).2.filterMap (sealedOut s.suite)).Pairwise
      (fun x y => x.2.2.2.kind = 2 → y.2.2.2.kind = 2 →
        x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → x.2.2.2.prekeyId = y.2.2.2.prekeyId →
        x.2.2.2.notAfter < y.1) := by
  rw [nodeRun_sendRun C rl ops s s rfl rfl]
  exact T3_sender_one_time_once C s _ (nodeRun_sendOk C rl ops s hp)

/-- T3 for the node, corollary: every Sealed Message that an honest node
    encrypts to a one-time prekey is sent before that prekey's `not_after`. -/
theorem T3_node_one_time_fresh (C : Crypto) (rl : RateLimit) (s : State)
    (ops : List (Nat × NodeOp)) (hp : ops.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ y ∈ (nodeRun C rl s ops).2.filterMap (sealedOut s.suite),
      y.2.2.2.kind = 2 → y.1 < y.2.2.2.notAfter := by
  rw [nodeRun_sendRun C rl ops s s rfl rfl]
  exact sendRun_otp_fresh C _ s (nodeRun_sendOk C rl ops s hp)

/-- T10 (spec "MUST limit the number of Rotations it follows for one message").
    Following successors stops after at most `limit` Rotations, whatever the
    retirement tables contain, cycles included. -/
theorem T10_follow_bounded (table : Suite → Bytes → Option RetStatus)
    (ver : Suite → Bytes → Bool) :
    ∀ (limit : Nat) (x : Suite × Bytes), (followSuccessors table ver limit x).2 ≤ limit
  | 0, _ => Nat.le_refl 0
  | limit + 1, x => by
    simp only [followSuccessors]
    split
    · split
      · split
        · exact Nat.succ_le_succ (T10_follow_bounded table ver limit _)
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- T10 (spec "An application MUST NOT treat `new_node_id` as the successor of
    `N` unless the successor is verified"). Following successors does not
    leave a Node Identifier whose successor is not verified. -/
theorem T10_follow_only_verified (table : Suite → Bytes → Option RetStatus)
    (ver : Suite → Bytes → Bool) (limit : Nat) (x : Suite × Bytes)
    (h : ver x.1 x.2 = false) : followSuccessors table ver limit x = (x, 0) := by
  cases limit with
  | zero => rfl
  | succ n =>
    simp only [followSuccessors, h]
    split
    · split <;> rfl
    · rfl

/-! ## T10.7: the deadlines of the prekey private keys -/

/-- The deadlines of the prekey private keys that a node holds at time `now`:
    if the identity is retired, less than 30 days have passed since the node
    first sent a Retirement message for it (or accepted one for its own Node
    Identifier); for a signed prekey, less than 30 days have passed since its
    `not_after` and since it was replaced, if it was; for a one-time prekey,
    less than two days have passed since its `not_after`. -/
def PrekeyDeadlines (now : Nat) (s : State) : Prop :=
  ∀ p ∈ s.prekeys,
    (∀ o, s.own = some o → now < o.since + thirtyDays) ∧
    (p.kind = 1 → now < p.notAfter + thirtyDays ∧
      ∀ t, (p.prekeyId, t) ∈ s.replaced → now < t + thirtyDays) ∧
    (p.kind ≠ 1 → now < p.notAfter + twoDays)

/-- T10 (spec "Prekeys": "It MUST delete the private key of a signed prekey no
    later than 30 days after it replaced the prekey, and no later than 30 days
    after the prekey's `not_after`, whichever comes first"; for a one-time
    prekey, "no later than two days after the prekey's `not_after`"; "Retiring One's Own Identity Key": "MUST delete every prekey
    private key of that identity no later than 30 days after it first sent a
    Retirement message for that key"). At every time `now`, in the state in
    which a node does anything at that time, every prekey private key that it
    still holds is within its deadlines, whether the identity is retired or
    not. There is no prekey private key without a deadline. -/
theorem T10_prekey_key_deadlines (now : Nat) (s : State) :
    PrekeyDeadlines now (housekeep now s) := by
  intro p hp
  simp only [housekeep] at hp ⊢
  split at hp
  · simp at hp
  · rename_i hdue
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    refine ⟨?_, ?_, ?_⟩
    · intro o ho
      cases hs : s.own with
      | none => rw [hs] at ho; cases ho
      | some o0 =>
        rw [hs] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        have hd : ¬ (o0.since + thirtyDays ≤ now) := by
          simpa [State.prekeysDue, hs] using hdue
        subst ho
        split
        · rename_i h; exact absurd h hd
        · omega
    · intro hk
      simp only [hk, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.any_eq_false, beq_iff_eq, not_and, Nat.not_le, Prod.forall] at hp2
      exact ⟨hp2.2, fun t ht => hp2.1 _ t ht rfl⟩
    · intro hk
      simpa only [hk, ↓reduceIte, decide_eq_true_eq] using hp2

/-- T10 (no message is accepted with a prekey private key past its deadline).
    A Sealed Message that a node accepts at time `now` was decrypted with a
    prekey private key that is within the deadlines of `PrekeyDeadlines`. -/
theorem T10_accepted_within_deadlines (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (M : Bytes) (a : Accepted)
    (h : (nodeStep C rl now s (.recv M)).2 = some (.event (.sealed a))) :
    a.prekey ∈ (housekeep now s).prekeys ∧
    (∀ o, s.own = some o → now < o.since + thirtyDays) ∧
    (a.prekey.kind = 1 → now < a.prekey.notAfter + thirtyDays ∧
      ∀ t, (a.prekey.prekeyId, t) ∈ s.replaced → now < t + thirtyDays) ∧
    (a.prekey.kind ≠ 1 → now < a.prekey.notAfter + twoDays) := by
  simp only [nodeStep, nodeOp] at h
  split at h
  · rename_i s' e hr
    simp only [Option.some.injEq, NodeOut.event.injEq] at h
    subst h
    obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp hr)
    have hm := (findPrekey_some hA.pk).1
    obtain ⟨h1, h2, h3⟩ := T10_prekey_key_deadlines now s a.prekey hm
    refine ⟨hm, fun o ho => ?_, h2, h3⟩
    obtain ⟨o', ho', he, -⟩ := housekeep_own now s o ho
    rw [← he]
    exact h1 o' ho'
  · cases h

/-- T10 (spec "Security Considerations", "Recovery from compromise":
    "confidentiality is therefore restored without any action, once the
    exposed prekeys have expired"). Every Sealed Message that an honest node
    sends at time `now` is encrypted to a prekey whose `not_after` is later
    than `now`: once a prekey has expired, no honest sender encrypts to it,
    whatever Bundle it holds. (Until then it can:
    `Limit_exposed_prekey_served_until_expiry`.) -/
theorem T10_sends_only_to_unexpired (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (op : NodeOp) {N : Bytes} {ct : Nat} {c : Bytes} {b : BundleBody} {r : PrekeyRecord}
    {q : Nat} {M : Bytes} (h : (nodeStep C rl now s op).2 = some (.sealed N ct c b r q M)) :
    now < r.notAfter := by
  have hf := (nodeStep_facts C rl now s op).out
  rw [h] at hf
  obtain ⟨hb, hr, -⟩ := hf
  simp only [housekeep, List.mem_filterMap] at hb
  obtain ⟨x, -, hp⟩ := hb
  have h1 := pruneBundle_fresh hp
  have h2 := (pruneBundle_some hp).2.2
  simp only at h1 h2
  rw [hr]
  unfold selectPrekey
  cases ho : b.oneTimePrekey with
  | none => exact h1
  | some o =>
    simp only
    split
    · exact h1
    · exact h2 o ho

/-! ## T10.8: no Fetch for a revoked Node Identifier -/

/-- "No Fetch is outstanding for a revoked Node Identifier." -/
def FetchOk (s : State) : Prop := ∀ N, s.retired N = some .revoked → N ∉ s.pendingFetches

/-- T10 (spec "A node MUST NOT send a Fetch for a revoked Node Identifier"). -/
theorem T10_no_fetch_for_revoked (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (N : Bytes)
    (h : s.retired N = some .revoked) :
    nodeStep C rl now s (.fetch N) = (housekeep now s, none) := by
  have h' : (housekeep now s).retired N = some .revoked := h
  simp only [nodeStep, nodeOp, h', ↓reduceIte]

/-- T10 (no Fetch stays outstanding for a revoked identifier; spec "A node MUST NOT send
    a Fetch for a revoked Node Identifier", "considers every Fetch for `N` no
    longer outstanding"). In any sequence of operations of a node that starts
    with no Fetch outstanding for a revoked Node Identifier (for example with
    no Fetch at all), the node never has a Fetch outstanding for a revoked
    Node Identifier: its own one included. -/
theorem T10_no_outstanding_fetch_for_revoked (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), FetchOk s → FetchOk (nodeRun C rl s ops).1
  | [], _, h => h
  | (now, op) :: rest, s, h => by
    rw [nodeRun_cons]
    exact T10_no_outstanding_fetch_for_revoked C rl rest _
      ((nodeStep_facts C rl now s op).fetch h)

/-! ## T10.9: the node applies its own Retirement messages to its own state -/

/-- A message with claim `c` "does not change the status" `st` exactly when
    the join of `st` and `c` is `st`. -/
theorem nextStatus_none_iff {c : RetClaim} {st : Option RetStatus} :
    nextStatus c st = none ↔ joinStatus st c = st := by
  unfold joinStatus
  cases h : nextStatus c st with
  | none => simp
  | some st' =>
    simp only [reduceCtorEq, false_iff]
    exact (nextStatus_mono h).2.2

/-- A message that does not change a status does not change any later one. -/
theorem nextStatus_none_join {c c' : RetClaim} {st : Option RetStatus}
    (h : nextStatus c st = none) : nextStatus c (joinStatus st c') = none := by
  rw [nextStatus_none_iff] at h ⊢
  rw [joinStatus_comm, h]

theorem recordOwn_own_status (C : Crypto) (s : State) (c : RetClaim) :
    (recordOwn C s c).retired (s.ownId C) = joinStatus (s.retired (s.ownId C)) c := by
  rcases recordOwn_cases C s c with ⟨hn, h⟩ | ⟨st, hn, h⟩ <;> rw [h] <;> simp [joinStatus, hn]

/-- "Before a node sends a Retirement message for its own identity key to any
    party, it applies the message to its own state … It does so for each
    Retirement message that it sends": no Retirement message that the node has
    sent (`sent`, the copies it keeps) would change the status that the node
    records for its own Node Identifier. -/
def OwnApplied (C : Crypto) (s : State) : Prop :=
  ∀ x ∈ s.sent, nextStatus x.1 (s.retired (s.ownId C)) = none

theorem ownApplied_fresh {s : State} (h : s.sent = []) : OwnApplied C s := by
  intro x hx; rw [h] at hx; cases hx

theorem ownApplied_congr {s t : State} (hI : OwnApplied C s) (hid : t.ownId C = s.ownId C)
    (hret : t.retired = s.retired) (hsent : t.sent = s.sent) : OwnApplied C t := by
  intro x hx
  rw [hid, hret]
  exact hI x (hsent ▸ hx)

theorem ownApplied_record {s t : State} (hI : OwnApplied C s) (c : RetClaim)
    (hid : t.ownId C = s.ownId C) (hret : t.retired = (recordOwn C s c).retired)
    (hsent : ∀ x ∈ t.sent, x ∈ s.sent ∨ x.1 = c) : OwnApplied C t := by
  intro x hx
  rw [hid, hret, recordOwn_own_status]
  rcases hsent x hx with h | h
  · exact nextStatus_none_join (hI x h)
  · rw [h]; exact nextStatus_none_iff.mpr (joinStatus_idem _ _)

theorem recv_sent {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) : s'.sent = s.sent := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hr⟩
  · obtain ⟨-, rfl⟩ := receive_iff.mp hs
    unfold acceptState
    cases a.retirement with
    | none => rfl
    | some p => rfl
  · obtain ⟨rfl, -⟩ := processBundle_some hb
    rfl
  · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    rfl

theorem nodeOp_ownApplied (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (hI : OwnApplied C s) : OwnApplied C (nodeOp C rl now s op).1 := by
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e h
      obtain ⟨h1, h2, -⟩ := recv_facts h
      have hid : s'.ownId C = s.ownId C := by simp only [State.ownId, h1, h2]
      have hI' : OwnApplied C s' := by
        intro x hx
        rw [recv_sent h] at hx
        rw [hid]
        rcases T9_every_change_is_a_join h (s.ownId C) with e | ⟨M', c, -, e⟩
        · rw [e]; exact hI x hx
        · rw [e]; exact nextStatus_none_join (hI x hx)
      exact ownApplied_congr hI' rfl rfl rfl
    · exact hI
  | fetch N => simp only [nodeOp]; split <;> first | exact hI | exact ownApplied_congr hI rfl rfl rfl
  | dropFetch N => exact ownApplied_congr hI rfl rfl rfl
  | discard N => exact ownApplied_congr hI rfl rfl rfl
  | forgetUsed => exact ownApplied_congr hI rfl rfl rfl
  | genSigned rand na =>
    simp only [nodeOp]; split <;> first | exact hI | exact ownApplied_congr hI rfl rfl rfl
  | genOneTime rand na =>
    simp only [nodeOp]; split <;> first | exact hI | exact ownApplied_congr hI rfl rfl rfl
  | publish ids =>
    simp only [nodeOp]
    split
    · split <;> exact hI
    · exact hI
  | send N ct content rand =>
    simp only [nodeOp]
    split
    · split
      · exact ownApplied_congr hI rfl rfl rfl
      · exact hI
    · exact hI
  | presign => simp only [nodeOp]; split <;> first | exact hI | exact ownApplied_congr hI rfl rfl rfl
  | signSuccessor X nid => simp only [nodeOp]; split <;> exact hI
  | deleteKey => exact ownApplied_congr hI rfl rfl rfl
  | wipe =>
    simp only [nodeOp]
    split
    · split
      · exact ownApplied_congr hI rfl rfl rfl
      · exact hI
    · exact hI
  | revoke =>
    simp only [nodeOp]
    split
    · rename_i M hM
      obtain ⟨f1, f2, -⟩ := recordOwn_frame C s .revoke
      refine ownApplied_record hI .revoke (by simp only [State.ownId, f1, f2]) rfl ?_
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr rfl
    · exact hI
  | rotate ns newSk newPk be =>
    simp only [nodeOp]
    split
    · obtain ⟨f1, f2, -⟩ := recordOwn_frame C s
        (.rotate ns.toByte (nodeId C ns newPk) (C.sha256 (newPk ++
          signSuccessor C s.suite (s.ownId C) ns newSk (nodeId C ns newPk))))
      have hid : ∀ t : State, t.suite = s.suite → t.ikPk = s.ikPk → t.ownId C = s.ownId C := by
        intro t e1 e2; unfold State.ownId; rw [e1, e2]
      refine ownApplied_record hI _ (hid _ f1 f2) rfl ?_
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr rfl
    · exact hI
  | resend i =>
    simp only [nodeOp]
    split
    · obtain ⟨f1, f2, -, -, -, -, f7⟩ := recordOwn_frame C s .revoke
      exact ownApplied_record hI .revoke (by simp only [State.ownId, f1, f2]) rfl
        (fun x hx => Or.inl (by rw [← f7]; exact hx))
    · rename_i ns nn hh M hM
      split
      · obtain ⟨-, -, -, -, -, -, f7⟩ := recordOwn_frame C s (.rotate ns nn hh)
        refine ownApplied_record hI (.rotate ns nn hh) ?_ rfl
          (fun x hx => Or.inl (by rw [← f7]; exact hx))
        obtain ⟨f1, f2, -⟩ := recordOwn_frame C s (.rotate ns nn hh)
        simp only [State.ownId, f1, f2]
      · exact hI
    · exact hI

theorem housekeep_ownApplied (now : Nat) {s : State} (hI : OwnApplied C s) :
    OwnApplied C (housekeep now s) :=
  ownApplied_congr hI rfl rfl rfl

/-- T10 (spec "Before a node sends a Retirement message for its own identity
    key to any party, it applies the message to its own state … for each
    Retirement message that it sends"). In any sequence of operations of a
    node that starts with every message it sent applied (for example a node
    that has sent none), the retirement table of the node stays in agreement
    with every Retirement message it has sent: none of them would change the
    status of its own Node Identifier. -/
theorem T10_own_messages_applied (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), OwnApplied C s →
      OwnApplied C (nodeRun C rl s ops).1
  | [], _, h => h
  | (now, op) :: rest, s, h => by
    rw [nodeRun_cons]
    exact T10_own_messages_applied C rl rest _
      (nodeOp_ownApplied C rl now _ op (housekeep_ownApplied now h))

/-- T10 (spec "a Retirement message for its own Node Identifier that it accepts
    under the rules above was not sent by the node"). If a node whose sent
    messages are applied (`OwnApplied`, kept by `T10_own_messages_applied`)
    finds that a Retirement message for its own Node Identifier passes rules
    1–3, received directly or in a Retirement Notice, then the claim of that
    message is the claim of no Retirement message that the node sent: it is
    not a Revocation if the node sent a Revocation, and it conflicts with the
    Rotation that the node sent. So the rule "MUST treat its identity private
    key as exposed" is applied only to messages of another origin. -/
theorem T10_own_retirement_accepted {s : State} (hI : OwnApplied C s) {via : Option Bytes}
    {M : Bytes} {st : RetStatus} (h : checkRetirement C s via M = some (s.ownId C, st)) :
    ∃ c, parseRetirement C s.supports s.suite M = some (s.ownId C, c) ∧
      ∀ x ∈ s.sent, x.1 ≠ c := by
  obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp h
  refine ⟨c, hp, fun x hx e => ?_⟩
  have := hI x hx
  rw [e, hn] at this
  cases this

/-- T10 (the node's own message comes back). A node rejects every Retirement
    message that has the claim of a message it sent for its own key (the
    copy itself, returned by a relay in answer to a Fetch or carried in a
    Retirement Notice, or the same Rotation signed again), so it does not
    treat its key as exposed because of it. -/
theorem T10_own_copy_rejected {s : State} (hI : OwnApplied C s) {via : Option Bytes}
    {M M' : Bytes} {c : RetClaim} (hs : (c, M') ∈ s.sent)
    (hp : parseRetirement C s.supports s.suite M = some (s.ownId C, c)) :
    checkRetirement C s via M = none := by
  cases h : checkRetirement C s via M with
  | none => rfl
  | some r =>
    obtain ⟨N, st⟩ := r
    obtain ⟨c', hp', -, hn⟩ := checkRetirement_some.mp h
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    have := hI _ hs
    simp only at this hn
    rw [hn] at this
    cases this

/-- T10 (a Rotation that conflicts with the node's own). If a node has its own
    Node Identifier rotated (for example by the Rotation that it sent) and
    receives a valid Rotation for it that conflicts with the recorded one, it
    accepts it: its own Node Identifier becomes revoked and the node treats
    its identity private key as exposed. If it had sent a Rotation of its
    own, it can then send its copy again
    (`T10_exposed_owner_resends_own_rotation`). -/
theorem T10_conflicting_own_rotation {now : Nat} {s : State} {M : Bytes} {ns ns' : Nat}
    {nn nn' h h' : Bytes} (hst : s.retired (s.ownId C) = some (.rotated ns nn h))
    (hM : parseRetirement C s.supports s.suite M = some (s.ownId C, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    receive C rl now s M = some (applyRetirement C now s (s.ownId C) .revoked,
      .retirement (s.ownId C) .revoked) ∧
    (applyRetirement C now s (s.ownId C) .revoked).retired (s.ownId C) = some .revoked ∧
    ∃ o, (applyRetirement C now s (s.ownId C) .revoked).own = some o ∧ o.exposed = true := by
  obtain ⟨h1, h2⟩ := T9_equivocation_revokes (rl := rl) (now := now) hst hM hne
  refine ⟨h1, h2, ownExposed now s.own, by simp [applyRetirement], ?_⟩
  cases s.own <;> rfl

/-! ## T10.10: the copies of the Retirement messages that the node sent
    (spec "Node State": "the Retirement messages that it has sent for its own
    identity key") -/

/-- The Retirement message of an output is in the list of the state. -/
def SentHas (s : State) : NodeOut → Prop
  | .revocation M => (RetClaim.revoke, M) ∈ s.sent
  | .rotation ns nn h M => (RetClaim.rotate ns nn h, M) ∈ s.sent
  | _ => True

theorem SentHas.mono {s t : State} (h : ∀ x ∈ s.sent, x ∈ t.sent) {o : NodeOut}
    (ho : SentHas s o) : SentHas t o := by
  cases o <;> first | trivial | exact h _ ho

theorem nodeOp_sent (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    (∀ x ∈ s.sent, x ∈ (nodeOp C rl now s op).1.sent) ∧
    ∀ out, (nodeOp C rl now s op).2 = some out → SentHas (nodeOp C rl now s op).1 out := by
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e h
      exact ⟨fun x hx => by rw [recv_sent h]; exact hx, fun out ho => by cases ho; trivial⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | revoke =>
    simp only [nodeOp]
    split
    · refine ⟨fun x hx => List.mem_append_left _ hx, fun out ho => ?_⟩
      cases ho
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | rotate ns newSk newPk be =>
    simp only [nodeOp]
    split
    · refine ⟨fun x hx => List.mem_append_left _ hx, fun out ho => ?_⟩
      cases ho
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | resend i =>
    simp only [nodeOp]
    split
    · rename_i M hM
      obtain ⟨-, -, -, -, -, -, f7⟩ := recordOwn_frame C s .revoke
      refine ⟨fun x hx => by rw [← f7] at hx; exact hx, fun out ho => ?_⟩
      cases ho
      show _ ∈ (recordOwn C s .revoke).sent
      rw [f7]
      exact List.mem_of_getElem? hM
    · rename_i ns nn hh M hM
      obtain ⟨-, -, -, -, -, -, f7⟩ := recordOwn_frame C s (.rotate ns nn hh)
      split
      · refine ⟨fun x hx => by rw [f7]; exact hx, fun out ho => ?_⟩
        cases ho
        show _ ∈ (recordOwn C s (.rotate ns nn hh)).sent
        rw [f7]
        exact List.mem_of_getElem? hM
      · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | fetch N =>
    simp only [nodeOp]
    split
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
  | dropFetch N => exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | discard N => exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | forgetUsed => exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
  | genSigned rand na =>
    simp only [nodeOp]
    split
    · exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | genOneTime rand na =>
    simp only [nodeOp]
    split
    · exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | publish ids =>
    simp only [nodeOp]
    split
    · split
      · exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
      · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | send N ct content rand =>
    simp only [nodeOp]
    split
    · split
      · exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
      · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | presign =>
    simp only [nodeOp]
    split <;> exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | signSuccessor X nid =>
    simp only [nodeOp]
    split
    · exact ⟨fun x hx => hx, fun out ho => by cases ho; trivial⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | deleteKey => exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
  | wipe =>
    simp only [nodeOp]
    split
    · split <;> exact ⟨fun x hx => hx, fun out ho => by cases ho⟩
    · exact ⟨fun x hx => hx, fun out ho => by cases ho⟩

/-- T10 (spec "keeps a copy of each"; "Node State"). In any sequence of
    operations, the node keeps the copies it has, and every Revocation or
    Rotation that it sends is, at the end, among the Retirement messages that
    its state lists as sent, with its claim. -/
theorem T10_sent_kept (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State),
      (∀ x ∈ s.sent, x ∈ (nodeRun C rl s ops).1.sent) ∧
      ∀ y ∈ (nodeRun C rl s ops).2, SentHas (nodeRun C rl s ops).1 y.2
  | [], _ => ⟨fun _ h => h, fun y hy => by cases hy⟩
  | (now, op) :: rest, s => by
    rw [nodeRun_cons]
    obtain ⟨h1, h2⟩ := nodeOp_sent C rl now (housekeep now s) op
    obtain ⟨i1, i2⟩ := T10_sent_kept C rl rest (nodeStep C rl now s op).1
    refine ⟨fun x hx => i1 x (h1 x hx), fun y hy => ?_⟩
    simp only [List.mem_append, Option.mem_toList] at hy
    rcases hy with hy | hy
    · cases ho : (nodeStep C rl now s op).2 with
      | none => rw [ho] at hy; cases hy
      | some out =>
        rw [ho] at hy
        cases hy
        exact SentHas.mono i1 (h2 out ho)
    · exact i2 y hy

/-! ## T10.11: a node that accepts a Retirement message for its own key
    (spec "Processing a Retirement Message": "if the node has sent a Rotation
    of its own, it SHOULD send the copy that it kept again"; "Retiring One's
    Own Identity Key": "MUST NOT send that one after it has sent or accepted a
    Revocation for the key") -/

theorem housekeep_own_fields (now : Nat) (s : State) (o : OwnRet) (ho : s.own = some o) :
    ∃ o1, (housekeep now s).own = some o1 ∧ o1.successor = o.successor ∧
      o1.sentRevocation = o.sentRevocation ∧ o1.exposed = o.exposed := by
  simp only [housekeep, ho, Option.map_some]
  split
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨o, rfl, rfl, rfl, rfl⟩

theorem receiveDetailed_of_receive_retirement {now : Nat} {p p' : State} {M N : Bytes}
    {st : RetStatus} (hrcv : receive C rl now p M = some (p', .retirement N st)) :
    receiveDetailed C rl now p M = some (p', .retirement N st) := by
  unfold receive at hrcv
  cases hx : receiveDetailed C rl now p M with
  | none => rw [hx] at hrcv; cases hrcv
  | some q =>
    rw [hx] at hrcv
    obtain ⟨p1, p2⟩ := q
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrcv
    obtain ⟨e1, e2⟩ := hrcv
    subst e1
    cases p2 with
    | retirement N' st' =>
      simp only [Event.outcome, Outcome.retirement.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      rfl
    | sealed a => simp [Event.outcome] at e2
    | bundle N' b => simp [Event.outcome] at e2

theorem mayResendRotation_accepted {p : State} (h : p.acceptedRevocation = true) (ns : Nat)
    (nn hh : Bytes) : mayResendRotation p ns nn hh = false := by
  unfold mayResendRotation
  cases p.own <;> simp [h]

/-- A Retirement message for its own Node Identifier is what the node keeps
    as accepted: the event is an accepted Retirement message for it, received
    as a message of its own or in a Retirement Notice. -/
theorem acceptedOwn_some {s : State} {M : Bytes} {e : Event} {p : RetClaim × Bytes}
    (h : acceptedOwn C s M e = some p) :
    (∃ st, e = .retirement (s.ownId C) st) ∨
    (∃ a st, e = .sealed a ∧ a.retirement = some (s.ownId C, st)) := by
  cases e with
  | retirement N st =>
    simp only [acceptedOwn] at h
    split at h
    · rename_i hN; exact Or.inl ⟨st, by rw [hN]⟩
    · cases h
  | sealed a =>
    simp only [acceptedOwn] at h
    split at h
    · rename_i N st hret
      split at h
      · rename_i hN; exact Or.inr ⟨a, st, rfl, by rw [hret, hN]⟩
      · cases h
    · cases h
  | bundle N b => simp [acceptedOwn] at h

theorem foreignRevocation_iff {s : State} {M : Bytes} {e : Event} :
    foreignRevocation C s M e = true ↔ ∃ R, acceptedOwn C s M e = some (.revoke, R) := by
  unfold foreignRevocation
  split
  · rename_i R h; simp [h]
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨R, h⟩
    exact hn R h

/-- A node that accepts a Retirement message for its own Node Identifier has
    retired its key from then on. -/
theorem recv_accepted_own_retires {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    {p : RetClaim × Bytes} (h : receiveDetailed C rl now s M = some (s', e))
    (hf : acceptedOwn C s M e = some p) : s'.own ≠ none := by
  rcases acceptedOwn_some hf with ⟨st, rfl⟩ | ⟨a, st, rfl, hret⟩
  · rcases receiveDetailed_cases h with ⟨a, e0, -⟩ | ⟨N, b, e0, -⟩ | ⟨N, st', e0, hr⟩
    · cases e0
    · cases e0
    · simp only [Event.retirement.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
      simp [applyRetirement]
  · have hs := receiveDetailed_sealed_iff.mp h
    obtain ⟨-, rfl⟩ := receive_iff.mp hs
    rw [acceptState_own, hret]
    simp

/-- A node's own retirement record changes, on receiving, only when it
    accepts a Retirement message for its own Node Identifier ("its own Node
    Identifier" is the Node Identifier of the identity key whose state is
    used). -/
theorem recv_own_unchanged {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e))
    (h1 : ∀ st, e ≠ .retirement (s.ownId C) st)
    (h2 : ∀ a st, e = .sealed a → a.retirement ≠ some (s.ownId C, st)) : s'.own = s.own := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hr⟩
  · obtain ⟨-, rfl⟩ := receive_iff.mp hs
    rw [acceptState_own]
    split
    · rename_i N st hret
      split
      · rename_i hN
        exact absurd (by rw [hret, hN]) (h2 a st rfl)
      · rfl
    · rfl
  · obtain ⟨rfl, -⟩ := processBundle_some hb
    rfl
  · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    simp only [applyRetirement]
    split
    · rename_i hN
      exact absurd (by rw [hN]) (h1 st)
    · rfl

/-- The state of a node after it has accepted, as a message of type 0x06, a
    Rotation for its own Node Identifier that conflicts with the one recorded
    there: its own Node Identifier is revoked, and the message is kept. -/
theorem nodeStep_recv_conflicting_rotation {now : Nat} {s : State} {M : Bytes} {ns ns' : Nat}
    {nn nn' h h' : Bytes} (hst : s.retired (s.ownId C) = some (.rotated ns nn h))
    (hM : parseRetirement C s.supports s.suite M = some (s.ownId C, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    (nodeStep C rl now s (.recv M)).1
      = { applyRetirement C now (housekeep now s) ((housekeep now s).ownId C) .revoked with
          accepted := s.accepted ++ [(.rotate ns' nn' h', M)] } := by
  have hst' : (housekeep now s).retired ((housekeep now s).ownId C) = some (.rotated ns nn h) := hst
  have hM' : parseRetirement C (housekeep now s).supports (housekeep now s).suite M
      = some ((housekeep now s).ownId C, .rotate ns' nn' h') := hM
  obtain ⟨hrcv, -, -⟩ := T10_conflicting_own_rotation (rl := rl) (now := now) hst' hM' hne
  have hrd := receiveDetailed_of_receive_retirement hrcv
  have hpar : parseRetirement C (fun _ => true) (housekeep now s).suite M
      = some ((housekeep now s).ownId C, .rotate ns' nn' h') :=
    parseRetirement_of_sup (sup' := fun _ => true) rfl hM'
  have hacc : acceptedOwn C (housekeep now s) M
      (.retirement ((housekeep now s).ownId C) .revoked) = some (.rotate ns' nn' h', M) := by
    simp [acceptedOwn, ownMessageIn, hpar]
  simp only [nodeStep, nodeOp, hrd, hacc, Option.toList_some]
  rfl

/-- The state of a node after it has accepted, as a message of type 0x05, a
    Revocation for its own Node Identifier. -/
theorem nodeStep_recv_own_revocation {now : Nat} {s : State} {M : Bytes}
    (hM : parseRetirement C s.supports s.suite M = some (s.ownId C, .revoke))
    (hst : s.retired (s.ownId C) ≠ some .revoked)
    (hkl : s.keyless = false ∨ (s.retired (s.ownId C)).isSome = true) :
    (nodeStep C rl now s (.recv M)).1
      = { applyRetirement C now (housekeep now s) ((housekeep now s).ownId C) .revoked with
          accepted := s.accepted ++ [(.revoke, M)] } ∧
    (nodeStep C rl now s (.recv M)).2
      = some (.event (.retirement (s.ownId C) .revoked)) := by
  have hM' : parseRetirement C (housekeep now s).supports (housekeep now s).suite M
      = some ((housekeep now s).ownId C, .revoke) := hM
  have hst' : (housekeep now s).retired ((housekeep now s).ownId C) ≠ some .revoked := hst
  have hcn : concernedBy C (housekeep now s) none ((housekeep now s).ownId C) = true := by
    rcases hkl with hkl | hkl
    · exact concernedBy_own hkl
    · exact concernedBy_iff.mpr (Or.inl (by simp [State.concerned, housekeep, State.ownId] at hkl ⊢; simp [hkl]))
  obtain ⟨hrcv, -⟩ := T9_revocation_revokes (rl := rl) (now := now) hM' hcn hst'
  have hrd := receiveDetailed_of_receive_retirement hrcv
  have hpar : parseRetirement C (fun _ => true) (housekeep now s).suite M
      = some ((housekeep now s).ownId C, .revoke) :=
    parseRetirement_of_sup (sup' := fun _ => true) rfl hM'
  have hacc : acceptedOwn C (housekeep now s) M
      (.retirement ((housekeep now s).ownId C) .revoked) = some (.revoke, M) := by
    simp [acceptedOwn, ownMessageIn, hpar]
  constructor
  · simp only [nodeStep, nodeOp, hrd, hacc, Option.toList_some]
    rfl
  · simp only [nodeStep, nodeOp, hrd]
    rfl

/-- T10 (the node knows that it accepted a Revocation for its own key). When
    a node accepts a message that is, or carries in a Retirement Notice, a
    Revocation for its own Node Identifier, it keeps it, and it has retired
    its key. -/
theorem T10_accepted_revocation_noted (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (M : Bytes) (e : Event) (hacc : (nodeStep C rl now s (.recv M)).2 = some (.event e))
    (hf : foreignRevocation C (housekeep now s) M e = true) :
    (nodeStep C rl now s (.recv M)).1.acceptedRevocation = true ∧
    (nodeStep C rl now s (.recv M)).1.own ≠ none := by
  obtain ⟨R, hR⟩ := foreignRevocation_iff.mp hf
  simp only [nodeStep, nodeOp] at hacc ⊢
  cases hrd : receiveDetailed C rl now (housekeep now s) M with
  | none => rw [hrd] at hacc; cases hacc
  | some p =>
    obtain ⟨s', e'⟩ := p
    rw [hrd] at hacc
    simp only [Option.some.injEq, NodeOut.event.injEq] at hacc
    subst hacc
    simp only [State.acceptedRevocation, hR, Option.toList_some, hasRevocation_append]
    exact ⟨by simp [hasRevocation], recv_accepted_own_retires hrd hR⟩

/-- T10 (spec "MUST NOT send that one after it has … accepted a Revocation for
    the key"). After a node has accepted a message that is, or carries, a
    Revocation for its own Node Identifier, it sends no Rotation for that key
    in any later sequence of operations, directly or in a Retirement Notice. -/
theorem T10_no_rotation_after_accepted_revocation (C : Crypto) (rl : RateLimit) (now : Nat)
    (s : State) (M : Bytes) (e : Event)
    (hacc : (nodeStep C rl now s (.recv M)).2 = some (.event e))
    (hf : foreignRevocation C (housekeep now s) M e = true) (ops : List (Nat × NodeOp)) :
    ∀ y ∈ (nodeRun C rl (nodeStep C rl now s (.recv M)).1 ops).2, ∀ ns nn hh,
      y.2.ownClaim C s ≠ some (.rotate ns nn hh) := by
  obtain ⟨h1, h2⟩ := T10_accepted_revocation_noted C rl now s M e hacc hf
  intro y hy ns nn hh hc
  cases ho : (nodeStep C rl now s (.recv M)).1.own with
  | none => exact h2 ho
  | some o =>
    exact T10_no_rotation_once_revoked C rl ops _ o ho (Or.inr h1) y hy ns nn hh
      ((ownClaim_step C rl now s (.recv M) _).trans hc)

/-- T10 (a Revocation for its own key that reaches the node as a message of
    type 0x05). A node whose own Node Identifier is not revoked and that
    receives a valid Revocation for it accepts it, keeps it, treats its key
    as exposed, and from then on sends no Rotation for that key. -/
theorem T10_own_revocation_accepted {now : Nat} {s : State} {M : Bytes}
    (hM : parseRetirement C s.supports s.suite M = some (s.ownId C, .revoke))
    (hst : s.retired (s.ownId C) ≠ some .revoked) (hkl : s.keyless = false)
    (ops : List (Nat × NodeOp)) :
    (nodeStep C rl now s (.recv M)).2 = some (.event (.retirement (s.ownId C) .revoked)) ∧
    (nodeStep C rl now s (.recv M)).1.accepted = s.accepted ++ [(.revoke, M)] ∧
    (∃ o, (nodeStep C rl now s (.recv M)).1.own = some o ∧ o.exposed = true) ∧
    ∀ y ∈ (nodeRun C rl (nodeStep C rl now s (.recv M)).1 ops).2, ∀ ns nn hh,
      y.2.ownClaim C s ≠ some (.rotate ns nn hh) := by
  obtain ⟨hstep, hout⟩ := nodeStep_recv_own_revocation (rl := rl) (now := now) hM hst (Or.inl hkl)
  have hpar : parseRetirement C (fun _ => true) (housekeep now s).suite M
      = some ((housekeep now s).ownId C, .revoke) :=
    parseRetirement_of_sup (sup' := fun _ => true) rfl hM
  have hfor : foreignRevocation C (housekeep now s) M
      (.retirement ((housekeep now s).ownId C) .revoked) = true := by
    simp [foreignRevocation, acceptedOwn, ownMessageIn, hpar]
  refine ⟨hout, by rw [hstep], ?_,
    T10_no_rotation_after_accepted_revocation C rl now s M _ hout hfor ops⟩
  rw [hstep]
  refine ⟨ownExposed now (housekeep now s).own, by simp [applyRetirement], ?_⟩
  cases (housekeep now s).own <;> rfl

/-- T10 (spec "it SHOULD send the copy that it kept again, as a message of
    type 0x06"). A node that has sent a Rotation of its own (claim `ns`, `nn`,
    `h`; the copy `R1` is at position `i` of the messages it sent), has sent
    no Revocation and has accepted none, can send that copy again, whether
    or not it treats its key as exposed, and whether or not it still holds
    the key. -/
theorem T10_first_rotation_resent (C : Crypto) (rl : RateLimit) (t : Nat) (s : State)
    {o : OwnRet} {i ns : Nat} {nn h R1 : Bytes} (ho : s.own = some o)
    (hs : o.successor = some (ns, nn, h)) (hr : o.sentRevocation = false)
    (ha : s.acceptedRevocation = false) (hi : s.sent[i]? = some (.rotate ns nn h, R1)) :
    (nodeStep C rl t s (.resend i)).2 = some (.rotation ns nn h R1) := by
  obtain ⟨o1, ho1, hs1, hr1, -⟩ := housekeep_own_fields t s o ho
  have ha' : (housekeep t s).acceptedRevocation = false := ha
  have hrs : mayResendRotation (housekeep t s) ns nn h = true := by
    unfold mayResendRotation
    rw [ho1]
    simp [hr1, hr, hs1, hs, ha']
  have hi' : (housekeep t s).sent[i]? = some (.rotate ns nn h, R1) := hi
  simp only [nodeStep, nodeOp, hi', hrs, ↓reduceIte]

/-- T10 (spec "otherwise, if the node has sent a Rotation of its own, it
    SHOULD send the copy that it kept again … The node does not send the
    Rotation that it accepted"). A node that has sent its Rotation (claim
    `ns`, `nn`, `h`: recorded as its own status; the copy `R1` is at position
    `i`), has sent no Revocation and accepted none, and that receives a valid
    Rotation `M` for its own Node Identifier that conflicts with it: accepts
    `M` and treats its key as exposed (`T10_conflicting_own_rotation`); can
    then send `R1` again, alone, with or without its identity private key;
    and in no later sequence of operations sends a Rotation with the claim of
    `M`, directly or in a Retirement Notice. -/
theorem T10_exposed_owner_resends_own_rotation {now t : Nat} {s : State} {M R1 : Bytes}
    {o : OwnRet} {i ns ns' : Nat} {nn nn' h h' : Bytes} (ho : s.own = some o)
    (hs : o.successor = some (ns, nn, h)) (hr : o.sentRevocation = false)
    (ha : s.acceptedRevocation = false)
    (hst : s.retired (s.ownId C) = some (.rotated ns nn h))
    (hi : s.sent[i]? = some (.rotate ns nn h, R1))
    (hM : parseRetirement C s.supports s.suite M = some (s.ownId C, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    (∃ o', (nodeStep C rl now s (.recv M)).1.own = some o' ∧ o'.exposed = true) ∧
    (nodeStep C rl t (nodeStep C rl now s (.recv M)).1 (.resend i)).2
      = some (.rotation ns nn h R1) ∧
    ∀ (ops : List (Nat × NodeOp)),
      ∀ y ∈ (nodeRun C rl (nodeStep C rl now s (.recv M)).1 ops).2,
        y.2.ownClaim C s ≠ some (.rotate ns' nn' h') := by
  obtain ⟨o1, ho1, hs1, hr1, -⟩ := housekeep_own_fields now s o ho
  have hstep := nodeStep_recv_conflicting_rotation (rl := rl) (now := now) hst hM hne
  have hown : (applyRetirement C now (housekeep now s) ((housekeep now s).ownId C) .revoked).own
      = some { o1 with exposed := true } := by
    simp [applyRetirement, ho1, ownExposed]
  have hown' : (nodeStep C rl now s (.recv M)).1.own = some { o1 with exposed := true } := by
    rw [hstep]; exact hown
  have ha' : hasRevocation s.accepted = false := ha
  refine ⟨⟨_, hown', rfl⟩, ?_, ?_⟩
  · refine T10_first_rotation_resent C rl t _ hown' (hs1.trans hs) (hr1.trans hr) ?_ ?_
    · rw [hstep]
      simp [State.acceptedRevocation, hasRevocation_append, hasRevocation, ha']
    · rw [hstep]; exact hi
  · intro ops y hy hc
    have := T10_only_first_rotation C rl ops _ _ hown' y hy ns' nn' h'
      ((ownClaim_step C rl now s (.recv M) _).trans hc)
    have e : (ns, nn, h) = (ns', nn', h') := Option.some.inj ((hs1.trans hs).symm.trans this)
    cases e
    exact hne ⟨rfl, rfl, rfl⟩

/-- T10 (spec "A node MUST NOT sign a Rotation for an identity key when it has
    reason to believe that the private key has been exposed"; Security
    Considerations: "a node does not sign a Rotation for a key that may be
    exposed"). A node that believes its key exposed, or that has retired it
    (by a message that it sent, or by accepting one that it did not send),
    signs no Rotation: the operation is refused. -/
theorem T10_no_rotation_signed_when_exposed (C : Crypto) (rl : RateLimit) (now : Nat)
    (s : State) (ns : Suite) (newSk newPk : Bytes) (be : Bool) (h : be = true ∨ s.own ≠ none) :
    nodeStep C rl now s (.rotate ns newSk newPk be) = (housekeep now s, none) := by
  have hm : mayRotate (housekeep now s) be = false := by
    rcases h with h | h
    · simp [mayRotate, h]
    · have : (housekeep now s).own ≠ none := fun e => h ((housekeep_own_none now s).mp e)
      cases ho : (housekeep now s).own with
      | none => exact absurd ho this
      | some o => simp [mayRotate, ho]
  simp only [nodeStep, nodeOp, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## T10.12: what the node keeps decides what it may send again
    (spec "Node State": "the Retirement messages for this identity key that
    it has sent, and those that it has accepted, with the time at which it
    first sent or accepted one") -/

/-- The node's own retirement record agrees with the Retirement messages that
    it has sent: it has sent none before it retires its key; "Revocation
    sent" is "there is a Revocation among them"; the successor it named is
    the claim of the first Rotation among them. -/
def OwnRecord (s : State) : Prop :=
  match s.own with
  | none => s.sent = []
  | some o => o.sentRevocation = hasRevocation s.sent ∧ o.successor = firstRotation s.sent

theorem OwnRecord.congr {s t : State} (h : OwnRecord s) (h1 : t.own = s.own)
    (h2 : t.sent = s.sent) : OwnRecord t := by
  unfold OwnRecord at h ⊢
  rw [h1, h2]
  exact h

theorem OwnRecord.exposed {now : Nat} {s t : State} (h : OwnRecord s)
    (h1 : t.own = some (ownExposed now s.own)) (h2 : t.sent = s.sent) : OwnRecord t := by
  unfold OwnRecord at h ⊢
  rw [h1, h2]
  cases ho : s.own with
  | none =>
    rw [ho] at h
    simp [ownExposed, h, hasRevocation, firstRotation]
  | some o =>
    rw [ho] at h
    exact h

theorem ownRecord_fresh {s : State} (h1 : s.own = none) (h2 : s.sent = []) : OwnRecord s := by
  unfold OwnRecord
  rw [h1]
  exact h2

theorem housekeep_ownRecord (now : Nat) {s : State} (h : OwnRecord s) :
    OwnRecord (housekeep now s) := by
  unfold OwnRecord at h ⊢
  cases ho : s.own with
  | none =>
    rw [ho] at h
    simp only [housekeep, ho, Option.map_none]
    exact h
  | some o =>
    rw [ho] at h
    simp only [housekeep, ho, Option.map_some]
    split <;> exact h

theorem nodeOp_ownRecord (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp)
    (h : OwnRecord s) : OwnRecord (nodeOp C rl now s op).1 := by
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e hrec
      obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := recv_facts hrec
      have hs' : s'.sent = s.sent := recv_sent hrec
      have hI' : OwnRecord s' := by
        rcases h9 with h9 | h9
        · exact h.congr h9 hs'
        · exact h.exposed (now := now) h9 hs'
      exact hI'.congr rfl rfl
    · exact h
  | fetch N => simp only [nodeOp]; split <;> first | exact h | exact h.congr rfl rfl
  | dropFetch N => exact h.congr rfl rfl
  | discard N => exact h.congr rfl rfl
  | forgetUsed => exact h.congr rfl rfl
  | genSigned rand na => simp only [nodeOp]; split <;> first | exact h | exact h.congr rfl rfl
  | genOneTime rand na => simp only [nodeOp]; split <;> first | exact h | exact h.congr rfl rfl
  | publish ids =>
    simp only [nodeOp]
    split
    · split <;> exact h
    · exact h
  | send N ct content rand =>
    simp only [nodeOp]
    split
    · split
      · exact h.congr rfl rfl
      · exact h
    · exact h
  | presign => simp only [nodeOp]; split <;> first | exact h | exact h.congr rfl rfl
  | signSuccessor X nid => simp only [nodeOp]; split <;> exact h
  | deleteKey =>
    unfold OwnRecord at h ⊢
    simp only [nodeOp]
    cases ho : s.own with
    | none => rw [ho] at h; exact h
    | some o => rw [ho] at h; exact h
  | wipe =>
    simp only [nodeOp]
    split
    · rename_i o ho
      split
      · unfold OwnRecord at h ⊢
        rw [ho] at h
        exact h
      · exact h
    · exact h
  | revoke =>
    simp only [nodeOp]
    split
    · rename_i M hM
      unfold OwnRecord at h ⊢
      simp only [hasRevocation_append, firstRotation_append_revoke]
      cases ho : s.own with
      | none =>
        rw [ho] at h
        simp [h, hasRevocation, firstRotation]
      | some o =>
        rw [ho] at h
        simp [hasRevocation, h.2]
    · exact h
  | rotate ns newSk newPk be =>
    simp only [nodeOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨-, hs⟩ := mayRotate_spec hc.1
      unfold OwnRecord at h ⊢
      rw [hs] at h
      simp [h, hasRevocation, firstRotation]
    · exact h
  | resend i =>
    simp only [nodeOp]
    split
    · rename_i M hM
      obtain ⟨-, -, -, -, -, -, f7⟩ := recordOwn_frame C s .revoke
      unfold OwnRecord at h ⊢
      cases ho : s.own with
      | none =>
        rw [ho] at h
        rw [h] at hM
        simp at hM
      | some o =>
        rw [ho] at h
        have hrev : hasRevocation s.sent = true :=
          hasRevocation_iff.mpr ⟨M, List.mem_of_getElem? hM⟩
        simp only [f7]
        exact ⟨hrev.symm, h.2⟩
    · rename_i ns nn hh M hM
      split
      · obtain ⟨-, -, -, -, -, f6, f7⟩ := recordOwn_frame C s (.rotate ns nn hh)
        exact h.congr f6 f7
      · exact h
    · exact h

/-- T10 (the record that the model keeps of the node's own retirement is
    determined by the Retirement messages that the node has sent). From a
    state in which this holds (for example one in which the node has not
    retired its key and has sent nothing), it holds after every sequence of
    operations. -/
theorem T10_own_record (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), OwnRecord s → OwnRecord (nodeRun C rl s ops).1
  | [], _, h => h
  | (now, op) :: rest, s, h => by
    rw [nodeRun_cons]
    exact T10_own_record C rl rest _ (nodeOp_ownRecord C rl now _ op (housekeep_ownRecord now h))

/-- May the first Rotation among the Retirement messages `sent` be sent again,
    given those and the Retirement messages `accepted`? "MUST NOT send a
    Rotation for that key other than the first Rotation that it sent for it,
    and MUST NOT send that one after it has sent or accepted a Revocation for
    the key". -/
def resendAllowed (sent accepted : List (RetClaim × Bytes)) (ns : Nat) (nn h : Bytes) : Bool :=
  !hasRevocation sent && !hasRevocation accepted && decide (firstRotation sent = some (ns, nn, h))

/-- What sending again the `i`-th Retirement message produces, as a function
    of the Retirement messages sent and accepted. -/
def resendOut (sent accepted : List (RetClaim × Bytes)) (i : Nat) : Option NodeOut :=
  match sent[i]? with
  | some (.revoke, M) => some (.revocation M)
  | some (.rotate ns nn h, M) =>
    if resendAllowed sent accepted ns nn h then some (.rotation ns nn h M) else none
  | none => none

theorem mayResendRotation_eq {s : State} (hI : OwnRecord s) (ns : Nat) (nn h : Bytes) :
    mayResendRotation s ns nn h = resendAllowed s.sent s.accepted ns nn h := by
  unfold OwnRecord at hI
  unfold mayResendRotation resendAllowed
  cases ho : s.own with
  | none =>
    rw [ho] at hI
    simp [hI, firstRotation]
  | some o =>
    rw [ho] at hI
    simp [hI.1, hI.2, State.acceptedRevocation]

/-- T10 (spec "Node State" holds what the rule on the node's Rotation needs:
    "MUST NOT send that one after it has sent or accepted a Revocation for
    the key"; "it SHOULD send the copy that it kept again"). In every state
    that a node reaches (`T10_own_record`), what `resend` sends is a function
    of the Retirement messages for its identity key that the node has sent
    and of those that it has accepted, and of nothing else. -/
theorem T10_resend_decided_by_node_state (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (i : Nat) (hI : OwnRecord s) :
    (nodeStep C rl now s (.resend i)).2 = resendOut s.sent s.accepted i := by
  have key : ∀ ns nn h, mayResendRotation (housekeep now s) ns nn h
      = resendAllowed s.sent s.accepted ns nn h :=
    fun ns nn h => mayResendRotation_eq (housekeep_ownRecord now hI) ns nn h
  have hs : (housekeep now s).sent = s.sent := rfl
  simp only [nodeStep, nodeOp, resendOut, hs]
  cases hM : s.sent[i]? with
  | none => rfl
  | some p =>
    obtain ⟨c, M⟩ := p
    cases c with
    | revoke => rfl
    | rotate ns nn h =>
      simp only [key]
      cases resendAllowed s.sent s.accepted ns nn h <;> rfl

/-- T10 (spec "if the node can still sign a Revocation, or holds one signed in
    advance, it SHOULD send it"). A node that holds its identity private key
    can send a Revocation whatever else it has sent or accepted (for the one
    signed in advance: `T10_presigned_revocation_sent`). -/
theorem T10_keyholder_revocation_sent (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (hk : (housekeep now s).hasKey = true) :
    ∃ M, (nodeStep C rl now s .revoke).2 = some (.revocation M) := by
  have hp : (housekeep now s).presigned = s.presigned := rfl
  cases hpre : s.presigned with
  | some M =>
    exact ⟨M, (T10_presigned_revocation_sent C rl now s M hpre).1⟩
  | none =>
    rw [hpre] at hp
    exact ⟨buildRevocation C (housekeep now s).suite (housekeep now s).ikSk (housekeep now s).ikPk,
      by simp only [nodeStep, nodeOp, hp, hk, ↓reduceIte]⟩

/-! ## T10.8: an upper bound on the lifetime of every prekey -/

theorem receiveDetailed_prekeys_sub {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M : Bytes} {e : Event} (h : receiveDetailed C rl now s M = some (s', e)) :
    ∀ p ∈ s'.prekeys, p ∈ s.prekeys := by
  intro p hp
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hr⟩
  · obtain ⟨-, rfl⟩ := receive_iff.mp hs
    rw [acceptState_prekeys] at hp
    exact (deleteOneTime_sublist _ _ _).subset hp
  · obtain ⟨rfl, -⟩ := processBundle_some hb
    exact hp
  · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    exact hp

theorem recordOwn_prekeys (C : Crypto) (s : State) (c : RetClaim) :
    (recordOwn C s c).prekeys = s.prekeys := by
  unfold recordOwn; split <;> rfl

/-- Every prekey that an operation leaves the node holding was held before,
    or was generated by this operation (which then outputs its kind and id),
    with a `not_after` at most 29 days after the time of the operation. -/
theorem nodeOp_prekeys (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    ∀ p ∈ (nodeOp C rl now s op).1.prekeys, p ∈ s.prekeys ∨
      ((nodeOp C rl now s op).2 = some (.prekey p.kind p.prekeyId) ∧
        p.notAfter ≤ now + twentyNineDays) := by
  intro p hp
  cases op with
  | recv M =>
    simp only [nodeOp] at hp ⊢
    split at hp
    · rename_i s' e h
      exact Or.inl (receiveDetailed_prekeys_sub h p hp)
    · exact Or.inl hp
  | genSigned rand na =>
    simp only [nodeOp] at hp ⊢
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact Or.inl hp
      · right
        refine ⟨?_, hc.2⟩
        simp [hc]
    · exact Or.inl hp
  | genOneTime rand na =>
    simp only [nodeOp] at hp ⊢
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact Or.inl hp
      · right
        refine ⟨?_, hc.2⟩
        simp [hc]
    · exact Or.inl hp
  | _ =>
    left
    simp only [nodeOp] at hp
    repeat' split at hp
    all_goals first
      | exact hp
      | simp_all [recordOwn_prekeys]

theorem housekeep_prekeys_sub (now : Nat) (s : State) : ∀ p ∈ (housekeep now s).prekeys, p ∈ s.prekeys := by
  intro p hp
  simp only [housekeep] at hp
  split at hp
  · cases hp
  · exact (List.mem_filter.mp hp).1

/-- T10 (spec "Prekeys": "MUST NOT give one a `not_after` more than 29 days in
    the future" for one-time prekeys; the signed prekey `not_after` is bounded
    in the same way here, and its private key deleted no later than 30 days
    after it). In every run of a node, every prekey that the node holds at the
    end and did not hold at the start was generated at a time `g` of the run
    (the run outputs its kind and id at `g`), with a `not_after` at most 29 days
    after `g`. -/
theorem T10_prekey_generated_bounded (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), ∀ p ∈ (nodeRun C rl s ops).1.prekeys,
      p ∈ s.prekeys ∨ ∃ g, (g, NodeOut.prekey p.kind p.prekeyId) ∈ (nodeRun C rl s ops).2 ∧
        p.notAfter ≤ g + twentyNineDays
  | [], _, p, hp => Or.inl hp
  | (now, op) :: rest, s, p, hp => by
    rw [nodeRun_cons] at hp ⊢
    rcases T10_prekey_generated_bounded C rl rest _ p hp with h | ⟨g, hg, hb⟩
    · rcases nodeOp_prekeys C rl now (housekeep now s) op p h with h' | ⟨ho, hb⟩
      · exact Or.inl (housekeep_prekeys_sub now s p h')
      · right
        refine ⟨now, ?_, hb⟩
        simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff]
        exact Or.inl ⟨_, ho, rfl⟩
    · exact Or.inr ⟨g, List.mem_append_right _ hg, hb⟩

/-- T10 (no prekey private key without a deadline counted from its
    generation). In every run of a node that starts without prekeys, at any
    later time `now` at which the node does anything, every prekey private key
    that it still holds was generated at a time `g` of the run with: a one-time
    prekey, `now < g + 31 days` (29 days of validity, then at most 2 days;
    "at most 31 days after it was generated"); a signed prekey,
    `now < g + 59 days` (29 days of validity, then at most 30 days). -/
theorem T10_prekey_lifetime_bounded (C : Crypto) (rl : RateLimit) (ops : List (Nat × NodeOp))
    (s : State) (hs : s.prekeys = []) (now : Nat) :
    ∀ p ∈ (housekeep now (nodeRun C rl s ops).1).prekeys,
      ∃ g, (g, NodeOut.prekey p.kind p.prekeyId) ∈ (nodeRun C rl s ops).2 ∧
        (p.kind = 1 → now < g + twentyNineDays + thirtyDays) ∧
        (p.kind ≠ 1 → now < g + twentyNineDays + twoDays) := by
  intro p hp
  have hd := T10_prekey_key_deadlines now (nodeRun C rl s ops).1 p hp
  rcases T10_prekey_generated_bounded C rl ops s p (housekeep_prekeys_sub now _ p hp) with h | ⟨g, hg, hb⟩
  · rw [hs] at h; cases h
  · refine ⟨g, hg, fun hk => ?_, fun hk => ?_⟩
    · have := (hd.2.1 hk).1; omega
    · have := hd.2.2 hk; omega

/-! ## T10.9: every Rotation of its own key that a node sends is one it signed -/

def NodeOp.isRotate : NodeOp → Bool
  | .rotate .. => true
  | _ => false

theorem recordOwn_sent (C : Crypto) (s : State) (c : RetClaim) :
    (recordOwn C s c).sent = s.sent := (recordOwn_frame C s c).2.2.2.2.2.2

/-- Where the Rotations among the node's kept copies come from: a copy kept
    after an operation was kept before, or the operation is `rotate` and
    sends it (the node signs it in that operation). A Rotation that an
    operation sends is a kept copy, or the operation is `rotate`. -/
theorem nodeOp_rot_origin (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    (∀ ns nn hh M, (RetClaim.rotate ns nn hh, M) ∈ (nodeOp C rl now s op).1.sent →
      (RetClaim.rotate ns nn hh, M) ∈ s.sent ∨
      ((nodeOp C rl now s op).2 = some (.rotation ns nn hh M) ∧ op.isRotate = true)) ∧
    (∀ ns nn hh M, (nodeOp C rl now s op).2 = some (.rotation ns nn hh M) →
      (RetClaim.rotate ns nn hh, M) ∈ s.sent ∨ op.isRotate = true) := by
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e h
      refine ⟨fun ns nn hh M hm => Or.inl ?_, fun ns nn hh M ho => by cases ho⟩
      have := recv_sent h
      simp only at hm
      rw [this] at hm; exact hm
    · exact ⟨fun ns nn hh M hm => Or.inl hm, fun ns nn hh M ho => by cases ho⟩
  | revoke =>
    simp only [nodeOp]
    split
    · refine ⟨fun ns nn hh M hm => Or.inl ?_, fun ns nn hh M ho => by cases ho⟩
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
        or_false] at hm
      exact hm
    · exact ⟨fun ns nn hh M hm => Or.inl hm, fun ns nn hh M ho => by cases ho⟩
  | rotate ns newSk newPk be =>
    simp only [nodeOp]
    split
    · refine ⟨fun ns' nn hh M hm => ?_, fun ns nn hh M ho => Or.inr rfl⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · left; exact hm
      · right
        simp only [Prod.mk.injEq, RetClaim.rotate.injEq] at hm
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hm
        exact ⟨rfl, rfl⟩
    · exact ⟨fun ns nn hh M hm => Or.inl hm, fun ns nn hh M ho => by cases ho⟩
  | resend i =>
    simp only [nodeOp]
    split
    · rename_i M0 hM
      refine ⟨fun ns nn hh M hm => Or.inl ?_, fun ns nn hh M ho => by cases ho⟩
      simp only at hm
      rw [recordOwn_sent] at hm; exact hm
    · rename_i ns nn hh M0 hM
      split
      · refine ⟨fun ns' nn' hh' M hm => Or.inl ?_, fun ns' nn' hh' M ho => Or.inl ?_⟩
        · rw [recordOwn_sent] at hm; exact hm
        · simp only [Option.some.injEq, NodeOut.rotation.injEq] at ho
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
          exact List.mem_of_getElem? hM
      · exact ⟨fun ns nn hh M hm => Or.inl hm, fun ns nn hh M ho => by cases ho⟩
    · exact ⟨fun ns nn hh M hm => Or.inl hm, fun ns nn hh M ho => by cases ho⟩
  | _ =>
    constructor
    · intro ns nn hh M hm
      left
      simp only [nodeOp] at hm
      repeat' split at hm
      all_goals first | exact hm | simp_all
    · intro ns nn hh M ho
      simp only [nodeOp] at ho
      repeat' split at ho
      all_goals simp_all

end Pqsm
