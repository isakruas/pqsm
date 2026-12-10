/-
  T12 (relay that forgets): one-time prekeys at a relay that uses the
  permission "it MAY forget the `prekey_id` of a one-time prekey after its
  `not_after`" (spec "Relay Behavior").

  `T8_relay_one_time_once` says that a relay that never forgets hands out each
  `prekey_id` of a node at most once. A relay that forgets can hand out the
  same `prekey_id` twice, when the owner publishes it again after the relay
  forgot it (`#eval` in `Axioms.lean`). What remains true is proved here: the
  second Bundle is sent after the `not_after` of the record in the first.
-/
import Pqsm.Theorems.RelayRetirement

namespace Pqsm

/-- Invariant of one relay entry at time `now`: every stored one-time prekey
    is remembered with its `not_after` or is expired, and of two stored
    one-time prekeys with the same `prekey_id` the earlier one is expired. -/
def OtpInv (now : Nat) (e : RelayEntry) : Prop :=
  (∀ r ∈ e.oneTime, (r.prekeyId, r.notAfter) ∈ e.everStored ∨ r.notAfter < now) ∧
  e.oneTime.Pairwise (fun r1 r2 => r1.prekeyId = r2.prekeyId → r1.notAfter < now)

/-- A one-time prekey (`id`, `na`) that was handed out: it is still remembered
    and no stored one-time prekey has its `prekey_id`, or it is expired. -/
def Gone (now : Nat) (e : RelayEntry) (id na : Nat) : Prop :=
  ((id, na) ∈ e.everStored ∧ ∀ r ∈ e.oneTime, r.prekeyId ≠ id) ∨ na < now

theorem OtpInv.mono {t now : Nat} {e : RelayEntry} (h : OtpInv t e) (ht : t ≤ now) :
    OtpInv now e :=
  ⟨fun r hr => (h.1 r hr).imp id (fun hlt => Nat.lt_of_lt_of_le hlt ht),
   h.2.imp (fun hab heq => Nat.lt_of_lt_of_le (hab heq) ht)⟩

theorem addOneTime_otp (valid : PrekeyRecord → Bool) (now : Nat) :
    ∀ (rs otps : List PrekeyRecord) (ever : List (Nat × Nat)),
    (∀ r ∈ otps, (r.prekeyId, r.notAfter) ∈ ever ∨ r.notAfter < now) →
    otps.Pairwise (fun r1 r2 => r1.prekeyId = r2.prekeyId → r1.notAfter < now) →
    (∀ r ∈ (addOneTime valid rs (otps, ever)).1,
      (r.prekeyId, r.notAfter) ∈ (addOneTime valid rs (otps, ever)).2 ∨ r.notAfter < now) ∧
    (addOneTime valid rs (otps, ever)).1.Pairwise
      (fun r1 r2 => r1.prekeyId = r2.prekeyId → r1.notAfter < now)
  | [], _, _, hK, hP => ⟨hK, hP⟩
  | r :: rs, otps, ever, hK, hP => by
    simp only [addOneTime]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hc
      refine addOneTime_otp valid now rs _ _ ?_ ?_
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hK x hx).imp (fun h => List.mem_cons_of_mem _ h) id
        · rw [List.mem_singleton.mp hx]; exact Or.inl List.mem_cons_self
      · rw [List.pairwise_append]
        refine ⟨hP, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb heq
        rw [List.mem_singleton.mp hb] at heq
        rcases hK a ha with h | h
        · exact absurd (List.mem_map.mpr ⟨_, h, heq⟩) hc.2
        · exact h
    · exact addOneTime_otp valid now rs _ _ hK hP

theorem addOneTime_gone (valid : PrekeyRecord → Bool) (id na : Nat) :
    ∀ (rs otps : List PrekeyRecord) (ever : List (Nat × Nat)),
    (id, na) ∈ ever → (∀ r ∈ otps, r.prekeyId ≠ id) →
    (id, na) ∈ (addOneTime valid rs (otps, ever)).2 ∧
    ∀ r ∈ (addOneTime valid rs (otps, ever)).1, r.prekeyId ≠ id
  | [], _, _, hm, hno => ⟨hm, hno⟩
  | r :: rs, otps, ever, hm, hno => by
    simp only [addOneTime]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hc
      refine addOneTime_gone valid id na rs _ _ (List.mem_cons_of_mem _ hm) ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hno x hx
      · rw [List.mem_singleton.mp hx]
        intro heq
        exact hc.2 (List.mem_map.mpr ⟨_, hm, heq.symm⟩)
    · exact addOneTime_gone valid id na rs _ _ hm hno

/-! ## What one message does to the one-time prekeys of an entry -/

theorem relayFetch_otp_shape (now : Nat) (R : Relay) (s : Suite) (n : Bytes) (s' : Suite)
    (n' : Bytes) :
    ((relayFetch now R s n).1.store s' n').everStored = (R.store s' n').everStored ∧
    ((relayFetch now R s n).1.store s' n').oneTime.Sublist (R.store s' n').oneTime := by
  have hf : (List.filter (fun r => decide (now < r.notAfter)) (R.store s n).oneTime).Sublist
      (R.store s n).oneTime := List.filter_sublist
  simp only [relayFetch]
  split
  · split
    · split
      · rw [update_store]; split
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, List.nil_sublist _⟩
        · exact ⟨rfl, List.Sublist.refl _⟩
      · rename_i o rest hfr
        rw [update_store]; split
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
          rw [hfr] at hf
          exact ⟨rfl, (List.sublist_cons_self o rest).trans hf⟩
        · exact ⟨rfl, List.Sublist.refl _⟩
    · rw [update_store]; split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, hf⟩
      · exact ⟨rfl, List.Sublist.refl _⟩
  · rw [update_store]; split
    · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, hf⟩
    · exact ⟨rfl, List.Sublist.refl _⟩

theorem relayRetire_otp_shape (C : Crypto) (R : Relay) (s : Suite) (body : Body) (M : Bytes)
    (s' : Suite) (n' : Bytes) :
    ((relayRetire C R s body M).store s' n').everStored = (R.store s' n').everStored ∧
    ((relayRetire C R s body M).store s' n').oneTime.Sublist (R.store s' n').oneTime := by
  unfold relayRetire
  split
  · exact ⟨rfl, List.Sublist.refl _⟩
  · simp only
    split
    · exact ⟨rfl, List.Sublist.refl _⟩
    · rw [update_store]; split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, List.nil_sublist _⟩
      · exact ⟨rfl, List.Sublist.refl _⟩

theorem relaySealed_otp_shape (R : Relay) (s : Suite) (rcv M : Bytes) (s' : Suite) (n' : Bytes) :
    ((relaySealed now R s rcv M).1.store s' n').everStored = (R.store s' n').everStored ∧
    ((relaySealed now R s rcv M).1.store s' n').oneTime.Sublist (R.store s' n').oneTime := by
  unfold relaySealed
  simp only
  split
  · exact ⟨rfl, List.Sublist.refl _⟩
  · rw [update_store]; split
    · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, List.Sublist.refl _⟩
    · exact ⟨rfl, List.Sublist.refl _⟩

/-- One message at a relay either only removes one-time prekeys of an entry
    and keeps what is remembered, or (a Publish) adds one-time prekeys by
    `addOneTime`. -/
theorem relayStep_otp_shape (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite)
    (n : Bytes) :
    (((relayStep C now R M).1.store s n).everStored = (R.store s n).everStored ∧
      ((relayStep C now R M).1.store s n).oneTime.Sublist (R.store s n).oneTime) ∨
    (∃ valid rs,
      ((relayStep C now R M).1.store s n).oneTime
        = (addOneTime valid rs ((R.store s n).oneTime, (R.store s n).everStored)).1 ∧
      ((relayStep C now R M).1.store s n).everStored
        = (addOneTime valid rs ((R.store s n).oneTime, (R.store s n).everStored)).2) := by
  simp only [relayStep]
  split
  · simp only [relayPublish]
    split
    · exact Or.inl ⟨rfl, List.Sublist.refl _⟩
    · rw [update_store]
      split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
        exact Or.inr ⟨_, _, rfl, rfl⟩
      · exact Or.inl ⟨rfl, List.Sublist.refl _⟩
  · rw [relayAnswer_fst]
    split
    · exact Or.inl ⟨rfl, List.Sublist.refl _⟩
    · exact Or.inl (relayFetch_otp_shape now R _ _ s n)
  · exact Or.inl (relayRetire_otp_shape C R _ _ M s n)
  · exact Or.inl (relayRetire_otp_shape C R _ _ M s n)
  · exact Or.inl (relaySealed_otp_shape R _ _ M s n)
  · exact Or.inl ⟨rfl, List.Sublist.refl _⟩

theorem relayRecv_cases (C : Crypto) (via : Transport) (now : Nat) (R : Relay) (M : Bytes) :
    relayRecv C via now R M = (R, none) ∨ relayRecv C via now R M = relayStep C now R M := by
  unfold relayRecv
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem relayRecv_otp_shape (C : Crypto) (via : Transport) (now : Nat) (R : Relay) (M : Bytes)
    (s : Suite) (n : Bytes) :
    (((relayRecv C via now R M).1.store s n).everStored = (R.store s n).everStored ∧
      ((relayRecv C via now R M).1.store s n).oneTime.Sublist (R.store s n).oneTime) ∨
    (∃ valid rs,
      ((relayRecv C via now R M).1.store s n).oneTime
        = (addOneTime valid rs ((R.store s n).oneTime, (R.store s n).everStored)).1 ∧
      ((relayRecv C via now R M).1.store s n).everStored
        = (addOneTime valid rs ((R.store s n).oneTime, (R.store s n).everStored)).2) := by
  rcases relayRecv_cases C via now R M with h | h
  · rw [h]; exact Or.inl ⟨rfl, List.Sublist.refl _⟩
  · rw [h]; exact relayStep_otp_shape C now R M s n

theorem otpInv_recv (C : Crypto) (via : Transport) {t now : Nat} {R : Relay} (M : Bytes)
    (hI : ∀ s n, OtpInv t (R.store s n)) (ht : t ≤ now) :
    ∀ s n, OtpInv now ((relayRecv C via now R M).1.store s n) := by
  intro s n
  have h := (hI s n).mono ht
  rcases relayRecv_otp_shape C via now R M s n with ⟨he, hsub⟩ | ⟨valid, rs, h1, h2⟩
  · exact ⟨fun r hr => he ▸ h.1 r (hsub.subset hr), h.2.sublist hsub⟩
  · rw [OtpInv, h1, h2]
    exact addOneTime_otp valid now rs _ _ h.1 h.2

theorem gone_recv (C : Crypto) (via : Transport) {t now : Nat} {R : Relay} (M : Bytes)
    {s : Suite} {n : Bytes} {id na : Nat}
    (h : Gone t (R.store s n) id na) (ht : t ≤ now) :
    Gone now ((relayRecv C via now R M).1.store s n) id na := by
  rcases h with ⟨hm, hno⟩ | hlt
  · rcases relayRecv_otp_shape C via now R M s n with ⟨he, hsub⟩ | ⟨valid, rs, h1, h2⟩
    · exact Or.inl ⟨he ▸ hm, fun r hr => hno r (hsub.subset hr)⟩
    · rw [Gone, h1, h2]
      exact Or.inl (addOneTime_gone valid id na rs _ _ hm hno)
  · exact Or.inr (Nat.lt_of_lt_of_le hlt ht)

theorem otpInv_forget {t now : Nat} {R : Relay} (sel : Suite → Bytes → Nat → Bool)
    (hI : ∀ s n, OtpInv t (R.store s n)) (ht : t ≤ now) :
    ∀ s n, OtpInv now ((relayForget now sel R).store s n) := by
  intro s n
  have h := (hI s n).mono ht
  refine ⟨fun r hr => ?_, h.2⟩
  rcases h.1 r hr with hm | hlt
  · by_cases hx : r.notAfter < now
    · exact Or.inr hx
    · refine Or.inl (List.mem_filter.mpr ⟨hm, ?_⟩)
      simp [hx]
  · exact Or.inr hlt

theorem gone_forget {t now : Nat} {R : Relay} (sel : Suite → Bytes → Nat → Bool)
    {s : Suite} {n : Bytes} {id na : Nat}
    (h : Gone t (R.store s n) id na) (ht : t ≤ now) :
    Gone now ((relayForget now sel R).store s n) id na := by
  rcases h with ⟨hm, hno⟩ | hlt
  · by_cases hx : na < now
    · exact Or.inr hx
    · refine Or.inl ⟨List.mem_filter.mpr ⟨hm, ?_⟩, hno⟩
      simp [hx]
  · exact Or.inr (Nat.lt_of_lt_of_le hlt ht)

/-! ## A Bundle with a one-time prekey -/

theorem relayFetch_bundle_otp (now : Nat) (R : Relay) (s : Suite) (n : Bytes) {b : BundleBody}
    {o : PrekeyRecord} (h : (relayFetch now R s n).2 = some b) (ho : b.oneTimePrekey = some o) :
    (R.store s n).oneTime.filter (fun r => decide (now < r.notAfter))
      = o :: ((relayFetch now R s n).1.store s n).oneTime ∧
    ((relayFetch now R s n).1.store s n).everStored = (R.store s n).everStored := by
  simp only [relayFetch] at h
  split at h
  · rename_i sp hsp
    split at h
    · rename_i hlt
      split at h
      · cases h; cases ho
      · rename_i o' rest hfr
        cases h; cases ho
        simp [relayFetch, hsp, hlt, hfr, update_store]
    · cases h
  · cases h

/-- A Bundle that a relay sends with a one-time prekey `o`: it is sent now, `o`
    was the first unexpired one-time prekey stored, the others stay, and what
    the relay remembers does not change. -/
theorem relayRecv_bundle_otp (C : Crypto) (via : Transport) (now : Nat) (R : Relay) (M : Bytes)
    {t : Nat} {s : Suite} {n : Bytes} {b : BundleBody} {o : PrekeyRecord}
    (h : (relayRecv C via now R M).2 = some (t, s, n, .bundle b))
    (ho : b.oneTimePrekey = some o) :
    t = now ∧
    (R.store s n).oneTime.filter (fun r => decide (now < r.notAfter))
      = o :: ((relayRecv C via now R M).1.store s n).oneTime ∧
    ((relayRecv C via now R M).1.store s n).everStored = (R.store s n).everStored := by
  rcases relayRecv_cases C via now R M with hc | hc
  · rw [hc] at h; cases h
  · rw [hc] at h ⊢
    cases hd : decodeMessage R.supported M with
    | none => simp [relayStep, hd] at h
    | some m =>
      obtain ⟨hdr, body⟩ := m
      cases body with
      | fetch f =>
        simp only [relayStep, hd] at h ⊢
        rw [relayAnswer_fst]
        by_cases hn : (R.store hdr.suite f.nodeId).retStatus.isSome = true
        · simp [relayAnswer, hn] at h
        · simp only [relayAnswer, hn, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hb : (relayFetch now R hdr.suite f.nodeId).2 with
          | none => simp [hb] at h
          | some b' =>
            simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              RelayOutput.bundle.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨rfl, relayFetch_bundle_otp _ R _ _ hb ho⟩
      | sealed sb =>
        simp only [relayStep, hd] at h
        unfold relaySealed at h
        simp only at h
        split at h <;> simp at h
      | _ => simp [relayStep, hd] at h

/-- After a Bundle with the one-time prekey `o` is sent, `o` is `Gone`; and
    `o` was not expired. -/
theorem gone_handout (C : Crypto) (via : Transport) {t0 now : Nat} {R : Relay} (M : Bytes)
    {t : Nat} {s : Suite} {n : Bytes} {b : BundleBody} {o : PrekeyRecord}
    (hI : OtpInv t0 (R.store s n)) (ht : t0 ≤ now)
    (h : (relayRecv C via now R M).2 = some (t, s, n, .bundle b))
    (ho : b.oneTimePrekey = some o) :
    t = now ∧ now < o.notAfter ∧
    Gone now ((relayRecv C via now R M).1.store s n) o.prekeyId o.notAfter := by
  obtain ⟨rfl, hf, he⟩ := relayRecv_bundle_otp C via now R M h ho
  have hI' := hI.mono ht
  have hmem : o ∈ (R.store s n).oneTime.filter (fun r => decide (t < r.notAfter)) := by
    rw [hf]; exact List.mem_cons_self
  obtain ⟨hin, hfresh⟩ := List.mem_filter.mp hmem
  have hfresh' : t < o.notAfter := by simpa using hfresh
  have hP := hI'.2.sublist (List.filter_sublist (p := fun r => decide (t < r.notAfter)))
  rw [hf, List.pairwise_cons] at hP
  refine ⟨rfl, hfresh', Or.inl ⟨?_, ?_⟩⟩
  · rw [he]
    rcases hI'.1 o hin with hm | hlt
    · exact hm
    · exact absurd hlt (Nat.lt_asymm hfresh')
  · intro r hr heq
    exact Nat.lt_asymm hfresh' (hP.1 r hr heq.symm)

/-! ## Runs -/

/-- Once `(id, na)` is `Gone` for `(s, n)`, every later Bundle for `(s, n)`
    with a one-time prekey `id` is sent after `na`. -/
theorem run_gone (C : Crypto) (s : Suite) (n : Bytes) (id na : Nat) :
    ∀ (evs : List RelayEvent) (R : Relay) (t : Nat),
    Gone t (R.store s n) id na → (∀ e ∈ evs, t ≤ e.time) →
    evs.Pairwise (fun a b => a.time ≤ b.time) →
    ∀ y ∈ (relayRunE C R evs).2.filterMap bundleOut, y.2.1 = s → y.2.2.1 = n →
      ∀ o, y.2.2.2.oneTimePrekey = some o → o.prekeyId = id → na < y.1
  | [], _, _, _, _, _ => by simp [relayRunE]
  | .msg via now M :: rest, R, t, hG, ht, hp => by
    have htn : t ≤ now := ht _ List.mem_cons_self
    rw [List.pairwise_cons] at hp
    have ih := run_gone C s n id na rest (relayRecv C via now R M).1 now
      (gone_recv C via M hG htn) (fun e he => hp.1 e he) hp.2
    intro y hy
    simp only [relayRunE, List.filterMap_append, List.mem_append] at hy
    rcases hy with hy | hy
    · intro hs hn o ho hid
      cases hr : (relayRecv C via now R M).2 with
      | none => rw [hr] at hy; simp at hy
      | some x =>
        rw [hr] at hy
        obtain ⟨t', s', n', out⟩ := x
        cases out with
        | bundle b =>
          simp only [Option.toList_some, List.filterMap_cons, bundleOut, List.filterMap_nil,
            List.mem_singleton] at hy
          subst hy
          simp only at hs hn ho
          subst hs; subst hn
          obtain ⟨rfl, hf, -⟩ := relayRecv_bundle_otp C via now R M hr ho
          have hmem : o ∈ (R.store s' n').oneTime.filter (fun r => decide (t' < r.notAfter)) := by
            rw [hf]; exact List.mem_cons_self
          rcases hG with ⟨-, hno⟩ | hlt
          · exact absurd hid (hno o (List.mem_filter.mp hmem).1)
          · exact Nat.lt_of_lt_of_le hlt htn
        | _ => simp [bundleOut] at hy
    · exact ih y hy
  | .forget now sel :: rest, R, t, hG, ht, hp => by
    have htn : t ≤ now := ht _ List.mem_cons_self
    rw [List.pairwise_cons] at hp
    simp only [relayRunE]
    exact run_gone C s n id na rest (relayForget now sel R) now
      (gone_forget sel hG htn) (fun e he => hp.1 e he) hp.2

/-- T12 (one-time prekeys at a relay that forgets, from any state that
    satisfies the invariant). -/
theorem T12_relay_forget_one_time_from (C : Crypto) :
    ∀ (evs : List RelayEvent) (R : Relay) (t : Nat),
    (∀ s n, OtpInv t (R.store s n)) → (∀ e ∈ evs, t ≤ e.time) →
    evs.Pairwise (fun a b => a.time ≤ b.time) →
    ((relayRunE C R evs).2.filterMap bundleOut).Pairwise
      (fun x y => x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 →
        ∀ o1 o2, x.2.2.2.oneTimePrekey = some o1 → y.2.2.2.oneTimePrekey = some o2 →
          o1.prekeyId = o2.prekeyId → o1.notAfter < y.1)
  | [], _, _, _, _, _ => by simp [relayRunE]
  | .msg via now M :: rest, R, t, hI, ht, hp => by
    have htn : t ≤ now := ht _ List.mem_cons_self
    rw [List.pairwise_cons] at hp
    have ih := T12_relay_forget_one_time_from C rest (relayRecv C via now R M).1 now
      (otpInv_recv C via M hI htn) (fun e he => hp.1 e he) hp.2
    simp only [relayRunE, List.filterMap_append]
    cases hr : (relayRecv C via now R M).2 with
    | none => simpa using ih
    | some x =>
      obtain ⟨t', s', n', out⟩ := x
      cases out with
      | bundle b =>
        simp only [Option.toList_some, List.filterMap_cons, bundleOut, List.filterMap_nil,
          List.singleton_append]
        refine List.Pairwise.cons ?_ ih
        intro y hy hs hn o1 o2 ho1 ho2 hid
        simp only at hs hn ho1
        obtain ⟨-, -, hG⟩ := gone_handout C via M (hI s' n') htn hr ho1
        exact run_gone C s' n' o1.prekeyId o1.notAfter rest _ now hG (fun e he => hp.1 e he)
          hp.2 y hy hs.symm hn.symm o2 ho2 hid.symm
      | _ => exact ih
  | .forget now sel :: rest, R, t, hI, ht, hp => by
    have htn : t ≤ now := ht _ List.mem_cons_self
    rw [List.pairwise_cons] at hp
    simp only [relayRunE]
    exact T12_relay_forget_one_time_from C rest (relayForget now sel R) now
      (otpInv_forget sel hI htn) (fun e he => hp.1 e he) hp.2

/-- T12 (spec "it MAY forget the `prekey_id` of a one-time prekey after its
    `not_after`", with "A relay MUST NOT put the same one-time prekey in more
    than one Bundle"). A relay that starts empty, receives messages over any
    transports and forgets `prekey_id`s as the spec allows, at times that
    never decrease: if two Bundles (in this order) for the same suite and Node
    Identifier carry one-time prekeys with the same `prekey_id`, then the
    second Bundle is sent strictly after the `not_after` of the one-time
    prekey in the first. Since a one-time prekey in a Bundle is not expired
    (`T12_relay_forget_fresh`), an unexpired one-time prekey is never handed
    out twice. -/
theorem T12_relay_forget_one_time (C : Crypto) (sup : Suite → Bool) (evs : List RelayEvent)
    (hp : evs.Pairwise (fun a b => a.time ≤ b.time)) :
    ((relayRunE C ⟨sup, fun _ _ => RelayEntry.empty⟩ evs).2.filterMap bundleOut).Pairwise
      (fun x y => x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 →
        ∀ o1 o2, x.2.2.2.oneTimePrekey = some o1 → y.2.2.2.oneTimePrekey = some o2 →
          o1.prekeyId = o2.prekeyId → o1.notAfter < y.1) :=
  T12_relay_forget_one_time_from C evs _ 0
    (fun _ _ => ⟨fun _ hr => (by cases hr), List.Pairwise.nil⟩) (fun _ _ => Nat.zero_le _) hp

/-- T12 (expiry, relay that forgets). Every one-time prekey in a Bundle is not
    expired when the Bundle is sent, also at a relay that forgets, and
    whatever the order of the times. -/
theorem T12_relay_forget_fresh (C : Crypto) : ∀ (evs : List RelayEvent) (R : Relay),
    ∀ y ∈ (relayRunE C R evs).2.filterMap bundleOut,
      ∀ o, y.2.2.2.oneTimePrekey = some o → y.1 < o.notAfter
  | [], _ => by simp [relayRunE]
  | .msg via now M :: rest, R => by
    intro y hy
    simp only [relayRunE, List.filterMap_append, List.mem_append] at hy
    rcases hy with hy | hy
    · intro o ho
      cases hr : (relayRecv C via now R M).2 with
      | none => rw [hr] at hy; simp at hy
      | some x =>
        rw [hr] at hy
        obtain ⟨t', s', n', out⟩ := x
        cases out with
        | bundle b =>
          simp only [Option.toList_some, List.filterMap_cons, bundleOut, List.filterMap_nil,
            List.mem_singleton] at hy
          subst hy
          simp only at ho
          obtain ⟨rfl, hf, -⟩ := relayRecv_bundle_otp C via now R M hr ho
          have hmem : o ∈ (R.store s' n').oneTime.filter (fun r => decide (t' < r.notAfter)) := by
            rw [hf]; exact List.mem_cons_self
          simpa using (List.mem_filter.mp hmem).2
        | _ => simp [bundleOut] at hy
    · exact T12_relay_forget_fresh C rest _ y hy
  | .forget now sel :: rest, R => by
    simp only [relayRunE]
    exact T12_relay_forget_fresh C rest _

end Pqsm
