/-
  T8: prekey authenticity (spec "Prekey Records", "Processing a Bundle") and
  the relay's one-time prekey rule (spec "Relay Behavior").
-/
import Pqsm.Relay
import Pqsm.Receive
import Pqsm.Theorems.Parsing

namespace Pqsm

/-! ## Bundle validation -/

theorem validateBundle_some {C : Crypto} {now : Nat} {N : Bytes} {X : Suite} {M : Bytes}
    {b : BundleBody} (h : validateBundle C now N X M = some b) :
    nodeId C X b.ik = N ∧ validRecord C now X b.ik N b.signedPrekey = true ∧
    b.signedPrekey.kind = 1 ∧
    (∀ r, b.oneTimePrekey = some r → validRecord C now X b.ik N r = true ∧ r.kind = 2) := by
  unfold validateBundle at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨msg, -, h⟩ := h
  split at h
  · rename_i bb _
    simp only [Option.bind_eq_some_iff, check_eq_some, pure] at h
    obtain ⟨u, hcond, hb⟩ := h
    cases hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := hcond
    refine ⟨h1, h2, h3, ?_⟩
    intro r hr
    rw [hr] at h4
    simpa [Bool.and_eq_true, beq_iff_eq] using h4
  · cases h

/-- T8 (prekey authenticity). Under unforgeability, every prekey accepted by
    `validateBundle` for Node Identifier `N` (signed prekey and one-time prekey)
    carries a `prekey_signed_data` — which includes the suite, `N`, the kind, the
    id, `not_after` and the public key — that was signed by the holder of the
    identity key `ik` of the Bundle, and `ik` hashes to `N`.
    Hypothesis: `Unforgeable`. -/
theorem T8_prekey_authenticity {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) {now : Nat} {N : Bytes} {X : Suite} {M : Bytes}
    {b : BundleBody} (h : validateBundle C now N X M = some b) :
    nodeId C X b.ik = N ∧
    ∀ r, (r = b.signedPrekey ∨ b.oneTimePrekey = some r) →
      signedBy X b.ik (prekeySignedData X N r) := by
  obtain ⟨hN, hsp, -, hotp⟩ := validateBundle_some h
  refine ⟨hN, ?_⟩
  have key : ∀ r, validRecord C now X b.ik N r = true → signedBy X b.ik (prekeySignedData X N r) := by
    intro r hv
    simp only [validRecord, Bool.and_eq_true] at hv
    exact hUF _ _ _ _ hv.2
  rintro r (rfl | hr)
  · exact key _ hsp
  · exact key _ (hotp r hr).1

/-- T8 (lifetimes, spec "Prekey Records"). A Bundle accepted by
    `validateBundle` at time `now` has a signed prekey with
    `now < not_after ≤ now + 2592000` and a one-time prekey (if any) with
    `now < not_after ≤ now + 2592000` (the spec now bounds both kinds), and
    all its prekey keys pass `validPublicKey`. -/
theorem T8_bundle_lifetimes {C : Crypto} {now : Nat} {N : Bytes} {X : Suite} {M : Bytes}
    {b : BundleBody} (h : validateBundle C now N X M = some b) :
    now < b.signedPrekey.notAfter ∧ b.signedPrekey.notAfter ≤ now + maxSignedLifetime ∧
    C.validPublicKey X b.signedPrekey.prekeyPk = true ∧
    ∀ r, b.oneTimePrekey = some r → now < r.notAfter ∧ C.validPublicKey X r.prekeyPk = true ∧
      r.notAfter ≤ now + maxSignedLifetime := by
  obtain ⟨-, hsp, -, hotp⟩ := validateBundle_some h
  simp only [validRecord, Bool.and_eq_true, decide_eq_true_eq] at hsp
  refine ⟨hsp.1.1.1.2, hsp.1.1.2, hsp.1.2, ?_⟩
  · intro r hr
    have := (hotp r hr).1
    simp only [validRecord, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.2, this.1.2, this.1.1.2⟩

/-- T8 (prekey authenticity, unique holder). Additionally under
    `NodeIdInjective`: for EVERY identity key whose hash is `N`, its holder
    signed the accepted prekeys (there is only one such key).
    Hypotheses: `Unforgeable`, `NodeIdInjective`. -/
theorem T8_prekey_authenticity_unique {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) (hInj : NodeIdInjective C) {now : Nat} {N : Bytes}
    {X : Suite} {M : Bytes} {b : BundleBody} (h : validateBundle C now N X M = some b) :
    ∀ ik, nodeId C X ik = N → ∀ r, (r = b.signedPrekey ∨ b.oneTimePrekey = some r) →
      signedBy X ik (prekeySignedData X N r) := by
  obtain ⟨hN, hs⟩ := T8_prekey_authenticity hUF h
  intro ik hik
  have := hInj _ _ _ (hik.trans hN.symm)
  subst this
  exact hs

/-! ## Bundles at a node: the outstanding-Fetch rule -/

/-- T8 (node, "Processing a Bundle"). A node accepts a Bundle only if it answers
    an outstanding Fetch for `N` (and it then marks that Fetch answered), and
    only if it passes `validateBundle` for `N`; hence, under unforgeability, its
    prekeys were signed by the holder of the identity key hashing to `N`.
    Hypothesis: `Unforgeable` (for the last conjunct only). -/
theorem T8_bundle_answers_fetch {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop} {rl : RateLimit}
    (hUF : Unforgeable C signedBy) {now : Nat} {s s' : State} {M N : Bytes} {b : BundleBody}
    (h : receiveDetailed C rl now s M = some (s', .bundle N b)) :
    N ∈ s.pendingFetches ∧ s'.pendingFetches = s.pendingFetches.erase N ∧
    validateBundle C now N s.suite M = some b ∧
    nodeId C s.suite b.ik = N ∧
    ∀ r, (r = b.signedPrekey ∨ b.oneTimePrekey = some r) →
      signedBy s.suite b.ik (prekeySignedData s.suite N r) := by
  obtain ⟨rfl, hN, hv, -⟩ := processBundle_some (receiveDetailed_bundle h)
  exact ⟨hN, rfl, hv, T8_prekey_authenticity hUF hv⟩

theorem receiveDetailed_bundle_header {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M N : Bytes}
    {b : BundleBody} (h : receiveDetailed C rl now s M = some (s', .bundle N b)) :
    ∃ hd body, 8 ≤ M.length ∧ (headerCodec (· == s.suite)).dec M = some (hd, body) ∧
      body.length = hd.bodyLength ∧ hd.type = .bundle := by
  obtain ⟨hd, body, h8, hh, hl, hc⟩ := receiveDetailed_cases' h
  refine ⟨hd, body, h8, hh, hl, ?_⟩
  rcases hc with ⟨_, e, -⟩ | ⟨_, _, -, ht, -⟩ | ⟨_, _, e, -⟩
  · cases e
  · exact ht
  · cases e

/-- A Bundle that was accepted for `N` is rejected by any node state of the same
    suite in which no Fetch for `N` is outstanding. -/
theorem bundle_rejected_unless_pending {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M N : Bytes}
    {b : BundleBody} (h : receiveDetailed C rl now s M = some (s', .bundle N b))
    (t : State) (hts : t.suite = s.suite) (hN : N ∉ t.pendingFetches) (now' : Nat) :
    receiveDetailed C rl now' t M = none := by
  obtain ⟨hd, body, h8, hh, hl, ht⟩ := receiveDetailed_bundle_header h
  have hp := receiveDetailed_bundle h
  obtain ⟨-, -, -⟩ := processBundle_some hp
  have hp2 : processBundle C now' t M = none := by
    unfold processBundle at hp ⊢
    simp only [bind, Option.bind_eq_some_iff] at hp
    obtain ⟨msg, hmsg, hp⟩ := hp
    rw [hts]
    simp only [bind, hmsg, Option.bind_some]
    split at hp
    · rename_i bb hbb
      simp only [Option.bind_eq_some_iff, check_eq_some, pure, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨-, -, -, -, -, -, -, hNN, -⟩ := hp
      subst hNN
      simp [check]
      intro hm; exact absurd hm hN
    · cases hp
  rw [receiveDetailed_eq (s := t) h8 (by rw [hts]; exact hh) hl]
  simp only [ht, ↓reduceIte, hp2, Option.map_none]

/-- T8 (node, "until a Bundle answering it is accepted"). If the Fetch for `N`
    was outstanding only once, the same Bundle is rejected when received again
    (at any time). -/
theorem T8_bundle_replay_rejected {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M N : Bytes}
    {b : BundleBody} (h : receiveDetailed C rl now s M = some (s', .bundle N b))
    (hOnce : N ∉ s.pendingFetches.erase N) (now' : Nat) :
    receiveDetailed C rl now' s' M = none := by
  obtain ⟨rfl, -, -⟩ := processBundle_some (receiveDetailed_bundle h)
  exact bundle_rejected_unless_pending h
    ({ s with pendingFetches := s.pendingFetches.erase N,
              bundles := s.bundles ++ [(N, b)] } : State) rfl hOnce now'

/-- T8 (node, local timeout). After the node drops the outstanding Fetch for
    `N` (`dropFetch`), and no other Fetch for `N` is outstanding, no Bundle
    answering `N` is accepted. -/
theorem T8_bundle_after_timeout {C : Crypto} {rl : RateLimit} (s : State) (N : Bytes)
    (hOnce : N ∉ (dropFetch s N).pendingFetches) (now : Nat) (M : Bytes) (t' : State)
    (b : BundleBody) : receiveDetailed C rl now (dropFetch s N) M ≠ some (t', .bundle N b) := by
  intro h
  exact hOnce (processBundle_some (receiveDetailed_bundle h)).2.1

/-- T8 (node, timeouts after acceptance). A replayed Bundle stays rejected after
    any sequence of local timeouts. -/
theorem T8_bundle_replay_rejected_after_timeouts {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M N : Bytes} {b : BundleBody} (h : receiveDetailed C rl now s M = some (s', .bundle N b))
    (hOnce : N ∉ s.pendingFetches.erase N) (drops : List Bytes) (now' : Nat) :
    receiveDetailed C rl now' (drops.foldl dropFetch s') M = none := by
  obtain ⟨rfl, -, -⟩ := processBundle_some (receiveDetailed_bundle h)
  have key : ∀ (ds : List Bytes) (t : State), t.suite = s.suite →
      N ∉ t.pendingFetches → (ds.foldl dropFetch t).suite = s.suite ∧
        N ∉ (ds.foldl dropFetch t).pendingFetches := by
    intro ds
    induction ds with
    | nil => intro t h1 h2; exact ⟨h1, h2⟩
    | cons d ds ih =>
      intro t h1 h2
      exact ih (dropFetch t d) h1 (fun hm => h2 ((List.erase_sublist).subset hm))
  obtain ⟨k1, k2⟩ := key drops ({ s with pendingFetches := s.pendingFetches.erase N,
                                          bundles := s.bundles ++ [(N, b)] } : State)
    rfl hOnce
  exact bundle_rejected_unless_pending h _ k1 k2 now'

/-- T8 (relay forwarding, spec "Relay Behavior"). A relay forwards only Sealed
    Messages that decode, unmodified, towards their `receiver`; in particular
    it rejects one whose `body_length` is below `37 + Nenc + Nt + 45 + Nik + Nsig`. -/
theorem T8_relay_forward (R : Relay) (M dst M' : Bytes) (hf : relayForward R M = some (dst, M')) :
    M' = M ∧ ∃ h sb, decodeMessage R.supported M = some ⟨h, .sealed sb⟩ ∧
      dst = sb.receiver ∧ minSealedBodyLength h.suite ≤ h.bodyLength := by
  unfold relayForward at hf
  split at hf
  · rename_i h sb hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, h, sb, hd, rfl, (T1_sealed_body_length _ _ _ _ hd).1⟩
  · cases hf

/-! ## Relay: a one-time prekey is never in two Bundles -/

def EntryInv (e : RelayEntry) : Prop :=
  (e.oneTime.map (·.prekeyId)).Nodup ∧ ∀ x ∈ e.oneTime, x.prekeyId ∈ e.everStored.map (·.1)

def RelayInv (R : Relay) : Prop := ∀ s n, EntryInv (R.store s n)

/-- Every handed-out one-time prekey id is remembered and no longer stored. -/
def LogInv (R : Relay) (log : List (Suite × Bytes × Nat)) : Prop :=
  ∀ x ∈ log, x.2.2 ∈ (R.store x.1 x.2.1).everStored.map (·.1) ∧
    x.2.2 ∉ (R.store x.1 x.2.1).oneTime.map (·.prekeyId)

/-- The one-time prekeys contained in a list of sent Bundles. -/
def otpLog (l : List (Nat × Suite × Bytes × BundleBody)) : List (Suite × Bytes × Nat) :=
  l.filterMap fun x => x.2.2.2.oneTimePrekey.map fun o => (x.2.1, x.2.2.1, o.prekeyId)

theorem addOneTime_spec (valid : PrekeyRecord → Bool) : ∀ (rs otps : List PrekeyRecord)
    (ever : List (Nat × Nat)), (otps.map (·.prekeyId)).Nodup →
    (∀ x ∈ otps, x.prekeyId ∈ ever.map (·.1)) →
    let r := addOneTime valid rs (otps, ever)
    (r.1.map (·.prekeyId)).Nodup ∧ (∀ x ∈ r.1, x.prekeyId ∈ r.2.map (·.1)) ∧
    (∀ i ∈ ever.map (·.1), i ∈ r.2.map (·.1)) ∧
    (∀ x ∈ r.1, x ∈ otps ∨ x.prekeyId ∉ ever.map (·.1))
  | [], otps, ever, h1, h2 => ⟨h1, h2, fun _ h => h, fun x hx => Or.inl hx⟩
  | r :: rs, otps, ever, h1, h2 => by
    simp only [addOneTime]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hnot : r.prekeyId ∉ ever.map (·.1) := by
        intro hm; have := List.contains_iff_mem.mpr hm; rw [hc.2] at this; cases this
      have h1' : ((otps ++ [r]).map (·.prekeyId)).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨h1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        simp only [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        intro he; exact hnot (he ▸ h2 x hx)
      have h2' : ∀ x ∈ otps ++ [r],
          x.prekeyId ∈ ((r.prekeyId, r.notAfter) :: ever).map (·.1) := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact List.mem_cons_of_mem _ (h2 x hx)
        · exact List.mem_cons_self
      obtain ⟨i1, i2, i3, i4⟩ := addOneTime_spec valid rs _ _ h1' h2'
      refine ⟨i1, i2, fun i hi => i3 i (List.mem_cons_of_mem _ hi), ?_⟩
      intro x hx
      rcases i4 x hx with hx' | hx'
      · simp only [List.mem_append, List.mem_singleton] at hx'
        rcases hx' with hx' | rfl
        · exact Or.inl hx'
        · exact Or.inr hnot
      · exact Or.inr (fun hm => hx' (List.mem_cons_of_mem _ hm))
    · exact addOneTime_spec valid rs otps ever h1 h2

theorem update_store (R : Relay) (s : Suite) (n : Bytes) (e : RelayEntry) (s' : Suite)
    (n' : Bytes) :
    (R.update s n e).store s' n' = if s' = s ∧ n' = n then e else R.store s' n' := rfl

theorem publish_inv (C : Crypto) (now : Nat) (R : Relay) (s : Suite) (p : PublishBody)
    (log : List (Suite × Bytes × Nat)) (hR : RelayInv R) (hL : LogInv R log) :
    RelayInv (relayPublish C now R s p) ∧ LogInv (relayPublish C now R s p) log := by
  simp only [relayPublish]
  generalize hnid : nodeId C s p.ik = nid
  split
  · exact ⟨hR, hL⟩
  obtain ⟨i1, i2, i3, i4⟩ := addOneTime_spec (validRecord C now s p.ik nid) p.oneTimePrekeys
    (R.store s nid).oneTime (R.store s nid).everStored (hR s nid).1 (hR s nid).2
  constructor
  · intro s' n'
    rw [update_store]
    split
    · exact ⟨i1, i2⟩
    · exact hR s' n'
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hL x hx
    rw [update_store]
    split
    · rename_i hk
      obtain ⟨e1, e2⟩ := hk
      rw [e1, e2] at hx1 hx2
      refine ⟨i3 _ hx1, ?_⟩
      intro hm
      simp only [List.mem_map] at hm
      obtain ⟨y, hy, hyid⟩ := hm
      rcases i4 y hy with hy' | hy'
      · exact hx2 (List.mem_map.mpr ⟨y, hy', hyid⟩)
      · exact hy' (hyid ▸ hx1)
    · exact ⟨hx1, hx2⟩

/-- Replacing an entry by one with fewer one-time prekeys and the same
    remembered ids preserves both invariants. -/
theorem shrink_inv (R : Relay) (s : Suite) (n : Bytes) (e' : RelayEntry)
    (log : List (Suite × Bytes × Nat))
    (hsub : e'.oneTime.Sublist (R.store s n).oneTime)
    (hever : e'.everStored = (R.store s n).everStored)
    (hR : RelayInv R) (hL : LogInv R log) :
    RelayInv (R.update s n e') ∧ LogInv (R.update s n e') log := by
  constructor
  · intro s' n'
    rw [update_store]
    split
    · obtain ⟨hnd, hev⟩ := hR s n
      exact ⟨hnd.sublist (hsub.map _), fun x hx => hever ▸ hev x (hsub.subset hx)⟩
    · exact hR s' n'
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hL x hx
    rw [update_store]
    split
    · rename_i hk
      obtain ⟨e1, e2⟩ := hk
      rw [e1, e2] at hx1 hx2
      exact ⟨hever ▸ hx1, fun hm => hx2 ((hsub.map _).subset hm)⟩
    · exact ⟨hx1, hx2⟩

theorem fetch_inv (now : Nat) (R : Relay) (s : Suite) (n : Bytes)
    (log : List (Suite × Bytes × Nat))
    (hR : RelayInv R) (hL : LogInv R log) (hN : log.Nodup) :
    let r := relayFetch now R s n
    let new := (r.2.map fun b => (now, s, n, b)).toList
    RelayInv r.1 ∧ LogInv r.1 (log ++ otpLog new) ∧ (log ++ otpLog new).Nodup := by
  simp only [relayFetch]
  have hf : (List.filter (fun r => decide (now < r.notAfter)) (R.store s n).oneTime).Sublist
      (R.store s n).oneTime := List.filter_sublist
  split
  · rename_i sp hsp
    split
    · split
      · rename_i hfr
        obtain ⟨a, b⟩ := shrink_inv R s n { R.store s n with oneTime := [] } log
          (List.nil_sublist _) rfl hR hL
        simp [otpLog]; exact ⟨a, b, hN⟩
      · rename_i o rest hfr
        rw [hfr] at hf
        have hsub : rest.Sublist (R.store s n).oneTime := (List.sublist_cons_self o rest).trans hf
        obtain ⟨a, b⟩ := shrink_inv R s n { R.store s n with oneTime := rest } log hsub rfl hR hL
        obtain ⟨hnd, hev⟩ := hR s n
        have hnd' : ((o :: rest).map (·.prekeyId)).Nodup := hnd.sublist (hf.map _)
        simp only [List.map_cons, List.nodup_cons] at hnd'
        have ho : o ∈ (R.store s n).oneTime := hf.subset List.mem_cons_self
        simp only [Option.map_some, Option.toList_some, otpLog, List.filterMap_cons,
          List.filterMap_nil]
        refine ⟨a, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact b x hx
          · rw [update_store]
            simp only [and_self, ite_true]
            exact ⟨hev o ho, hnd'.1⟩
        · rw [List.nodup_append]
          refine ⟨hN, by simp, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          exact (hL _ hx).2 (List.mem_map.mpr ⟨o, ho, rfl⟩)
    · obtain ⟨a, b⟩ := shrink_inv R s n
        { (R.store s n) with signedPrekey := none, oneTime := List.filter (fun r => decide (now < r.notAfter)) (R.store s n).oneTime }
        log hf rfl hR hL
      simp [otpLog]; exact ⟨a, b, hN⟩
  · obtain ⟨a, b⟩ := shrink_inv R s n
      { (R.store s n) with oneTime := List.filter (fun r => decide (now < r.notAfter)) (R.store s n).oneTime }
      log hf rfl hR hL
    simp [otpLog]; exact ⟨a, b, hN⟩

/-- The Bundles among the answers of `relayAnswer` are those of `relayFetch`,
    and there is none for a retired Node Identifier. -/
theorem relayAnswer_bundles (now : Nat) (R : Relay) (s : Suite) (n : Bytes) :
    (((relayAnswer now R s n).2.map fun b => (now, s, n, b)).bind bundleOut) =
      if (R.store s n).retStatus.isSome then none
      else (relayFetch now R s n).2.map fun b => (now, s, n, b) := by
  unfold relayAnswer
  split
  · rfl
  · show ((Option.map RelayOutput.bundle (relayFetch now R s n).2).map _).bind bundleOut = _
    cases (relayFetch now R s n).2 <;> rfl

theorem relayAnswer_fst (now : Nat) (R : Relay) (s : Suite) (n : Bytes) :
    (relayAnswer now R s n).1 =
      if (R.store s n).retStatus.isSome then R else (relayFetch now R s n).1 := by
  unfold relayAnswer; split <;> rfl

/-- Accepting a Retirement message deletes Prekey Records and keeps the
    remembered ids, so it preserves both invariants. -/
theorem retire_inv (C : Crypto) (R : Relay) (s : Suite) (body : Body) (M : Bytes)
    (log : List (Suite × Bytes × Nat)) (hR : RelayInv R) (hL : LogInv R log) :
    RelayInv (relayRetire C R s body M) ∧ LogInv (relayRetire C R s body M) log := by
  unfold relayRetire
  split
  · exact ⟨hR, hL⟩
  · simp only
    split
    · exact ⟨hR, hL⟩
    · exact shrink_inv R s _ _ log (List.nil_sublist _) rfl hR hL

theorem step_inv (C : Crypto) (now : Nat) (R : Relay) (M : Bytes)
    (log : List (Suite × Bytes × Nat)) (hR : RelayInv R) (hL : LogInv R log) (hN : log.Nodup) :
    let r := relayStep C now R M
    RelayInv r.1 ∧ LogInv r.1 (log ++ otpLog (r.2.bind bundleOut).toList) ∧
      (log ++ otpLog (r.2.bind bundleOut).toList).Nodup := by
  simp only [relayStep]
  split
  · rename_i h p _
    obtain ⟨a, b⟩ := publish_inv C now R h.suite p log hR hL
    simp [otpLog]; exact ⟨a, b, hN⟩
  · rename_i h f _
    simp only [relayAnswer_bundles, relayAnswer_fst]
    split
    · simp [otpLog]; exact ⟨hR, hL, hN⟩
    · exact fetch_inv now R h.suite f.nodeId log hR hL hN
  · rename_i h b _
    obtain ⟨a, b⟩ := retire_inv C R h.suite (.revocation b) M log hR hL
    simp [otpLog]; exact ⟨a, b, hN⟩
  · rename_i h b _
    obtain ⟨a, b⟩ := retire_inv C R h.suite (.rotation b) M log hR hL
    simp [otpLog]; exact ⟨a, b, hN⟩
  · rename_i h sb _
    have hb : ((relaySealed now R h.suite sb.receiver M).2.map
        fun b => (now, h.suite, sb.receiver, b)).bind bundleOut = none := by
      unfold relaySealed; simp only; split <;> rfl
    rw [hb]
    have hi : RelayInv (relaySealed now R h.suite sb.receiver M).1 ∧
        LogInv (relaySealed now R h.suite sb.receiver M).1 log := by
      unfold relaySealed; simp only
      split
      · exact ⟨hR, hL⟩
      · exact shrink_inv R _ _ _ log (List.Sublist.refl _) rfl hR hL
    simp [otpLog]; exact ⟨hi.1, hi.2, hN⟩
  · simp [otpLog]; exact ⟨hR, hL, hN⟩

theorem run_nodup (C : Crypto) : ∀ (tr : List (Nat × Bytes)) (R : Relay)
    (log : List (Suite × Bytes × Nat)), RelayInv R → LogInv R log → log.Nodup →
    (log ++ otpLog (relayRun C R tr).2).Nodup
  | [], R, log, _, _, hN => by simp [relayRun_nil, otpLog]; exact hN
  | (now, M) :: tr, R, log, hR, hL, hN => by
    obtain ⟨a, b, c⟩ := step_inv C now R M log hR hL hN
    have := run_nodup C tr _ _ a b c
    rw [relayRun_cons]
    simp only [otpLog, List.filterMap_append] at this ⊢
    simpa [List.append_assoc] using this

/-- T8 (relay). Starting from a relay with empty storage, along any trace of
    received messages (Publish, Fetch, anything else, at any times), the
    one-time prekeys included in the Bundles it sends are pairwise distinct
    (as (suite, Node Identifier, prekey_id)): the same one-time prekey is never
    included in two Bundles. No cryptographic hypothesis. (Expired one-time
    prekeys are deleted at Fetch time, but their ids stay remembered.) -/
theorem T8_relay_one_time_once (C : Crypto) (sup : Suite → Bool)
    (tr : List (Nat × Bytes)) :
    (otpLog (relayRun C ⟨sup, fun _ _ => RelayEntry.empty⟩ tr).2).Nodup := by
  have := run_nodup C tr ⟨sup, fun _ _ => RelayEntry.empty⟩ []
    (fun _ _ => ⟨by simp [RelayEntry.empty], by simp [RelayEntry.empty]⟩)
    (by simp [LogInv]) List.nodup_nil
  simpa using this

/-- T8 (relay), general form: from any relay state satisfying the storage
    invariant (stored one-time ids distinct and remembered). -/
theorem T8_relay_one_time_once_from (C : Crypto) (R : Relay) (hR : RelayInv R)
    (tr : List (Nat × Bytes)) : (otpLog (relayRun C R tr).2).Nodup := by
  have := run_nodup C tr R [] hR (by simp [LogInv]) List.nodup_nil
  simpa using this

theorem fetch_fresh (now : Nat) (R : Relay) (s : Suite) (n : Bytes) (b : BundleBody)
    (h : (relayFetch now R s n).2 = some b) :
    now < b.signedPrekey.notAfter ∧ ∀ o, b.oneTimePrekey = some o → now < o.notAfter := by
  simp only [relayFetch] at h
  split at h
  · rename_i sp hsp
    split at h
    · rename_i hlt
      split at h
      · cases h; exact ⟨hlt, fun o ho => by cases ho⟩
      · rename_i o rest hfr
        cases h
        refine ⟨hlt, fun o' ho => ?_⟩
        cases ho
        have : o ∈ List.filter (fun r => decide (now < r.notAfter)) (R.store s n).oneTime := by
          rw [hfr]; exact List.mem_cons_self
        simpa using (List.mem_filter.mp this).2
    · cases h
  · cases h

/-- T8 (relay, expiry). Every Bundle the relay sends at time `now` contains only
    Prekey Records whose `not_after` is greater than `now`. -/
theorem T8_relay_no_expired (C : Crypto) : ∀ (R : Relay) (tr : List (Nat × Bytes)),
    ∀ x ∈ (relayRun C R tr).2, x.1 < x.2.2.2.signedPrekey.notAfter ∧
      ∀ o, x.2.2.2.oneTimePrekey = some o → x.1 < o.notAfter
  | R, [] => by simp [relayRun_nil]
  | R, (now, M) :: tr => by
    intro x hx
    rw [relayRun_cons] at hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [relayStep] at hx
      split at hx
      · simp at hx
      · rename_i h f _
        simp only [relayAnswer_bundles] at hx
        split at hx
        · simp at hx
        · cases hb : (relayFetch now R h.suite f.nodeId).2 with
          | none => rw [hb] at hx; simp at hx
          | some b =>
            rw [hb] at hx
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
            subst hx
            exact fetch_fresh now R _ _ b hb
      · simp at hx
      · simp at hx
      · rename_i h sb _
        have hb : ((relaySealed now R h.suite sb.receiver M).2.map
            fun b => (now, h.suite, sb.receiver, b)).bind bundleOut = none := by
          unfold relaySealed; simp only; split <;> rfl
        rw [hb] at hx; simp at hx
      · simp at hx
    · exact T8_relay_no_expired C _ tr x hx

end Pqsm
