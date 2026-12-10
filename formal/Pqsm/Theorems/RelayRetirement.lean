/-
  T9 (relay part) and T12: retirement at a relay (spec "Relay Behavior",
  "Retirement Messages at a Relay"). No cryptographic hypothesis, except
  `T9_relay_evidence_convinces_node`, which needs none either: it relates the
  checks of a relay to the checks of a node.
-/
import Pqsm.Theorems.Retirement

namespace Pqsm

/-! ## One step, seen from one (suite, Node Identifier) -/

theorem relayPublish_entry (C : Crypto) (now : Nat) (R : Relay) (s : Suite) (p : PublishBody)
    (s' : Suite) (n' : Bytes) :
    ((relayPublish C now R s p).store s' n').retStatus = (R.store s' n').retStatus ∧
    ((relayPublish C now R s p).store s' n').retMsgs = (R.store s' n').retMsgs ∧
    ((relayPublish C now R s p).store s' n').mail = (R.store s' n').mail ∧
    ((R.store s' n').retStatus ≠ none →
      (relayPublish C now R s p).store s' n' = R.store s' n') := by
  simp only [relayPublish]
  split
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rename_i hn
    rw [update_store]
    split
    · rename_i hk
      obtain ⟨rfl, rfl⟩ := hk
      refine ⟨rfl, rfl, rfl, fun h => ?_⟩
      cases hr : (R.store s' (nodeId C s' p.ik)).retStatus with
      | none => exact absurd hr h
      | some _ => rw [hr] at hn; simp at hn
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem relayFetch_entry (now : Nat) (R : Relay) (s : Suite) (n : Bytes) (s' : Suite)
    (n' : Bytes) :
    ((relayFetch now R s n).1.store s' n').retStatus = (R.store s' n').retStatus ∧
    ((relayFetch now R s n).1.store s' n').retMsgs = (R.store s' n').retMsgs ∧
    ((relayFetch now R s n).1.store s' n').mail = (R.store s' n').mail ∧
    (¬ (s' = s ∧ n' = n) → (relayFetch now R s n).1.store s' n' = R.store s' n') := by
  simp only [relayFetch]
  split
  · split
    · split <;> (rw [update_store]; split)
      all_goals first
        | (rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, rfl, rfl, fun h => absurd ⟨rfl, rfl⟩ h⟩)
        | exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · rw [update_store]; split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, rfl, rfl, fun h => absurd ⟨rfl, rfl⟩ h⟩
      · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rw [update_store]; split
    · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, rfl, rfl, fun h => absurd ⟨rfl, rfl⟩ h⟩
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem relayAnswer_entry (now : Nat) (R : Relay) (s : Suite) (n : Bytes) (s' : Suite)
    (n' : Bytes) :
    ((relayAnswer now R s n).1.store s' n').retStatus = (R.store s' n').retStatus ∧
    ((relayAnswer now R s n).1.store s' n').retMsgs = (R.store s' n').retMsgs ∧
    ((relayAnswer now R s n).1.store s' n').mail = (R.store s' n').mail ∧
    ((R.store s' n').retStatus ≠ none →
      (relayAnswer now R s n).1.store s' n' = R.store s' n') := by
  rw [relayAnswer_fst]
  split
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rename_i hn
    obtain ⟨h1, h2, h3, h4⟩ := relayFetch_entry now R s n s' n'
    refine ⟨h1, h2, h3, fun h => h4 ?_⟩
    rintro ⟨rfl, rfl⟩
    cases hr : (R.store s' n').retStatus with
    | none => exact h hr
    | some _ => rw [hr] at hn; simp at hn

/-- A Retirement message at a relay either leaves an entry as it is, or is a
    valid Retirement message for it that changes its status. -/
theorem relayRetire_entry (C : Crypto) (R : Relay) (s : Suite) (body : Body) (M : Bytes)
    (s' : Suite) (n' : Bytes) :
    (relayRetire C R s body M).store s' n' = R.store s' n' ∨
    (s' = s ∧ ∃ c st, retClaim C s body = some (n', c) ∧
      nextStatus c (R.store s n').retStatus = some st ∧
      ((relayRetire C R s body M).store s' n').retStatus = some st ∧
      ((relayRetire C R s body M).store s' n').retMsgs =
        newRetMsgs c (R.store s n').retStatus (R.store s n').retMsgs M ∧
      ((relayRetire C R s body M).store s' n').signedPrekey = none ∧
      ((relayRetire C R s body M).store s' n').oneTime = [] ∧
      ((relayRetire C R s body M).store s' n').mail =
        if st = .revoked then [] else (R.store s n').mail) := by
  unfold relayRetire
  split
  · exact Or.inl rfl
  · rename_i N c hc
    simp only
    split
    · exact Or.inl rfl
    · rename_i st hst
      rw [update_store]
      split
      · rename_i hk
        obtain ⟨rfl, rfl⟩ := hk
        exact Or.inr ⟨rfl, c, st, hc, hst, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inl rfl

theorem relaySealed_entry (R : Relay) (s : Suite) (rcv M : Bytes) (s' : Suite) (n' : Bytes) :
    ((relaySealed now R s rcv M).1.store s' n').retStatus = (R.store s' n').retStatus ∧
    ((relaySealed now R s rcv M).1.store s' n').retMsgs = (R.store s' n').retMsgs ∧
    ((relaySealed now R s rcv M).1.store s' n').signedPrekey = (R.store s' n').signedPrekey ∧
    ((relaySealed now R s rcv M).1.store s' n').oneTime = (R.store s' n').oneTime ∧
    (((relaySealed now R s rcv M).1.store s' n').mail = (R.store s' n').mail ∨
      ((R.store s' n').retStatus ≠ some .revoked ∧ s' = s ∧ n' = rcv ∧
        (relaySealed now R s rcv M).2 = some (.forward M) ∧
        ((relaySealed now R s rcv M).1.store s' n').mail = (R.store s' n').mail ++ [M])) := by
  unfold relaySealed
  simp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rename_i hn
    rw [update_store]
    split
    · rename_i hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨fun h => hn (Or.inl h), rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

/-- One received message, seen from the entry of (`s`, `n`). Either (A) no
    Retirement message is accepted for it: its status and stored Retirement
    messages stay, its Prekey Records stay if it is retired, and its stored
    Sealed Messages stay or, if it is not revoked, grow by the received Sealed
    Message; or (B) the message is a valid Retirement message for `n` that
    changes its status: the new status is recorded, the message is stored, the
    Prekey Records are deleted, and the stored Sealed Messages are deleted if
    the new status is revoked. -/
theorem relayStep_entry (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite) (n : Bytes) :
    (((relayStep C now R M).1.store s n).retStatus = (R.store s n).retStatus ∧
      ((relayStep C now R M).1.store s n).retMsgs = (R.store s n).retMsgs ∧
      ((R.store s n).retStatus ≠ none →
        ((relayStep C now R M).1.store s n).signedPrekey = (R.store s n).signedPrekey ∧
        ((relayStep C now R M).1.store s n).oneTime = (R.store s n).oneTime) ∧
      (((relayStep C now R M).1.store s n).mail = (R.store s n).mail ∨
        ((R.store s n).retStatus ≠ some .revoked ∧
          (relayStep C now R M).2 = some (now, s, n, .forward M) ∧
          ((relayStep C now R M).1.store s n).mail = (R.store s n).mail ++ [M]))) ∨
    (∃ c st, parseRetirement C R.supported s M = some (n, c) ∧
      nextStatus c (R.store s n).retStatus = some st ∧
      ((relayStep C now R M).1.store s n).retStatus = some st ∧
      ((relayStep C now R M).1.store s n).retMsgs =
        newRetMsgs c (R.store s n).retStatus (R.store s n).retMsgs M ∧
      ((relayStep C now R M).1.store s n).signedPrekey = none ∧
      ((relayStep C now R M).1.store s n).oneTime = [] ∧
      ((relayStep C now R M).1.store s n).mail =
        if st = .revoked then [] else (R.store s n).mail) := by
  have retire : ∀ (h : OuterHeader) (body : Body),
      decodeMessage R.supported M = some ⟨h, body⟩ →
      (((relayRetire C R h.suite body M).store s n).retStatus = (R.store s n).retStatus ∧
        ((relayRetire C R h.suite body M).store s n).retMsgs = (R.store s n).retMsgs ∧
        ((R.store s n).retStatus ≠ none →
          ((relayRetire C R h.suite body M).store s n).signedPrekey = (R.store s n).signedPrekey ∧
          ((relayRetire C R h.suite body M).store s n).oneTime = (R.store s n).oneTime) ∧
        ((relayRetire C R h.suite body M).store s n).mail = (R.store s n).mail) ∨
      (∃ c st, parseRetirement C R.supported s M = some (n, c) ∧
        nextStatus c (R.store s n).retStatus = some st ∧
        ((relayRetire C R h.suite body M).store s n).retStatus = some st ∧
        ((relayRetire C R h.suite body M).store s n).retMsgs =
          newRetMsgs c (R.store s n).retStatus (R.store s n).retMsgs M ∧
        ((relayRetire C R h.suite body M).store s n).signedPrekey = none ∧
        ((relayRetire C R h.suite body M).store s n).oneTime = [] ∧
        ((relayRetire C R h.suite body M).store s n).mail =
          if st = .revoked then [] else (R.store s n).mail) := by
    intro h body hd
    rcases relayRetire_entry C R h.suite body M s n with he |
      ⟨rfl, c, st, hc, hn, e1, e2, e3, e4, e5⟩
    · rw [he]; exact Or.inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨c, st, parseRetirement_some.mpr ⟨_, hd, rfl, hc⟩, hn, e1, e2, e3, e4, e5⟩
  simp only [relayStep]
  split
  · rename_i h p _
    obtain ⟨h1, h2, h3, h4⟩ := relayPublish_entry C now R h.suite p s n
    exact Or.inl ⟨h1, h2, fun hr => by rw [h4 hr]; exact ⟨rfl, rfl⟩, Or.inl h3⟩
  · rename_i h f _
    obtain ⟨h1, h2, h3, h4⟩ := relayAnswer_entry now R h.suite f.nodeId s n
    exact Or.inl ⟨h1, h2, fun hr => by rw [h4 hr]; exact ⟨rfl, rfl⟩, Or.inl h3⟩
  · rename_i h b hd
    rcases retire h (.revocation b) hd with ⟨h1, h2, h3, h4⟩ | hB
    · exact Or.inl ⟨h1, h2, h3, Or.inl h4⟩
    · exact Or.inr hB
  · rename_i h b hd
    rcases retire h (.rotation b) hd with ⟨h1, h2, h3, h4⟩ | hB
    · exact Or.inl ⟨h1, h2, h3, Or.inl h4⟩
    · exact Or.inr hB
  · rename_i h sb _
    obtain ⟨h1, h2, h3, h4, h5⟩ := relaySealed_entry R h.suite sb.receiver M s n
    refine Or.inl ⟨h1, h2, fun _ => ⟨h3, h4⟩, ?_⟩
    rcases h5 with h5 | ⟨h5, rfl, rfl, h6, h7⟩
    · exact Or.inl h5
    · exact Or.inr ⟨h5, by rw [h6]; rfl, h7⟩
  · exact Or.inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, Or.inl rfl⟩

theorem relayStep_supported (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) :
    (relayStep C now R M).1.supported = R.supported := by
  simp only [relayStep]
  split
  · simp only [relayPublish]; split <;> rfl
  · rw [relayAnswer_fst]; split
    · rfl
    · simp only [relayFetch]; split
      · split
        · split <;> rfl
        · rfl
      · rfl
  · unfold relayRetire; split
    · rfl
    · simp only; split <;> rfl
  · unfold relayRetire; split
    · rfl
    · simp only; split <;> rfl
  · unfold relaySealed; simp only; split <;> rfl
  · rfl

theorem relayRunAll_supported (C : Crypto) : ∀ (tr : List (Nat × Bytes)) (R : Relay),
    (relayRunAll C R tr).1.supported = R.supported
  | [], _ => rfl
  | (now, M) :: tr, R => by
    simp only [relayRunAll]
    rw [relayRunAll_supported C tr, relayStep_supported]

/-- A Bundle is sent only for a Node Identifier that is not retired. -/
theorem relayStep_bundle_active (C : Crypto) (now : Nat) (R : Relay) (M : Bytes)
    (x : Nat × Suite × Bytes × BundleBody)
    (hx : (relayStep C now R M).2.bind bundleOut = some x) :
    (R.store x.2.1 x.2.2.1).retStatus = none := by
  simp only [relayStep] at hx
  split at hx
  · cases hx
  · rename_i h f _
    simp only [relayAnswer_bundles] at hx
    split at hx
    · cases hx
    · rename_i hn
      cases hb : (relayFetch now R h.suite f.nodeId).2 with
      | none => rw [hb] at hx; cases hx
      | some b =>
        rw [hb] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        cases hr : (R.store h.suite f.nodeId).retStatus with
        | none => rfl
        | some _ => rw [hr] at hn; simp at hn
  · cases hx
  · cases hx
  · rename_i h sb _
    have hb : ((relaySealed now R h.suite sb.receiver M).2.map
        fun b => (now, h.suite, sb.receiver, b)).bind bundleOut = none := by
      unfold relaySealed; simp only; split <;> rfl
    rw [hb] at hx; cases hx
  · cases hx

/-! ## T9.8: status at a relay -/

/-- T9 (relay, one message; spec "A relay MUST NOT change a retirement status
    other than as specified in [the status table]"). The status of a Node
    Identifier at a relay stays as it is or changes by one row of the status
    table, on a valid Retirement message for it; so a retired one stays retired
    and a revoked one stays revoked. The model relay never deletes a status. -/
theorem T9_relay_status_step (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite)
    (N : Bytes) :
    (((relayStep C now R M).1.store s N).retStatus = (R.store s N).retStatus ∨
      ∃ c st, parseRetirement C R.supported s M = some (N, c) ∧
        nextStatus c (R.store s N).retStatus = some st ∧
        ((relayStep C now R M).1.store s N).retStatus = some st) ∧
    ((R.store s N).retStatus ≠ none → ((relayStep C now R M).1.store s N).retStatus ≠ none) ∧
    ((R.store s N).retStatus = some .revoked →
      ((relayStep C now R M).1.store s N).retStatus = some .revoked) := by
  rcases relayStep_entry C now R M s N with ⟨h1, -⟩ | ⟨c, st, hp, hn, h1, -⟩
  · rw [h1]; exact ⟨Or.inl rfl, id, id⟩
  · obtain ⟨m1, -, -⟩ := nextStatus_mono hn
    rw [h1]
    exact ⟨Or.inr ⟨c, st, hp, hn, rfl⟩, fun _ => by simp, fun hr => absurd hr m1⟩

/-- T9 (relay; spec "A status therefore never goes back"). Over any sequence of
    received messages, a Node Identifier that is retired at a relay stays
    retired, and a revoked one stays revoked. -/
theorem T9_relay_status_monotone (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay),
    ((R.store s N).retStatus ≠ none → ((relayRun C R tr).1.store s N).retStatus ≠ none) ∧
    ((R.store s N).retStatus = some .revoked →
      ((relayRun C R tr).1.store s N).retStatus = some .revoked)
  | [], _ => ⟨id, id⟩
  | (now, M) :: tr, R => by
    rw [relayRun_cons]
    obtain ⟨-, h1, h2⟩ := T9_relay_status_step C now R M s N
    obtain ⟨i1, i2⟩ := T9_relay_status_monotone C s N tr (relayStep C now R M).1
    exact ⟨fun h => i1 (h1 h), fun h => i2 (h2 h)⟩

/-- T9 (relay; spec "never with a Bundle", "MUST reject the Publish if that Node
    Identifier is retired"). Once `N` is retired at a relay, in any later
    sequence of received messages no Fetch for `N` is answered with a Bundle,
    `N` stays retired, and no Prekey Record of `N` is stored again: if the
    relay stores none (as it does from the moment it accepts the Retirement
    message, `T9_relay_retire_deletes`), it stores none at the end. -/
theorem T9_relay_no_bundle_for_retired (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay), (R.store s N).retStatus ≠ none →
    (∀ x ∈ (relayRun C R tr).2, ¬ (x.2.1 = s ∧ x.2.2.1 = N)) ∧
    ((relayRun C R tr).1.store s N).retStatus ≠ none ∧
    ((R.store s N).signedPrekey = none ∧ (R.store s N).oneTime = [] →
      ((relayRun C R tr).1.store s N).signedPrekey = none ∧
      ((relayRun C R tr).1.store s N).oneTime = [])
  | [], _, h => ⟨by simp [relayRun_nil], h, id⟩
  | (now, M) :: tr, R, h => by
    rw [relayRun_cons]
    have h' := (T9_relay_status_step C now R M s N).2.1 h
    obtain ⟨i1, i2, i3⟩ := T9_relay_no_bundle_for_retired C s N tr (relayStep C now R M).1 h'
    refine ⟨?_, i2, ?_⟩
    · intro x hx
      simp only [List.mem_append, Option.mem_toList] at hx
      rcases hx with hx | hx
      · rintro ⟨rfl, rfl⟩
        exact h (relayStep_bundle_active C now R M x hx)
      · exact i1 x hx
    · intro hrec
      apply i3
      rcases relayStep_entry C now R M s N with ⟨-, -, h3, -⟩ | ⟨_, _, -, -, -, -, h5, h6, -⟩
      · obtain ⟨e1, e2⟩ := h3 h
        rw [e1, e2]; exact hrec
      · exact ⟨h5, h6⟩

/-- T9 (relay). When a relay accepts a Retirement message for `N`, that is when
    the status of `N` changes, it deletes every Prekey Record of `N`, and the
    Sealed Messages it stores for `N` if `N` becomes revoked. -/
theorem T9_relay_retire_deletes (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite)
    (N : Bytes)
    (h : ((relayStep C now R M).1.store s N).retStatus ≠ (R.store s N).retStatus) :
    ((relayStep C now R M).1.store s N).signedPrekey = none ∧
    ((relayStep C now R M).1.store s N).oneTime = [] ∧
    (((relayStep C now R M).1.store s N).retStatus = some .revoked →
      ((relayStep C now R M).1.store s N).mail = []) := by
  rcases relayStep_entry C now R M s N with ⟨h1, -⟩ | ⟨_, st, -, -, h4, -, h5, h6, h7⟩
  · exact absurd h1 h
  · refine ⟨h5, h6, fun hr => ?_⟩
    rw [h4] at hr
    cases hr
    rw [h7]; rfl

/-! ## The Retirement messages a relay stores -/

/-- What a relay stores for a status of `N` (suite `s`): nothing for an active
    `N`; the Rotation, for a rotated `N`; the Revocation, or the two Rotations
    that conflict, for a revoked `N`. Each stored message is a complete, valid
    Retirement message for `N`. -/
def Evidence (C : Crypto) (sup : Suite → Bool) (s : Suite) (N : Bytes) :
    Option RetStatus → List Bytes → Prop
  | none, msgs => msgs = []
  | some (.rotated ns nn h), msgs =>
    ∃ M, msgs = [M] ∧ parseRetirement C sup s M = some (N, .rotate ns nn h)
  | some .revoked, msgs =>
    (∃ M, msgs = [M] ∧ parseRetirement C sup s M = some (N, .revoke)) ∨
    (∃ M1 M2 ns nn h ns' nn' h', msgs = [M1, M2] ∧
      parseRetirement C sup s M1 = some (N, .rotate ns nn h) ∧
      parseRetirement C sup s M2 = some (N, .rotate ns' nn' h') ∧
      ¬ (ns' = ns ∧ nn' = nn ∧ h' = h))

/-- The relay invariant for retirement: the stored Retirement messages justify
    every status; a retired Node Identifier has no Prekey Record; a revoked one
    has no stored Sealed Message. -/
def RelayRetInv (C : Crypto) (R : Relay) : Prop :=
  ∀ s N, Evidence C R.supported s N (R.store s N).retStatus (R.store s N).retMsgs ∧
    ((R.store s N).retStatus ≠ none →
      (R.store s N).signedPrekey = none ∧ (R.store s N).oneTime = []) ∧
    ((R.store s N).retStatus = some .revoked → (R.store s N).mail = [])

theorem relayRetInv_empty (C : Crypto) (sup : Suite → Bool) :
    RelayRetInv C ⟨sup, fun _ _ => RelayEntry.empty⟩ := by
  intro s N
  exact ⟨rfl, fun h => absurd rfl h, fun h => by cases h⟩

theorem relayRetInv_step (C : Crypto) (now : Nat) (R : Relay) (M : Bytes)
    (hI : RelayRetInv C R) : RelayRetInv C (relayStep C now R M).1 := by
  intro s N
  obtain ⟨hE, hrec, hmail⟩ := hI s N
  rw [relayStep_supported]
  rcases relayStep_entry C now R M s N with ⟨h1, h2, h3, h4⟩ | ⟨c, st, hp, hn, h1, h2, h5, h6, h7⟩
  · rw [h1, h2]
    refine ⟨hE, fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨e1, e2⟩ := h3 hr; rw [e1, e2]; exact hrec hr
    · rcases h4 with h4 | ⟨h4, -⟩
      · rw [h4]; exact hmail hr
      · exact absurd hr h4
  · rw [h1, h2]
    refine ⟨?_, fun _ => ⟨h5, h6⟩, fun hr => by cases hr; rw [h7]; rfl⟩
    rcases nextStatus_some hn with ⟨ho, rfl, rfl⟩ | ⟨ns, nn, hh, ho, rfl, rfl⟩ |
      ⟨ns, nn, hh, ho, rfl, rfl⟩ | ⟨ns, nn, hh, ns', nn', hh', ho, rfl, hne, rfl⟩
    · rw [ho]; exact Or.inl ⟨M, rfl, hp⟩
    · rw [ho]; exact ⟨M, rfl, hp⟩
    · rw [ho]; exact Or.inl ⟨M, rfl, hp⟩
    · rw [ho] at hE ⊢
      obtain ⟨M0, hm, hp0⟩ := hE
      rw [hm]
      exact Or.inr ⟨M0, M, ns, nn, hh, ns', nn', hh', rfl, hp0, hp, hne⟩

theorem relayRetInv_run (C : Crypto) : ∀ (tr : List (Nat × Bytes)) (R : Relay),
    RelayRetInv C R → RelayRetInv C (relayRunAll C R tr).1
  | [], _, h => h
  | (now, M) :: tr, R, h => by
    simp only [relayRunAll]
    exact relayRetInv_run C tr _ (relayRetInv_step C now R M h)

/-- T9 (relay; spec "A relay answers a Fetch for a retired Node Identifier with
    the Retirement messages it stores for it: one message, or the two
    Rotations"). At a relay that satisfies the invariant (every relay that
    started empty does, `relayRetInv_run`), a Fetch for a retired `N` changes
    nothing and is answered with the stored messages, which are one valid
    Revocation for `N`, one valid Rotation for `N` that agrees with the recorded
    status, or two valid Rotations for `N` that conflict, according to the
    status. -/
theorem T9_relay_answers_evidence (C : Crypto) (R : Relay) (hI : RelayRetInv C R) (now : Nat)
    (s : Suite) (N : Bytes) (hr : (R.store s N).retStatus ≠ none) :
    relayAnswer now R s N = (R, some (.retirement (R.store s N).retMsgs)) ∧
    Evidence C R.supported s N (R.store s N).retStatus (R.store s N).retMsgs ∧
    (R.store s N).retMsgs ≠ [] ∧
    ∀ M ∈ (R.store s N).retMsgs, ∃ c, parseRetirement C R.supported s M = some (N, c) := by
  have hE := (hI s N).1
  refine ⟨?_, hE, ?_, ?_⟩
  · unfold relayAnswer
    cases h : (R.store s N).retStatus with
    | none => exact absurd h hr
    | some _ => simp
  all_goals
    cases h : (R.store s N).retStatus with
    | none => exact absurd h hr
    | some st =>
      rw [h] at hE
      cases st with
      | rotated ns nn hh =>
        obtain ⟨M, hm, hp⟩ := hE
        rw [hm]
        first
          | (simp; done)
          | (intro M' hM'; simp only [List.mem_singleton] at hM'; subst hM'; exact ⟨_, hp⟩)
      | revoked =>
        rcases hE with ⟨M, hm, hp⟩ | ⟨M1, M2, ns, nn, hh, ns', nn', hh', hm, hp1, hp2, -⟩
        · rw [hm]
          first
            | (simp; done)
            | (intro M' hM'; simp only [List.mem_singleton] at hM'; subst hM'; exact ⟨_, hp⟩)
        · rw [hm]
          first
            | (simp; done)
            | (intro M' hM'
               simp only [List.mem_cons, List.mem_nil_iff, or_false] at hM'
               rcases hM' with rfl | rfl
               · exact ⟨_, hp1⟩
               · exact ⟨_, hp2⟩)

/-- T9 (relay, over a run). Starting from an empty relay, every answer that is
    not a Bundle is a non-empty list of complete, valid Retirement messages for
    the Node Identifier of the Fetch. -/
theorem T9_relay_run_evidence (C : Crypto) (sup : Suite → Bool) (tr : List (Nat × Bytes)) :
    ∀ x ∈ (relayRunAll C ⟨sup, fun _ _ => RelayEntry.empty⟩ tr).2, ∀ msgs,
      x.2.2.2 = .retirement msgs →
      msgs ≠ [] ∧ ∀ M ∈ msgs, ∃ c, parseRetirement C sup x.2.1 M = some (x.2.2.1, c) := by
  have key : ∀ (tr : List (Nat × Bytes)) (R : Relay), RelayRetInv C R →
      ∀ x ∈ (relayRunAll C R tr).2, ∀ msgs, x.2.2.2 = .retirement msgs →
      msgs ≠ [] ∧ ∀ M ∈ msgs, ∃ c, parseRetirement C R.supported x.2.1 M = some (x.2.2.1, c) := by
    intro tr
    induction tr with
    | nil => intro R _ x hx; simp [relayRunAll] at hx
    | cons e tr ih =>
      obtain ⟨now, M⟩ := e
      intro R hI x hx msgs hm
      simp only [relayRunAll, List.mem_append, Option.mem_toList] at hx
      rcases hx with hx | hx
      · simp only [relayStep] at hx
        split at hx
        · cases hx
        · rename_i h f _
          unfold relayAnswer at hx
          split at hx
          · rename_i hr
            simp only [Option.map_some, Option.some.injEq] at hx
            subst hx
            simp only [RelayOutput.retirement.injEq] at hm
            subst hm
            have hr' : (R.store h.suite f.nodeId).retStatus ≠ none := by
              intro h0; rw [h0] at hr; simp at hr
            obtain ⟨-, -, h3, h4⟩ := T9_relay_answers_evidence C R hI now h.suite f.nodeId hr'
            exact ⟨h3, h4⟩
          · cases hb : (relayFetch now R h.suite f.nodeId).2 with
            | none => simp [hb] at hx
            | some b => simp [hb] at hx; subst hx; cases hm
        · cases hx
        · cases hx
        · rename_i h sb _
          unfold relaySealed at hx
          simp only at hx
          split at hx
          · cases hx
          · simp only [Option.map_some, Option.some.injEq] at hx; subst hx; cases hm
        · cases hx
      · have := ih _ (relayRetInv_step C now R M hI) x hx msgs hm
        rw [relayStep_supported] at this
        exact this
  exact key tr _ (relayRetInv_empty C sup)

/-! ## The evidence of a relay at a node -/

/-- The messages that a relay stores for a retired `N` are valid Retirement
    messages for `N`, and their claims lead from active to the status that the
    relay recorded. -/
theorem evidence_claims {C : Crypto} {sup : Suite → Bool} {X : Suite} {N : Bytes}
    {st : RetStatus} {msgs : List Bytes} (hE : Evidence C sup X N (some st) msgs) :
    (∀ M ∈ msgs, ∃ r, parseRetirement C (fun _ => true) X M = some r) ∧
    foldStatus none (claimsFor C X N msgs) = some st := by
  have tr : ∀ {M : Bytes} {r : Bytes × RetClaim}, parseRetirement C sup X M = some r →
      parseRetirement C (fun _ => true) X M = some r :=
    fun h => parseRetirement_of_sup (sup' := fun _ => true) rfl h
  cases st with
  | rotated ns nn hh =>
    obtain ⟨M, rfl, hp⟩ := hE
    refine ⟨fun M' hM' => ?_, ?_⟩
    · simp only [List.mem_singleton] at hM'; subst hM'; exact ⟨_, tr hp⟩
    · rw [claimsFor_cons_valid _ (tr hp)]; rfl
  | revoked =>
    rcases hE with ⟨M, rfl, hp⟩ | ⟨M1, M2, ns, nn, hh, ns', nn', hh', rfl, hp1, hp2, hne⟩
    · refine ⟨fun M' hM' => ?_, ?_⟩
      · simp only [List.mem_singleton] at hM'; subst hM'; exact ⟨_, tr hp⟩
      · rw [claimsFor_cons_valid _ (tr hp)]; rfl
    · refine ⟨fun M' hM' => ?_, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hM'
        rcases hM' with rfl | rfl
        · exact ⟨_, tr hp1⟩
        · exact ⟨_, tr hp2⟩
      · rw [claimsFor_cons_valid _ (tr hp1), claimsFor_cons_valid _ (tr hp2)]
        show joinStatus (joinStatus none (.rotate ns nn hh)) (.rotate ns' nn' hh') = _
        rw [joinStatus_rotate_none, joinStatus_rotate_conflict hne]

/-- T9 (the answer of a relay at a node, in general). Let a relay hold the
    status `st` for `N`, with the messages `msgs` that justify it (its answer
    to a Fetch for `N`). A node of the same suite that is concerned by `N` and
    receives `msgs` in order ends with the status that the claims of `msgs`
    lead to from the status it had, and this status is `st` or a later one:
    the node is never left behind the relay. No hypothesis on the suites that
    the node or the relay support. -/
theorem T9_relay_evidence_at_node {C : Crypto} {rl : RateLimit} {sup : Suite → Bool}
    {N : Bytes} {st : RetStatus} {msgs : List Bytes} (s : State)
    (hE : Evidence C sup s.suite N (some st) msgs)
    (hc : concernedBy C s none N = true) (now : Nat) :
    (runTrace C rl s (msgs.map fun M => (now, M))).1.retired N
      = foldStatus (s.retired N) (claimsFor C s.suite N msgs) ∧
    StatusLe (some st) ((runTrace C rl s (msgs.map fun M => (now, M))).1.retired N) := by
  obtain ⟨hv, hf⟩ := evidence_claims hE
  have hrun := T9_node_status_is_join (C := C) (rl := rl) N (msgs.map fun M => (now, M)) s
    (by
      intro x hx
      obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hx
      exact hv M hM) hc
  have hmap : ∀ l : List Bytes, (l.map fun M => (now, M)).map (·.2) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, ih]
  rw [hmap] at hrun
  refine ⟨hrun, ?_⟩
  rw [hrun]
  rcases hs : s.retired N with _ | ⟨ns, nn, hh⟩ | _
  · rw [hf]; exact StatusLe.refl _
  · rw [show (some (RetStatus.rotated ns nn hh)) = joinStatus none (.rotate ns nn hh) from rfl,
      foldStatus_join, hf]
    cases st with
    | revoked => rw [joinStatus_revoked]; exact StatusLe.refl _
    | rotated ns' nn' hh' =>
      by_cases e : ns = ns' ∧ nn = nn' ∧ hh = hh'
      · obtain ⟨rfl, rfl, rfl⟩ := e
        rw [joinStatus_rotate_agree]; exact StatusLe.refl _
      · rw [joinStatus_rotate_conflict e]; exact Or.inr (Or.inl rfl)
  · rw [foldStatus_revoked]; exact Or.inr (Or.inl rfl)

/-- T9 (the answer of a relay convinces a node; spec "Retirement Messages at a
    Relay": "Every node that these messages concern thereby reaches the status
    that the relay recorded"). Let a relay hold the status `st` for `N`, with
    the messages `msgs` that justify it. A node of the same suite that is
    concerned by `N` (for example because it sent the Fetch) and whose status
    for `N` is not ahead of the relay's (`N` is active at the node, or has the
    status `st`, or `st` is revoked), and that receives `msgs` in order, ends
    with the status `st` for `N`. No hypothesis on the suites that the node or
    the relay support. (A node that had recorded a Rotation that conflicts
    with the one the relay stores ends with `N` revoked instead:
    `T9_relay_evidence_at_node`.) -/
theorem T9_relay_evidence_convinces_node {C : Crypto} {rl : RateLimit} {sup : Suite → Bool}
    {N : Bytes} {st : RetStatus} {msgs : List Bytes} (s : State)
    (hE : Evidence C sup s.suite N (some st) msgs)
    (hc : concernedBy C s none N = true) (hle : StatusLe (s.retired N) (some st)) (now : Nat) :
    (runTrace C rl s (msgs.map fun M => (now, M))).1.retired N = some st := by
  obtain ⟨-, hf⟩ := evidence_claims hE
  rw [(T9_relay_evidence_at_node (rl := rl) s hE hc now).1, foldStatus_of_le (by rw [hf]; exact hle),
    hf]

/-! ## A relay applies a valid Retirement message -/

/-- A valid Retirement message of a suite of the relay that changes the status of
    `N` is accepted: the new status is recorded and the message is stored. -/
theorem relayStep_retire (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) {s : Suite}
    {N : Bytes} {c : RetClaim} {st : RetStatus}
    (hp : parseRetirement C R.supported s M = some (N, c))
    (hn : nextStatus c (R.store s N).retStatus = some st) :
    ((relayStep C now R M).1.store s N).retStatus = some st ∧
    ((relayStep C now R M).1.store s N).retMsgs
      = newRetMsgs c (R.store s N).retStatus (R.store s N).retMsgs M := by
  rcases relayStep_entry C now R M s N with ⟨h1, -⟩ | ⟨c', st', hp', hn', h1, h2, -⟩
  · exfalso
    obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp hp
    obtain ⟨hdr, body⟩ := msg
    simp only at hs hc
    subst hs
    have key : ((relayRetire C R hdr.suite body M).store hdr.suite N).retStatus = some st := by
      unfold relayRetire
      simp only [hc, hn, update_store, and_self, ↓reduceIte]
    rcases retClaim_some hc with ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ <;>
    · simp only [relayStep, hd] at h1
      rw [key] at h1
      have := (nextStatus_mono hn).2.2
      exact this h1
  · rw [hp] at hp'
    cases hp'
    rw [hn] at hn'
    cases hn'
    exact ⟨h1, h2⟩

/-- A valid Retirement message of a suite of the relay that does not change the
    status of `N` is rejected: the relay does not change. -/
theorem relayStep_retire_rejected (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) {s : Suite}
    {N : Bytes} {c : RetClaim}
    (hp : parseRetirement C R.supported s M = some (N, c))
    (hn : nextStatus c (R.store s N).retStatus = none) :
    relayStep C now R M = (R, none) := by
  obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp hp
  obtain ⟨hdr, body⟩ := msg
  simp only at hs hc
  subst hs
  rcases retClaim_some hc with ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ <;>
  · simp only [relayStep, hd]
    unfold relayRetire
    simp only [hc, hn]

/-- T9 (spec "Retirement Messages at a Relay": "A node that these messages
    concern and that has no status for the Node Identifier thereby reaches the
    status that the relay recorded; a node that already has a status for it
    reaches that status or revoked"). A node that is concerned by `N` and
    processes the relay's answer to a Fetch for `N`: if it had no status for
    `N`, it ends with the relay's status; in every case it ends with the
    relay's status or with `N` revoked. No hypothesis on the suites that the
    node or the relay support. -/
theorem T9_relay_answer_at_node {C : Crypto} {rl : RateLimit} {sup : Suite → Bool}
    {N : Bytes} {st : RetStatus} {msgs : List Bytes} (s : State)
    (hE : Evidence C sup s.suite N (some st) msgs)
    (hc : concernedBy C s none N = true) (now : Nat) :
    (s.retired N = none →
      (runTrace C rl s (msgs.map fun M => (now, M))).1.retired N = some st) ∧
    ((runTrace C rl s (msgs.map fun M => (now, M))).1.retired N = some st ∨
      (runTrace C rl s (msgs.map fun M => (now, M))).1.retired N = some .revoked) := by
  refine ⟨fun h0 => T9_relay_evidence_convinces_node s hE hc (Or.inl h0) now, ?_⟩
  rcases (T9_relay_evidence_at_node (rl := rl) s hE hc now).2 with h | h | h
  · cases h
  · exact Or.inr h
  · exact Or.inl h.symm

/-- T9 (spec "Processing a Retirement Message": "Before an application treats
    `new_node_id` as the successor of `N`, the node SHOULD send a Fetch for
    it: a relay that holds a Retirement message for the successor answers
    with it, and the node then accepts it"). A node that has no status for
    `N'` sends a Fetch for it; the Fetch is then outstanding, so `N'` concerns
    the node, and when it processes the answer of a relay that has `N'`
    retired it ends with the relay's status for `N'`. (Without the Fetch:
    `Limit_successor_not_dealt_with`.) -/
theorem T9_fetch_for_successor_learns {C : Crypto} {rl : RateLimit} {sup : Suite → Bool}
    {N' : Bytes} {st : RetStatus} {msgs : List Bytes} (s : State)
    (hE : Evidence C sup s.suite N' (some st) msgs) (h0 : s.retired N' = none) (now : Nat) :
    (runTrace C rl (sendFetch s N').1 (msgs.map fun M => (now, M))).1.retired N' = some st := by
  have hc : concernedBy C (sendFetch s N').1 none N' = true :=
    concernedBy_iff.mpr (Or.inl (by simp [State.concerned, sendFetch]))
  exact T9_relay_evidence_convinces_node (sendFetch s N').1 hE hc (Or.inl h0) now

/-- Two valid Rotations of `N` that conflict: a relay that has `N` active and
    receives them has `N` revoked and stores both. -/
theorem relay_conflicting_rotations (C : Crypto) (R : Relay) {s : Suite}
    {R1 R2 N : Bytes} {ns1 ns2 : Nat} {nn1 nn2 h1 h2 : Bytes} (t1 t2 : Nat)
    (p1 : parseRetirement C R.supported s R1 = some (N, .rotate ns1 nn1 h1))
    (p2 : parseRetirement C R.supported s R2 = some (N, .rotate ns2 nn2 h2))
    (hne : ¬ (ns2 = ns1 ∧ nn2 = nn1 ∧ h2 = h1)) (ha : (R.store s N).retStatus = none) :
    ((relayRunAll C R [(t1, R1), (t2, R2)]).1.store s N).retStatus = some .revoked ∧
    ((relayRunAll C R [(t1, R1), (t2, R2)]).1.store s N).retMsgs = [R1, R2] ∧
    (relayRunAll C R [(t1, R1), (t2, R2)]).1.supported = R.supported := by
  obtain ⟨e1, m1⟩ := relayStep_retire C t1 R R1 p1 (by rw [ha]; rfl)
  have p2' : parseRetirement C (relayStep C t1 R R1).1.supported s R2
      = some (N, .rotate ns2 nn2 h2) := by rw [relayStep_supported]; exact p2
  obtain ⟨e2, m2⟩ := relayStep_retire C t2 (relayStep C t1 R R1).1 R2 p2'
    (by rw [e1]; exact nextStatus_rotate_other hne)
  simp only [relayRunAll]
  refine ⟨e2, ?_, by rw [relayStep_supported, relayStep_supported]⟩
  rw [m2, e1, m1, ha]
  rfl

/-- T9 (two Rotations that conflict, relay). Let `R1` and `R2` be valid
    Rotations of `N` that conflict. Every relay that supports their suite,
    whichever other suites it supports, that has `N` active and receives `R1`
    then `R2` has `N` revoked and stores both Rotations. -/
theorem T9_relay_conflicting_rotations_revoke (C : Crypto) (R : Relay) {s : Suite}
    {R1 R2 N : Bytes} {ns1 ns2 : Nat} {nn1 nn2 h1 h2 : Bytes} (t1 t2 : Nat)
    (hs : R.supported s = true)
    (p1 : parseRetirement C (fun _ => true) s R1 = some (N, .rotate ns1 nn1 h1))
    (p2 : parseRetirement C (fun _ => true) s R2 = some (N, .rotate ns2 nn2 h2))
    (hne : ¬ (ns2 = ns1 ∧ nn2 = nn1 ∧ h2 = h1)) (ha : (R.store s N).retStatus = none) :
    ((relayRunAll C R [(t1, R1), (t2, R2)]).1.store s N).retStatus = some .revoked ∧
    ((relayRunAll C R [(t1, R1), (t2, R2)]).1.store s N).retMsgs = [R1, R2] := by
  have p1 := parseRetirement_of_sup (C := C) (sup' := R.supported) hs p1
  have p2 := parseRetirement_of_sup (C := C) (sup' := R.supported) hs p2
  obtain ⟨e, m, -⟩ := relay_conflicting_rotations C R t1 t2 p1 p2 hne ha
  exact ⟨e, m⟩

/-- T9 (authenticity at a relay; spec "Security Considerations", "Retirement":
    "A node or relay records a Node Identifier as retired only after it has
    verified a Revocation or Rotation signed with the identity key of that Node
    Identifier"). At a relay that satisfies the invariant (every relay that
    started empty does, `relayRetInv_run`): if `N` is rotated with (`ns`, `nn`,
    `h`), the holder of an identity key of `N` signed `rotation_signed_data`
    for them; if `N` is revoked, the holder of an identity key of `N` signed a
    Revocation, or two Rotations that conflict. (A relay does not check
    whether the successor is verified.) Hypothesis: `Unforgeable`. -/
theorem T9_relay_retirement_authentic {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) (R : Relay) (hI : RelayRetInv C R) (s : Suite) (N : Bytes)
    {st : RetStatus} (h : (R.store s N).retStatus = some st) :
    match st with
    | .rotated ns nn hh => SignedRotation C signedBy s N ns nn hh
    | .revoked => SignedRevocation C signedBy s N ∨
        ∃ ns nn hh ns' nn' hh', ¬ (ns' = ns ∧ nn' = nn ∧ hh' = hh) ∧
          SignedRotation C signedBy s N ns nn hh ∧ SignedRotation C signedBy s N ns' nn' hh' := by
  have hE := (hI s N).1
  rw [h] at hE
  cases st with
  | rotated ns nn hh =>
    obtain ⟨M, -, hp⟩ := hE
    exact parseRetirement_signed (C := C) hUF hp
  | revoked =>
    rcases hE with ⟨M, -, hp⟩ | ⟨M1, M2, ns, nn, hh, ns', nn', hh', -, hp1, hp2, hne⟩
    · exact Or.inl (parseRetirement_signed (C := C) hUF hp)
    · exact Or.inr ⟨ns, nn, hh, ns', nn', hh', hne, parseRetirement_signed (C := C) hUF hp1,
        parseRetirement_signed (C := C) hUF hp2⟩

/-! ## The status at a relay depends only on the set of valid Retirement
    messages that it received -/

theorem claimsFor_cons (C : Crypto) (X : Suite) (N M : Bytes) (Ms : List Bytes) :
    claimsFor C X N (M :: Ms) = claimsFor C X N [M] ++ claimsFor C X N Ms := by
  cases h : parseRetirement C (fun _ => true) X M with
  | none => rw [claimsFor_cons_invalid _ h, claimsFor_cons_invalid _ h]; rfl
  | some r =>
    obtain ⟨N', c⟩ := r
    by_cases e : N' = N
    · subst e; rw [claimsFor_cons_valid _ h, claimsFor_cons_valid _ h]; rfl
    · rw [claimsFor_cons_other _ h e, claimsFor_cons_other _ h e]; rfl

/-- One received byte string at a relay that supports the suite `s`: the
    status of (`s`, `N`) becomes its join with the claim of the message if the
    message is a valid Retirement message for `N` of suite `s`, and is
    unchanged otherwise. A relay has no rule 2: every Node Identifier concerns
    it. -/
theorem relayStep_join (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) {s : Suite}
    (hs : R.supported s = true) (N : Bytes) :
    ((relayStep C now R M).1.store s N).retStatus
      = foldStatus (R.store s N).retStatus (claimsFor C s N [M]) := by
  cases h : parseRetirement C (fun _ => true) s M with
  | none =>
    rw [claimsFor_cons_invalid _ h]
    rcases relayStep_entry C now R M s N with ⟨h1, -⟩ | ⟨c, st, hp, -⟩
    · exact h1
    · rw [parseRetirement_of_sup (sup' := fun _ => true) rfl hp] at h; cases h
  | some r =>
    obtain ⟨N', c⟩ := r
    have hp := parseRetirement_of_sup (C := C) (sup' := R.supported) hs h
    by_cases e : N' = N
    · subst e
      rw [claimsFor_cons_valid _ h]
      show _ = joinStatus _ c
      cases hn : nextStatus c (R.store s N').retStatus with
      | some st => rw [(relayStep_retire C now R M hp hn).1]; simp [joinStatus, hn]
      | none => rw [relayStep_retire_rejected C now R M hp hn]; simp [joinStatus, hn]
    · rw [claimsFor_cons_other _ h e]
      rcases relayStep_entry C now R M s N with ⟨h1, -⟩ | ⟨c', st, hp', -⟩
      · exact h1
      · rw [hp] at hp'
        simp only [Option.some.injEq, Prod.mk.injEq] at hp'
        exact absurd hp'.1 e

/-- T9 (the status at a relay is the join of the messages it received). After
    any sequence of received byte strings, a relay that supports the suite `s`
    records for (`s`, `N`) the status `foldStatus` of the claims of the valid
    Retirement messages for `N` among them, starting from the status it had.
    The other suites that the relay supports play no part. -/
theorem T9_relay_status_is_join (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay), R.supported s = true →
    ((relayRunAll C R tr).1.store s N).retStatus
      = foldStatus (R.store s N).retStatus (claimsFor C s N (tr.map (·.2)))
  | [], _, _ => rfl
  | (now, M) :: rest, R, hs => by
    simp only [relayRunAll, List.map_cons]
    rw [T9_relay_status_is_join C s N rest _ (by rw [relayStep_supported]; exact hs),
      relayStep_join C now R M hs N, claimsFor_cons C s N M (rest.map (·.2)), foldStatus_append]

/-- T9 (same messages, same status: relays). Two relays that support the suite
    `s`, whichever other suites each supports, that start from the same status
    of `N` (for example two empty relays) and receive byte strings among which
    the valid Retirement messages for `N` have the same claims as sets — in
    any order, any number of times — end with the same status of `N`. -/
theorem T9_relays_same_status (C : Crypto) (s : Suite) (N : Bytes) (P Q : Relay)
    (tr tr' : List (Nat × Bytes)) (hP : P.supported s = true) (hQ : Q.supported s = true)
    (h0 : (P.store s N).retStatus = (Q.store s N).retStatus)
    (hset : ∀ c, c ∈ claimsFor C s N (tr.map (·.2)) ↔ c ∈ claimsFor C s N (tr'.map (·.2))) :
    ((relayRunAll C P tr).1.store s N).retStatus
      = ((relayRunAll C Q tr').1.store s N).retStatus := by
  rw [T9_relay_status_is_join C s N tr P hP, T9_relay_status_is_join C s N tr' Q hQ, h0]
  exact T9_status_depends_on_set _ hset

/-- T9 (same messages, same status: a relay and a node). A relay that supports
    the suite of a node, and the node, if it is concerned by `N`, that start
    from the same status of `N` and process valid Retirement messages for `N`
    with the same claims as sets — the relay among any byte strings, the node
    as messages of type 0x05 or 0x06, in any order, any number of times, and
    whichever other suites each supports — end with the same status of `N`. -/
theorem T9_relay_node_same_status {C : Crypto} {rl : RateLimit} (N : Bytes) (R : Relay)
    (s : State) (tr Ms : List (Nat × Bytes)) (hR : R.supported s.suite = true)
    (hMs : ∀ x ∈ Ms, ∃ r, parseRetirement C (fun _ => true) s.suite x.2 = some r)
    (hc : concernedBy C s none N = true)
    (h0 : (R.store s.suite N).retStatus = s.retired N)
    (hset : ∀ c, c ∈ claimsFor C s.suite N (tr.map (·.2)) ↔
      c ∈ claimsFor C s.suite N (Ms.map (·.2))) :
    ((relayRunAll C R tr).1.store s.suite N).retStatus = (runTrace C rl s Ms).1.retired N := by
  rw [T9_relay_status_is_join C s.suite N tr R hR, T9_node_status_is_join N Ms s hMs hc, h0]
  exact T9_status_depends_on_set _ hset

/-- T9 (spec "Security Considerations": "Every relay that receives both …
    records the identity as revoked"). A relay that supports the suite `s` and
    receives, among any byte strings, two valid Rotations of `N` that conflict
    has `N` revoked at the end: whatever status it had for `N`, in whatever
    order they arrive, and whichever other suites it supports. -/
theorem T9_relay_conflict_always_revokes (C : Crypto) (s : Suite) (N : Bytes)
    (tr : List (Nat × Bytes)) (R : Relay) (hs : R.supported s = true) {R1 R2 : Bytes}
    {ns1 ns2 : Nat} {nn1 nn2 h1 h2 : Bytes}
    (m1 : R1 ∈ tr.map (·.2)) (m2 : R2 ∈ tr.map (·.2))
    (p1 : parseRetirement C (fun _ => true) s R1 = some (N, .rotate ns1 nn1 h1))
    (p2 : parseRetirement C (fun _ => true) s R2 = some (N, .rotate ns2 nn2 h2))
    (hne : ¬ (ns2 = ns1 ∧ nn2 = nn1 ∧ h2 = h1)) :
    ((relayRunAll C R tr).1.store s N).retStatus = some .revoked := by
  rw [T9_relay_status_is_join C s N tr R hs]
  refine foldStatus_two_claims (mem_claimsFor m1 p1) (mem_claimsFor m2 p2) ?_
  intro e
  cases e
  exact hne ⟨rfl, rfl, rfl⟩

/-- T9 (a Revocation at a relay). A relay that supports the suite `s` and
    receives, among any byte strings, a valid Revocation of `N` has `N`
    revoked at the end, whatever it received before or after. -/
theorem T9_relay_revocation_always_revokes (C : Crypto) (s : Suite) (N : Bytes)
    (tr : List (Nat × Bytes)) (R : Relay) (hs : R.supported s = true) {V : Bytes}
    (m : V ∈ tr.map (·.2)) (p : parseRetirement C (fun _ => true) s V = some (N, .revoke)) :
    ((relayRunAll C R tr).1.store s N).retStatus = some .revoked := by
  rw [T9_relay_status_is_join C s N tr R hs]
  exact foldStatus_revoke_mem (mem_claimsFor m p)

/-- T9 (a revoked Node Identifier at a relay stays as it is; spec "A Revocation
    that the relay receives afterwards does not change the status of `N`, and
    is rejected"). A relay rejects every Retirement message for a revoked `N`,
    whatever made `N` revoked. -/
theorem T9_relay_revoked_final (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) {s : Suite}
    {N : Bytes} {c : RetClaim} (hp : parseRetirement C R.supported s M = some (N, c))
    (hr : (R.store s N).retStatus = some .revoked) : relayStep C now R M = (R, none) :=
  relayStep_retire_rejected C now R M hp (by rw [hr]; exact nextStatus_revoked c)

/-! ## T12: Sealed Messages at a relay and retirement -/

/-- T12 (relay forwarding; spec "A relay forwards each Sealed Message towards
    the node identified by its `receiver`", "A relay continues to forward
    Sealed Messages addressed to a rotated Node Identifier"). A Sealed Message
    that decodes and whose `receiver` is not revoked at the relay (it is active
    or rotated), and for which the relay accepted a Publish in the last 30 days,
    is stored unmodified for retrieval. -/
theorem T12_relay_forwards (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (h : OuterHeader)
    (sb : SealedBody) (hd : decodeMessage R.supported M = some ⟨h, .sealed sb⟩)
    (hr : (R.store h.suite sb.receiver).retStatus ≠ some .revoked)
    (hp : (R.store h.suite sb.receiver).publishedRecently now = true) :
    (relayStep C now R M).2 = some (now, h.suite, sb.receiver, .forward M) ∧
    ((relayStep C now R M).1.store h.suite sb.receiver).mail
      = (R.store h.suite sb.receiver).mail ++ [M] := by
  simp only [relayStep, hd, relaySealed, hr, hp, false_or, reduceCtorEq, ↓reduceIte,
    Option.map_some, update_store, and_self]

/-- T12 (relay forwarding, soundness). Whatever a relay forwards is the received
    byte string, unmodified; it decodes as a Sealed Message (so its
    `body_length` is at least `37 + Nenc + Nt + 45 + Nik + Nsig`) of the suite
    and for the `receiver` towards which it is forwarded, and that `receiver`
    is not revoked at the relay and has a Publish accepted in the last 30 days. -/
theorem T12_relay_forward_sound (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (t : Nat)
    (s : Suite) (N M' : Bytes) (hf : (relayStep C now R M).2 = some (t, s, N, .forward M')) :
    M' = M ∧ t = now ∧ (R.store s N).retStatus ≠ some .revoked ∧
    (R.store s N).publishedRecently now = true ∧
    ∃ h sb, decodeMessage R.supported M = some ⟨h, .sealed sb⟩ ∧ h.suite = s ∧
      sb.receiver = N ∧ minSealedBodyLength h.suite ≤ h.bodyLength := by
  simp only [relayStep] at hf
  split at hf
  · cases hf
  · rename_i h f _
    unfold relayAnswer at hf
    split at hf
    · cases hf
    · cases hb : (relayFetch now R h.suite f.nodeId).2 <;> simp [hb] at hf
  · cases hf
  · cases hf
  · rename_i h sb hd
    unfold relaySealed at hf
    simp only at hf
    split at hf
    · cases hf
    · rename_i hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, RelayOutput.forward.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      refine ⟨rfl, rfl, fun h => hr (Or.inl h), ?_, h, sb, hd, rfl, rfl,
        (T1_sealed_body_length _ _ _ _ hd).1⟩
      cases hp : (R.store h.suite sb.receiver).publishedRecently now
      · exact absurd (Or.inr hp) hr
      · rfl
  · cases hf

/-- T12 (relay; spec "A relay SHOULD NOT forward or store Sealed Messages
    addressed to a revoked Node Identifier, and SHOULD delete those it
    stores"). Once `N` is revoked at a conforming relay, in any later sequence
    of received messages no Sealed Message is forwarded towards `N`, and the
    Sealed Messages stored for `N` never grow: if the relay stores none (as it
    does from the moment `N` becomes revoked, `T9_relay_retire_deletes`), it
    stores none at the end. -/
theorem T12_relay_no_forward_to_revoked (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay), (R.store s N).retStatus = some .revoked →
    (∀ x ∈ (relayRunAll C R tr).2, ∀ M, ¬ (x.2.1 = s ∧ x.2.2.1 = N ∧ x.2.2.2 = .forward M)) ∧
    ((relayRunAll C R tr).1.store s N).mail = (R.store s N).mail
  | [], _, _ => ⟨by simp [relayRunAll], rfl⟩
  | (now, M) :: tr, R, h => by
    simp only [relayRunAll]
    have h' := (T9_relay_status_step C now R M s N).2.2 h
    obtain ⟨i1, i2⟩ := T12_relay_no_forward_to_revoked C s N tr (relayStep C now R M).1 h'
    have hmail : ((relayStep C now R M).1.store s N).mail = (R.store s N).mail := by
      rcases relayStep_entry C now R M s N with ⟨-, -, -, h4⟩ | ⟨c, st, -, hn, -⟩
      · rcases h4 with h4 | ⟨h4, -⟩
        · exact h4
        · exact absurd h h4
      · rw [h, nextStatus_revoked] at hn; cases hn
    refine ⟨?_, by rw [i2, hmail]⟩
    intro x hx M'
    simp only [List.mem_append, Option.mem_toList] at hx
    rcases hx with hx | hx
    · rintro ⟨rfl, rfl, hfw⟩
      obtain ⟨t, s', n', o⟩ := x
      simp only at hfw
      subst hfw
      exact (T12_relay_forward_sound C now R M t s' n' M' hx).2.2.1 h
    · exact i1 x hx M'

/-- T12 (relay, from an empty relay). At every moment of a run that starts from
    an empty relay, a revoked Node Identifier has no stored Sealed Message and
    a retired one has no Prekey Record. -/
theorem T12_relay_revoked_no_mail (C : Crypto) (sup : Suite → Bool) (tr : List (Nat × Bytes))
    (s : Suite) (N : Bytes) :
    let R := (relayRunAll C ⟨sup, fun _ _ => RelayEntry.empty⟩ tr).1
    ((R.store s N).retStatus = some .revoked → (R.store s N).mail = []) ∧
    ((R.store s N).retStatus ≠ none →
      (R.store s N).signedPrekey = none ∧ (R.store s N).oneTime = []) := by
  have := relayRetInv_run C tr _ (relayRetInv_empty C sup) s N
  exact ⟨this.2.2, this.2.1⟩

/-! ## Forgetting one-time prekey identifiers -/

/-- T12 (spec "it MAY forget the `prekey_id` of a one-time prekey after its
    `not_after`"). Forgetting changes nothing but the remembered identifiers:
    the suites, and for every Node Identifier the identity key, the Prekey
    Records, the retirement status, the stored Retirement messages and the
    stored Sealed Messages stay as they are. -/
theorem T12_forget_frame (now : Nat) (sel : Suite → Bytes → Nat → Bool) (R : Relay) (s : Suite)
    (n : Bytes) :
    (relayForget now sel R).supported = R.supported ∧
    ((relayForget now sel R).store s n).ik = (R.store s n).ik ∧
    ((relayForget now sel R).store s n).signedPrekey = (R.store s n).signedPrekey ∧
    ((relayForget now sel R).store s n).oneTime = (R.store s n).oneTime ∧
    ((relayForget now sel R).store s n).retStatus = (R.store s n).retStatus ∧
    ((relayForget now sel R).store s n).retMsgs = (R.store s n).retMsgs ∧
    ((relayForget now sel R).store s n).mail = (R.store s n).mail :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- T12 (forgetting is limited to expired identifiers). An identifier that was
    stored with a `not_after` that is not before now is still remembered after
    the relay forgets, whatever it chooses to forget; and nothing is
    remembered that was not remembered before. -/
theorem T12_forget_only_expired (now : Nat) (sel : Suite → Bytes → Nat → Bool) (R : Relay)
    (s : Suite) (n : Bytes) (x : Nat × Nat) :
    (x ∈ (R.store s n).everStored → now ≤ x.2 →
      x ∈ ((relayForget now sel R).store s n).everStored) ∧
    (x ∈ ((relayForget now sel R).store s n).everStored → x ∈ (R.store s n).everStored) := by
  simp only [relayForget, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_lt]
  exact ⟨fun h hl => ⟨h, Or.inr hl⟩, fun h => h.1⟩

end Pqsm
