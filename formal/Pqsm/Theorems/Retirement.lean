/-
  T9: retirement of identity keys (spec "Revocation", "Rotation", "Retiring an
  Identity Key", "Retirement Messages at a Relay", steps 2, 10, 11 and 12 of
  "Receiving a Sealed Message", "Processing a Bundle").

  Hypotheses: `T9_retirement_authentic*`, `T9_table_justified*`,
  `T9_verified_successor_agreed`, `T9_verify_later_sound` and
  `T9_rotation_only_as_signed` use `Unforgeable` (the `_unique` form also
  `NodeIdInjective`; the last part of `T9_rotation_only_as_signed`, and
  `T9_agreeing_rotations_same_verification`, use `SuccessorHashInjective`);
  the completeness theorems (`T9_revocation_complete`, `T9_rotation_complete`,
  `T9_notice_complete`, `T9_own_revocation_complete`,
  `T9_honest_successor_verified`) use `Crypto.Correct`; everything else uses
  no cryptographic hypothesis.
-/
import Pqsm.FormatLemmas
import Pqsm.Theorems.StateProps
import Pqsm.Theorems.Completeness
import Pqsm.Theorems.Prekeys

namespace Pqsm

variable {C : Crypto} {rl : RateLimit}

/-! ## The status table (spec "Retirement Status") -/

/-- A Revocation makes `N` revoked from any status other than revoked. -/
theorem nextStatus_revoke {old : Option RetStatus} (h : old ≠ some .revoked) :
    nextStatus .revoke old = some .revoked := by
  cases old with
  | none => rfl
  | some st =>
    cases st with
    | rotated _ _ _ => rfl
    | revoked => exact absurd rfl h

/-- No message changes the status of a revoked `N`. -/
theorem nextStatus_revoked (c : RetClaim) : nextStatus c (some .revoked) = none := by
  cases c <;> rfl

/-- A Rotation makes an active `N` rotated to its successor. -/
theorem nextStatus_rotate_active (ns : Nat) (nn h : Bytes) :
    nextStatus (.rotate ns nn h) none = some (.rotated ns nn h) := rfl

/-- A Rotation that conflicts with the recorded one makes a rotated `N` revoked. -/
theorem nextStatus_rotate_other {ns ns' : Nat} {nn nn' h h' : Bytes}
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    nextStatus (.rotate ns' nn' h') (some (.rotated ns nn h)) = some .revoked := by
  simp only [nextStatus, hne, ↓reduceIte]

/-- A Rotation that agrees with the recorded one does not change the status. -/
theorem nextStatus_rotate_same (ns : Nat) (nn h : Bytes) :
    nextStatus (.rotate ns nn h) (some (.rotated ns nn h)) = none := by
  simp [nextStatus]

/-- The four rows of the table "Changes of Retirement Status", and nothing else. -/
theorem nextStatus_some {c : RetClaim} {old : Option RetStatus} {st : RetStatus}
    (h : nextStatus c old = some st) :
    (old = none ∧ c = .revoke ∧ st = .revoked) ∨
    (∃ ns nn h, old = none ∧ c = .rotate ns nn h ∧ st = .rotated ns nn h) ∨
    (∃ ns nn h, old = some (.rotated ns nn h) ∧ c = .revoke ∧ st = .revoked) ∨
    (∃ ns nn h ns' nn' h', old = some (.rotated ns nn h) ∧ c = .rotate ns' nn' h' ∧
      ¬ (ns' = ns ∧ nn' = nn ∧ h' = h) ∧ st = .revoked) := by
  cases c with
  | revoke =>
    cases old with
    | none => simp only [nextStatus] at h; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some o =>
      cases o with
      | rotated ns nn h0 =>
        simp only [nextStatus] at h; cases h
        exact Or.inr (Or.inr (Or.inl ⟨ns, nn, h0, rfl, rfl, rfl⟩))
      | revoked => simp only [nextStatus] at h; cases h
  | rotate ns' nn' h' =>
    cases old with
    | none =>
      simp only [nextStatus] at h; cases h
      exact Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl⟩)
    | some o =>
      cases o with
      | rotated ns nn h0 =>
        simp only [nextStatus] at h
        split at h
        · cases h
        · rename_i hne
          cases h
          exact Or.inr (Or.inr (Or.inr ⟨ns, nn, h0, ns', nn', h', rfl, rfl, hne, rfl⟩))
      | revoked => simp only [nextStatus] at h; cases h

/-- A status never goes back: a change of status never starts from revoked,
    and from a retired status it leads to revoked. -/
theorem nextStatus_mono {c : RetClaim} {old : Option RetStatus} {st : RetStatus}
    (h : nextStatus c old = some st) :
    old ≠ some .revoked ∧ (old ≠ none → st = .revoked) ∧ some st ≠ old := by
  rcases nextStatus_some h with ⟨rfl, -, rfl⟩ | ⟨ns, nn, h0, rfl, -, rfl⟩ |
    ⟨ns, nn, h0, rfl, -, rfl⟩ | ⟨ns, nn, h0, ns', nn', h', rfl, -, -, rfl⟩ <;> simp

/-! ## How one received message changes the retirement table -/

/-- One accepted message, of any kind, either leaves the status of `N` as it
    was, or carries (directly or in a Retirement Notice) a Retirement message
    that passes rules 1–3 for `N`, whose new status is recorded. -/
theorem step_retired {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) (N : Bytes) :
    s'.retired N = s.retired N ∨
    ∃ via M' st, checkRetirement C s via M' = some (N, st) ∧ s'.retired N = some st ∧
      ∀ x, via = some x → s'.peers x ≠ none := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
  · obtain ⟨hA, rfl⟩ := receive_iff.mp hs
    rw [acceptState_retired]
    rcases noticeCheck_some.mp hA.notice with ⟨-, hn⟩ | ⟨-, N', st, hn, hc⟩
    · rw [hn]; exact Or.inl rfl
    · rw [hn]
      by_cases hN : N = N'
      · subst hN
        refine Or.inr ⟨_, _, st, hc, by simp, ?_⟩
        rintro x ⟨rfl⟩
        simp [updatePeers]
      · exact Or.inl (by simp [hN])
  · obtain ⟨rfl, -⟩ := processBundle_some hb; exact Or.inl rfl
  · obtain ⟨hc, rfl⟩ := processRetirement_some.mp hr
    by_cases hN : N = N'
    · subst hN
      exact Or.inr ⟨none, M, st, hc, by simp [applyRetirement], fun x hx => by cases hx⟩
    · exact Or.inl (by simp [applyRetirement, hN])

/-- The same for `stepState` (a rejected message changes nothing). -/
theorem stepState_retired (now : Nat) (s : State) (M : Bytes) (N : Bytes) :
    (stepState C rl now s M).retired N = s.retired N ∨
    ∃ via M' st, checkRetirement C s via M' = some (N, st) ∧
      (stepState C rl now s M).retired N = some st ∧
      ∀ x, via = some x → (stepState C rl now s M).peers x ≠ none := by
  unfold stepState
  split
  · rename_i s' e h; exact step_retired h N
  · exact Or.inl rfl

theorem stepState_suite (now : Nat) (s : State) (M : Bytes) :
    (stepState C rl now s M).suite = s.suite := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs; simp
    · obtain ⟨rfl, -⟩ := processBundle_some hb; rfl
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr; rfl
  · rfl

theorem stepState_supports (now : Nat) (s : State) (M : Bytes) :
    (stepState C rl now s M).supports = s.supports := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs; funext x; simp [State.supports]
    · obtain ⟨rfl, -⟩ := processBundle_some hb; rfl
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr; rfl
  · rfl

theorem runTrace_supports : ∀ (Ms : List (Nat × Bytes)) (s : State),
    (runTrace C rl s Ms).1.supports = s.supports
  | [], _ => rfl
  | (now, M) :: Ms, s => by
    rw [runTrace_cons_fst, runTrace_supports Ms, stepState_supports]

theorem runTrace_suite : ∀ (Ms : List (Nat × Bytes)) (s : State),
    (runTrace C rl s Ms).1.suite = s.suite
  | [], _ => rfl
  | (now, M) :: Ms, s => by
    rw [runTrace_cons_fst, runTrace_suite Ms, stepState_suite]

/-- No receive step adds an outstanding Fetch. -/
theorem stepState_pending_subset (now : Nat) (s : State) (M : Bytes) :
    ∀ n ∈ (stepState C rl now s M).pendingFetches, n ∈ s.pendingFetches := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs
      rw [acceptState_pendingFetches]
      intro n hn
      split at hn
      · exact (List.mem_filter.mp hn).1
      · exact hn
    · obtain ⟨rfl, -⟩ := processBundle_some hb
      exact fun n hn => List.erase_sublist.subset hn
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
      exact fun n hn => (List.mem_filter.mp hn).1
  · exact fun _ h => h

/-! ## T9.1: a retired sender is rejected (step 10) -/

/-- T9 (step 10). The sender of an accepted Sealed Message is not retired in the
    state in which the message is received, or the message is a Retirement
    Notice that carries a Retirement message for the sender ("If `sender` is
    retired, reject, unless `content_type` is Retirement Notice and `content`
    is a Retirement message for `sender`"). -/
theorem T9_accepted_sender_active {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) :
    s.retired a.inner.sender = none ∨ noticeForSender C s a.inner = true :=
  (receive_iff.mp (receiveDetailed_sealed_iff.mp h)).1.notRetired

theorem noticeForSender_iff {s : State} {m : InnerMessage} :
    noticeForSender C s m = true ↔
      m.contentType = 4 ∧ retirementSubject C s.supports m.content = some m.sender := by
  simp [noticeForSender]

/-- T9 (step 10). If `N` is retired in state `s`, the only Sealed Messages
    with `sender = N` that are accepted in `s` are Retirement Notices that
    carry a Retirement message for `N`; every other content type (Data,
    Acknowledgment, Data Request) is rejected. -/
theorem T9_retired_sender_rejected {now : Nat} {s s' : State} {M N : Bytes} {a : Accepted}
    (hN : s.retired N ≠ none)
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) :
    a.inner.sender = N →
      a.inner.contentType = 4 ∧ retirementSubject C s.supports a.inner.content = some N := by
  intro he
  rcases T9_accepted_sender_active h with h1 | h1
  · exact absurd (he ▸ h1) hN
  · rw [← he]; exact noticeForSender_iff.mp h1

/-! ## T9.2: a status never goes back -/

/-- T9 (one received message, accepted or rejected, of any kind). A retired `N`
    stays retired and a revoked `N` stays revoked; more precisely, the status
    of a retired `N` either stays the same or becomes revoked. -/
theorem T9_status_monotone_step (now : Nat) (s : State) (M : Bytes) (N : Bytes) :
    (s.retired N ≠ none → (stepState C rl now s M).retired N ≠ none) ∧
    (s.retired N = some .revoked → (stepState C rl now s M).retired N = some .revoked) ∧
    (s.retired N ≠ none → (stepState C rl now s M).retired N = s.retired N ∨
      (stepState C rl now s M).retired N = some .revoked) := by
  rcases stepState_retired (C := C) (rl := rl) now s M N with h | ⟨via, M', st, hc, h, -⟩
  · rw [h]; exact ⟨id, id, fun _ => Or.inl rfl⟩
  · obtain ⟨c, -, -, hn⟩ := checkRetirement_some.mp hc
    obtain ⟨h1, h2, -⟩ := nextStatus_mono hn
    rw [h]
    exact ⟨fun _ => by simp, fun hr => absurd hr h1, fun hr => Or.inr (by rw [h2 hr])⟩

/-- T9 (spec "A status therefore never goes back"). Over any sequence of
    received messages, a retired `N` stays retired and a revoked `N` stays
    revoked. -/
theorem T9_status_monotone (N : Bytes) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    (s.retired N ≠ none → (runTrace C rl s Ms).1.retired N ≠ none) ∧
    (s.retired N = some .revoked → (runTrace C rl s Ms).1.retired N = some .revoked)
  | [], _ => ⟨id, id⟩
  | (now, M) :: Ms, s => by
    rw [runTrace_cons_fst]
    obtain ⟨h1, h2, -⟩ := T9_status_monotone_step (C := C) (rl := rl) now s M N
    obtain ⟨i1, i2⟩ := T9_status_monotone N Ms (stepState C rl now s M)
    exact ⟨fun h => i1 (h1 h), fun h => i2 (h2 h)⟩

/-- T9 (corollary of step 10 and monotonicity). If `N` is retired in `s`, the
    only Sealed Messages from `N` accepted in any sequence of messages
    received from `s` on are Retirement Notices that carry a Retirement
    message for `N`. -/
theorem T9_retired_never_accepted (N : Bytes) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    s.retired N ≠ none → ∀ a ∈ (runTrace C rl s Ms).2, a.inner.sender = N →
      a.inner.contentType = 4 ∧ retirementSubject C s.supports a.inner.content = some N
  | [], _, _, a, ha => by simp [runTrace] at ha
  | (now, M) :: Ms, s, hN, a, ha => by
    rcases runTrace_cons_snd C rl s now M Ms a ha with ⟨s', h⟩ | h
    · exact T9_retired_sender_rejected hN h
    · have := T9_retired_never_accepted N Ms _
        ((T9_status_monotone_step (C := C) (rl := rl) now s M N).1 hN) a h
      rwa [stepState_supports] at this

/-- T9 ("From then on, the node rejects every Sealed Message whose `sender` is
    `N`"). In a sequence of received messages `Ms ++ Ms'`, if `N` is retired
    after `Ms`, then none of the Sealed Messages accepted during `Ms'` is from
    `N`. The accepted messages of the whole sequence are those of `Ms`
    followed by those of `Ms'`. -/
theorem T9_once_retired (s : State) (Ms Ms' : List (Nat × Bytes)) (N : Bytes)
    (hN : (runTrace C rl s Ms).1.retired N ≠ none) :
    (runTrace C rl s (Ms ++ Ms')).2
      = (runTrace C rl s Ms).2 ++ (runTrace C rl (runTrace C rl s Ms).1 Ms').2 ∧
    ∀ a ∈ (runTrace C rl (runTrace C rl s Ms).1 Ms').2, a.inner.sender = N →
      a.inner.contentType = 4 ∧ retirementSubject C s.supports a.inner.content = some N :=
  ⟨by rw [runTrace_append], fun a ha he => by
    have := T9_retired_never_accepted N Ms' _ hN a ha he
    rwa [runTrace_supports] at this⟩

/-! ## T9.3: authenticity of the retirement table -/

/-- The holder of an identity key of `N` (suite `X`) signed
    `revocation_signed_data` for `N`. -/
def SignedRevocation (C : Crypto) (signedBy : Suite → Bytes → Bytes → Prop) (X : Suite)
    (N : Bytes) : Prop :=
  ∃ ik, nodeId C X ik = N ∧ signedBy X ik (revocationSignedData X N)

/-- The holder of an identity key of `N` (suite `X`) signed
    `rotation_signed_data` for `N`, the successor (`ns`, `nn`) and the hash `h`
    of the `successor` field. -/
def SignedRotation (C : Crypto) (signedBy : Suite → Bytes → Bytes → Prop) (X : Suite)
    (N : Bytes) (ns : Nat) (nn h : Bytes) : Prop :=
  ∃ ik, nodeId C X ik = N ∧ signedBy X ik (rotationSignedData X N ns nn h)

/-- The successor agreed: `ns` is the byte of a suite, and the holder of an
    identity key whose Node Identifier for that suite is `nn` signed
    `successor_signed_data`. -/
def SuccessorAgreed (C : Crypto) (signedBy : Suite → Bytes → Bytes → Prop) (X : Suite)
    (N : Bytes) (ns : Nat) (nn : Bytes) : Prop :=
  ∃ S nik, Suite.ofByte ns = some S ∧ nodeId C S nik = nn ∧
    signedBy S nik (successorSignedData X N ns nn)

/-- The four conditions of "the successor is verified". -/
theorem successorVerified_some {sup : Suite → Bool} {X : Suite} {b : RotationBody}
    (h : successorVerified C sup X b = true) :
    ∃ S sc, Suite.ofByte b.newSuite = some S ∧ sup S = true ∧
      decodeSuccessor S b.successor = some sc ∧ b.newNodeId = nodeId C S sc.newIk ∧
      C.verify S sc.newIk (successorSignedData X (nodeId C X b.ik) b.newSuite b.newNodeId)
        sc.newSignature = true := by
  unfold successorVerified at h
  split at h
  · rename_i S hS
    simp only [Bool.and_eq_true] at h
    obtain ⟨hsup, h2⟩ := h
    split at h2
    · rename_i sc hsc
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨S, sc, hS, hsup, hsc, h2.1, h2.2⟩
    · cases h2
  · cases h

/-- A receiver that does not support `new_suite` does not verify the successor. -/
theorem successorVerified_unsupported (C : Crypto) {sup : Suite → Bool} (X : Suite)
    {b : RotationBody} (hs : supportsByte sup b.newSuite = false) :
    successorVerified C sup X b = false := by
  unfold supportsByte at hs
  unfold successorVerified
  cases hS : Suite.ofByte b.newSuite with
  | none => rfl
  | some S => rw [hS] at hs; simp only [hs, Bool.false_and]

/-- Rule 1 under unforgeability: a valid Retirement message for `N` was signed
    by the holder of the identity key of `N`; for a Rotation, the signed data
    are the `rotation_signed_data` with the `new_suite`, the `new_node_id` and
    the hash of the `successor` of the message. -/
theorem parseRetirement_signed {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) {sup : Suite → Bool} {X : Suite} {M N : Bytes} {c : RetClaim}
    (h : parseRetirement C sup X M = some (N, c)) :
    match c with
    | .revoke => SignedRevocation C signedBy X N
    | .rotate ns nn hh => SignedRotation C signedBy X N ns nn hh := by
  obtain ⟨msg, hd, -, hc⟩ := parseRetirement_some.mp h
  rcases retClaim_some hc with ⟨b, hb, hv, rfl, rfl⟩ | ⟨b, hb, hv, rfl, rfl⟩
  · exact ⟨b.ik, rfl, hUF _ _ _ _ hv⟩
  · simp only [validRotation, Bool.and_eq_true] at hv
    exact ⟨b.ik, rfl, hUF _ _ _ _ hv.2⟩

/-- What `successorVerifiedIn` says about the message. -/
theorem successorVerifiedIn_some {s : State} {M : Bytes}
    (h : successorVerifiedIn C s M = true) :
    ∃ msg b, decodeMessage s.supports M = some msg ∧ msg.body = .rotation b ∧
      msg.header.suite = s.suite ∧ successorVerified C s.supports s.suite b = true := by
  unfold successorVerifiedIn at h
  split at h
  · rename_i msg hd
    split at h
    · rename_i b hb
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨msg, b, hd, hb, h.1, h.2⟩
    · cases h
  · cases h

/-- T9 (a verified successor agreed). If a node reports the successor of a
    valid Rotation for `N` as verified, then `new_suite` is a suite that the
    node supports and the holder of a key whose Node Identifier for that suite
    is `new_node_id` signed `successor_signed_data` for (`N`, successor).
    Hypothesis: `Unforgeable`. -/
theorem T9_verified_successor_agreed {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) {s : State} {M N : Bytes} {ns : Nat} {nn hh : Bytes}
    (hp : parseRetirement C s.supports s.suite M = some (N, .rotate ns nn hh))
    (hv : successorVerifiedIn C s M = true) :
    supportsByte s.supports ns = true ∧ SuccessorAgreed C signedBy s.suite N ns nn := by
  obtain ⟨msg, b, hd, hb, -, hsv⟩ := successorVerifiedIn_some hv
  obtain ⟨msg', hd', -, hc⟩ := parseRetirement_some.mp hp
  rw [hd] at hd'
  cases hd'
  rw [hb] at hc
  rcases retClaim_some hc with ⟨b', hb', -⟩ | ⟨b', hb', -, rfl, hcl⟩
  · cases hb'
  · cases hb'
    cases hcl
    obtain ⟨S, sc, hS, hsup, -, hn, hver⟩ := successorVerified_some hsv
    refine ⟨?_, S, sc.newIk, hS, hn.symm, hUF _ _ _ _ hver⟩
    simp only [supportsByte, hS, hsup]

/-- T9 (verifying the successor later). "A node that did not support
    `new_suite` when it accepted a Rotation MAY verify the successor later,
    from any copy of a Rotation that agrees with the recorded status; this
    does not change the status": `verifyLater` returns no state, and when it
    succeeds for `N`, the status recorded for `N` is rotated to a successor
    that agreed. Hypothesis: `Unforgeable`. -/
theorem T9_verify_later_sound {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) {s : State} {M N : Bytes}
    (h : verifyLater C s M = some N) :
    ∃ ns nn hh, s.retired N = some (.rotated ns nn hh) ∧
      parseRetirement C s.supports s.suite M = some (N, .rotate ns nn hh) ∧
      SuccessorAgreed C signedBy s.suite N ns nn := by
  unfold verifyLater at h
  cases hp : parseRetirement C s.supports s.suite M with
  | none => rw [hp] at h; cases h
  | some r =>
    obtain ⟨N', c⟩ := r
    rw [hp] at h
    cases c with
    | revoke => cases h
    | rotate ns nn hh =>
      simp only at h
      split at h
      · rename_i hc
        cases h
        exact ⟨ns, nn, hh, hc.1, rfl, (T9_verified_successor_agreed hUF hp hc.2).2⟩
      · cases h

/-- T9 (authenticity, spec "Security Considerations: Retirement"). If a node
    accepts a message (of any kind) after which `N` is retired, while `N` was
    active before, then: if the new status is revoked, the holder of an
    identity key of `N` signed `revocation_signed_data` for `N`; if it is
    rotated with (`ns`, `nn`, `h`), the holder of an identity key of `N`
    signed `rotation_signed_data` for `N`, (`ns`, `nn`) and the successor hash
    `h`. Hypothesis: `Unforgeable`. -/
theorem T9_retirement_authentic {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) {now : Nat} {s s' : State} {M N : Bytes} {e : Event}
    {st : RetStatus} (h : receiveDetailed C rl now s M = some (s', e))
    (h0 : s.retired N = none) (h1 : s'.retired N = some st) :
    match st with
    | .revoked => SignedRevocation C signedBy s.suite N
    | .rotated ns nn hh => SignedRotation C signedBy s.suite N ns nn hh := by
  rcases step_retired h N with heq | ⟨via, M', st', hc, hst, -⟩
  · rw [heq, h0] at h1; cases h1
  · rw [hst] at h1
    cases h1
    obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp hc
    rw [h0] at hn
    have hs := parseRetirement_signed hUF hp
    rcases nextStatus_some hn with ⟨-, rfl, rfl⟩ | ⟨ns, nn, hh, -, rfl, rfl⟩ | ⟨_, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, h, -⟩
    · exact hs
    · exact hs
    · cases h
    · cases h

/-- T9 (authenticity, unique signer). Under `NodeIdInjective` as well, the
    signer is the holder of EVERY identity key whose Node Identifier is `N`
    (there is only one). -/
theorem T9_retirement_authentic_unique {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) (hInj : NodeIdInjective C) {now : Nat} {s s' : State}
    {M N : Bytes} {e : Event} {st : RetStatus}
    (h : receiveDetailed C rl now s M = some (s', e))
    (h0 : s.retired N = none) (h1 : s'.retired N = some st) :
    ∀ ik, nodeId C s.suite ik = N →
      match st with
      | .revoked => signedBy s.suite ik (revocationSignedData s.suite N)
      | .rotated ns nn hh => signedBy s.suite ik (rotationSignedData s.suite N ns nn hh) := by
  intro ik hik
  have := T9_retirement_authentic hUF h h0 h1
  cases st with
  | revoked =>
    obtain ⟨ik', h1, h2⟩ := this
    rw [hInj _ _ _ (hik.trans h1.symm)]; exact h2
  | rotated ns nn hh =>
    obtain ⟨ik', h1, h2⟩ := this
    rw [hInj _ _ _ (hik.trans h1.symm)]
    exact h2

/-- What justifies a recorded status: for rotated, a signed Rotation with the
    recorded `new_suite`, `new_node_id` and successor hash; for revoked, a
    signed Revocation, or two signed Rotations that conflict. -/
def StatusJustified (C : Crypto) (signedBy : Suite → Bytes → Bytes → Prop) (X : Suite)
    (N : Bytes) : Option RetStatus → Prop
  | none => True
  | some (.rotated ns nn h) => SignedRotation C signedBy X N ns nn h
  | some .revoked => SignedRevocation C signedBy X N ∨
      ∃ ns nn h ns' nn' h', ¬ (ns' = ns ∧ nn' = nn ∧ h' = h) ∧
        SignedRotation C signedBy X N ns nn h ∧ SignedRotation C signedBy X N ns' nn' h'

/-- Every entry of the retirement table is justified by signatures. -/
def TableJustified (C : Crypto) (signedBy : Suite → Bytes → Bytes → Prop) (s : State) : Prop :=
  ∀ N, StatusJustified C signedBy s.suite N (s.retired N)

/-- T9 (authenticity, invariant form). One received message keeps every entry
    of the retirement table justified. Hypothesis: `Unforgeable`. -/
theorem T9_table_justified_step {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) (now : Nat) (s : State) (M : Bytes)
    (hJ : TableJustified C signedBy s) : TableJustified C signedBy (stepState C rl now s M) := by
  intro N
  rw [stepState_suite]
  rcases stepState_retired (C := C) (rl := rl) now s M N with heq | ⟨via, M', st, hc, hst, -⟩
  · rw [heq]; exact hJ N
  · rw [hst]
    obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp hc
    have hs := parseRetirement_signed hUF hp
    have hold := hJ N
    rcases nextStatus_some hn with ⟨-, rfl, rfl⟩ | ⟨ns, nn, hh, -, rfl, rfl⟩ |
      ⟨ns, nn, hh, -, rfl, rfl⟩ | ⟨ns, nn, hh, ns', nn', hh', ho, rfl, hne, rfl⟩
    · exact Or.inl hs
    · exact hs
    · exact Or.inl hs
    · rw [ho] at hold
      exact Or.inr ⟨ns, nn, hh, ns', nn', hh', hne, hold, hs⟩

/-- T9 (authenticity, over a trace). Starting from a justified table (for
    example an empty one), after any sequence of received messages every
    rotated `N` has a Rotation to its recorded successor signed with its
    identity key, and every revoked `N` has a Revocation signed with its
    identity key, or two such Rotations that conflict.
    Hypothesis: `Unforgeable`. -/
theorem T9_table_justified {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    TableJustified C signedBy s → TableJustified C signedBy (runTrace C rl s Ms).1
  | [], _, hJ => hJ
  | (now, M) :: Ms, s, hJ => by
    rw [runTrace_cons_fst]
    exact T9_table_justified hUF Ms _ (T9_table_justified_step hUF now s M hJ)

/-- A state with an empty retirement table is justified. -/
theorem tableJustified_of_empty (signedBy : Suite → Bytes → Bytes → Prop) (s : State)
    (h : ∀ N, s.retired N = none) : TableJustified C signedBy s := by
  intro N; rw [h N]; trivial

/-! ## T9.4: rejection changes nothing; frame of an accepted Retirement message -/

/-- T9 (a rejected message changes no state). This is T2 for the extended
    `receive`: it covers a rejected Revocation or Rotation and a rejected
    Sealed Message that carries a Retirement Notice. -/
theorem T9_reject_unchanged {now : Nat} {s : State} {M : Bytes}
    (h : receive C rl now s M = none) : stepState C rl now s M = s :=
  T2_reject_unchanged h

/-- T9 (step 11). An accepted Retirement Notice carries a Retirement message
    that passes rules 1–3 in the state in which the Sealed Message is received,
    and `a.retirement` is its effect. -/
theorem T9_notice_checked {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (h4 : a.inner.contentType = 4) :
    ∃ N st, a.retirement = some (N, st) ∧
      checkRetirement C s (some a.inner.sender) a.inner.content = some (N, st) := by
  obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  rcases noticeCheck_some.mp hA.notice with ⟨hne, -⟩ | ⟨-, N, st, h1, h2⟩
  · exact absurd h4 hne
  · exact ⟨N, st, h1, h2⟩

/-- T9 (step 11, contrapositive). A Sealed Message that carries a Retirement
    Notice whose content the node does not accept as a Retirement message is
    not accepted. With `T9_reject_unchanged`, it changes no state: no prekey is
    deleted and no peer record is created or updated. -/
theorem T9_notice_rejected {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h4 : a.inner.contentType = 4)
    (hc : checkRetirement C s (some a.inner.sender) a.inner.content = none) :
    receiveDetailed C rl now s M ≠ some (s', .sealed a) := by
  intro h
  obtain ⟨N, st, -, h2⟩ := T9_notice_checked h h4
  rw [hc] at h2; cases h2

/-- T9 (frame of an accepted Revocation or Rotation message). The message
    passed rules 1–3: it is valid for `N` (claim `c`), it concerns the node, and
    it changes the status of `N` according to the table. The state changes only
    in the retirement status of `N`, which becomes `st`, in the outstanding
    Fetches (none for `N` remains, the others are kept), in the held Bundles
    (those of `N` are discarded, the others are kept) and, only if `N` is the
    node's own identifier, in the node's own retirement. -/
theorem T9_retirement_frame {now : Nat} {s s' : State} {M N : Bytes} {st : RetStatus}
    (h : receiveDetailed C rl now s M = some (s', .retirement N st)) :
    (∃ c, parseRetirement C s.supports s.suite M = some (N, c) ∧
      concernedBy C s none N = true ∧ nextStatus c (s.retired N) = some st) ∧
    s'.suite = s.suite ∧ s'.ikPk = s.ikPk ∧ s'.ikSk = s.ikSk ∧ s'.prekeys = s.prekeys ∧
    s'.sequence = s.sequence ∧ s'.peers = s.peers ∧ s'.usedOneTime = s.usedOneTime ∧
    s'.otherSuites = s.otherSuites ∧ s'.presigned = s.presigned ∧
    s'.nextPrekeyId = s.nextPrekeyId ∧
    s'.retired N = some st ∧ (∀ n, n ≠ N → s'.retired n = s.retired n) ∧
    N ∉ s'.pendingFetches ∧ (∀ n, n ≠ N → (n ∈ s'.pendingFetches ↔ n ∈ s.pendingFetches)) ∧
    (∀ x, x ∈ s'.bundles ↔ x ∈ s.bundles ∧ x.1 ≠ N) ∧
    (N ≠ s.ownId C → s'.own = s.own) := by
  obtain ⟨hc, rfl⟩ := processRetirement_some.mp (receiveDetailed_retirement h)
  refine ⟨checkRetirement_some.mp hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [applyRetirement]
  · intro n hn; simp [applyRetirement, hn]
  · simp [applyRetirement]
  · intro n hn; simp [applyRetirement, hn]
  · intro x; simp [applyRetirement]
  · intro hn; simp [applyRetirement, hn]

/-! ## T9.5: a status is recorded only for a Node Identifier that concerns the node -/

/-- T9 (rule 2). A node does not record a status for an `N` other than its own
    Node Identifier for which it had no peer record, no status, no outstanding
    Fetch and no held Bundle, with one exception: a Retirement Notice whose
    `sender` is `N` itself, and then the same step creates the peer record of
    `N` (which is subject to the limit of step 11). So after any received
    message `N` is still active, or `N` has a peer record. -/
theorem T9_concerned_only (now : Nat) (s : State) (M : Bytes) (N : Bytes)
    (hp : s.peers N = none) (hpe : s.peersElsewhere N = false) (hr : s.retired N = none)
    (hf : N ∉ s.pendingFetches) (hb : ∀ x ∈ s.bundles, x.1 ≠ N) (hown : N ≠ s.ownId C)
    (hoi : N ∉ s.ownIds) :
    (stepState C rl now s M).retired N = none ∨ (stepState C rl now s M).peers N ≠ none := by
  rcases stepState_retired (C := C) (rl := rl) now s M N with heq | ⟨via, M', st, hc, -, hv⟩
  · rw [heq, hr]; exact Or.inl rfl
  · obtain ⟨c, -, hcon, -⟩ := checkRetirement_some.mp hc
    rcases concernedBy_iff.mp hcon with hcon | hcon | hcon
    · simp only [State.concerned, hp, hpe, hr, Option.isSome_none, Bool.false_or, Bool.or_eq_true,
        List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hcon
      rcases hcon with h | ⟨x, hx, hxN⟩
      · exact absurd h hf
      · exact absurd hxN (hb x hx)
    · rcases hcon with h | h
      · exact absurd h.2 hown
      · exact absurd h hoi
    · exact Or.inr (hv N hcon)

theorem runTrace_peers_persist (N : Bytes) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    s.peers N ≠ none → (runTrace C rl s Ms).1.peers N ≠ none
  | [], _, h => h
  | (now, M) :: Ms, s, h => by
    rw [runTrace_cons_fst]
    refine runTrace_peers_persist N Ms _ ?_
    cases hp : s.peers N with
    | none => exact absurd hp h
    | some r =>
      obtain ⟨r', hr', -⟩ := T3_peer_records_persist (C := C) (rl := rl) now s M N r hp
      rw [hr']; simp

/-- A Bundle held after a receive step was held before, or was accepted in
    answer to an outstanding Fetch. -/
theorem stepState_bundles (now : Nat) (s : State) (M : Bytes) :
    ∀ x ∈ (stepState C rl now s M).bundles, x ∈ s.bundles ∨ x.1 ∈ s.pendingFetches := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs
      rw [acceptState_bundles]
      intro x hx
      split at hx
      · exact Or.inl (List.mem_filter.mp hx).1
      · exact Or.inl hx
    · obtain ⟨rfl, hN, -⟩ := processBundle_some hb
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr hN
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
      exact fun x hx => Or.inl (List.mem_filter.mp hx).1
  · exact fun _ h => Or.inl h

theorem stepState_ownIds (now : Nat) (s : State) (M : Bytes) :
    (stepState C rl now s M).ownIds = s.ownIds ∧
    (stepState C rl now s M).peersElsewhere = s.peersElsewhere := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs; simp
    · obtain ⟨rfl, -⟩ := processBundle_some hb; exact ⟨rfl, rfl⟩
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem stepState_ownId (now : Nat) (s : State) (M : Bytes) :
    (stepState C rl now s M).ownId C = s.ownId C := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs; simp
    · obtain ⟨rfl, -⟩ := processBundle_some hb; rfl
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr; rfl
  · rfl

/-- T9 (rule 2, over a trace; spec "The retirement table does not add to this").
    After any sequence of received messages, every retired `N` was already
    retired at the start, or has a peer record, or had an outstanding Fetch or a
    held Bundle at the start, or is one of the node's own Node Identifiers, or
    has a peer record in the peer table of another identity key of the suite.
    So the retirement table grows by at most one entry for each peer record
    and each Fetch the node sent, plus one for each identity key of the node. -/
theorem T9_concerned_only_trace (N : Bytes) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    (runTrace C rl s Ms).1.retired N ≠ none →
    s.retired N ≠ none ∨ (runTrace C rl s Ms).1.peers N ≠ none ∨ N ∈ s.pendingFetches ∨
      (∃ x ∈ s.bundles, x.1 = N) ∨ N = s.ownId C ∨ N ∈ s.ownIds ∨ s.peersElsewhere N = true
  | [], _, h => Or.inl h
  | (now, M) :: Ms, s, h => by
    rw [runTrace_cons_fst] at h ⊢
    rcases T9_concerned_only_trace N Ms _ h with h1 | h1 | h1 | ⟨x, hx, rfl⟩ | h1
    · by_cases hr : s.retired N = none
      · by_cases hf : N ∈ s.pendingFetches
        · exact Or.inr (Or.inr (Or.inl hf))
        · by_cases hb : ∀ x ∈ s.bundles, x.1 ≠ N
          · by_cases hown : N = s.ownId C
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hown))))
            · by_cases hoi : N ∈ s.ownIds
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hoi)))))
              by_cases hpe : s.peersElsewhere N = true
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpe)))))
              have hpe' : s.peersElsewhere N = false := by simpa using hpe
              by_cases hp : s.peers N = none
              · rcases T9_concerned_only (C := C) (rl := rl) now s M N hp hpe' hr hf hb hown hoi
                  with h2 | h2
                · exact absurd h2 h1
                · exact Or.inr (Or.inl (runTrace_peers_persist N Ms _ h2))
              · right; left
                refine runTrace_peers_persist N Ms _ ?_
                cases hp' : s.peers N with
                | none => exact absurd hp' hp
                | some r =>
                  obtain ⟨r', hr', -⟩ :=
                    T3_peer_records_persist (C := C) (rl := rl) now s M N r hp'
                  rw [hr']; simp
          · right; right; right; left
            apply Classical.byContradiction
            intro hne
            exact hb fun x hx hxN => hne ⟨x, hx, hxN⟩
      · exact Or.inl hr
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl (stepState_pending_subset now s M N h1)))
    · rcases stepState_bundles now s M x hx with h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, h2, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl h2))
    · rw [stepState_ownId, (stepState_ownIds now s M).1, (stepState_ownIds now s M).2] at h1
      exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

/-! ## T9.6: no Bundle for a retired Node Identifier -/

/-- T9 ("Processing a Bundle"). An accepted Bundle is never for a retired `N`. -/
theorem T9_bundle_not_retired {now : Nat} {s s' : State} {M N : Bytes} {b : BundleBody}
    (h : receiveDetailed C rl now s M = some (s', .bundle N b)) : s.retired N = none :=
  (processBundle_some (receiveDetailed_bundle h)).2.2.2

/-- T9 ("From then on, the node rejects … every Bundle for `N`"). If `N` is
    retired after a sequence of received messages, no Bundle for `N` is accepted
    afterwards, at any time. -/
theorem T9_no_bundle_once_retired (s : State) (Ms : List (Nat × Bytes)) (N : Bytes)
    (hN : (runTrace C rl s Ms).1.retired N ≠ none) (now : Nat) (M : Bytes) (s' : State)
    (b : BundleBody) :
    receiveDetailed C rl now (runTrace C rl s Ms).1 M ≠ some (s', .bundle N b) :=
  fun h => hN (T9_bundle_not_retired h)

/-- T9 ("A sender MUST NOT send a Sealed Message to a Node Identifier that is
    retired"). The guarded send refuses a retired recipient. -/
theorem T9_no_send_to_retired (snd : State) (N : Bytes) (b : BundleBody) (ctype : Nat)
    (content rand : Bytes) (hN : snd.retired N ≠ none) :
    sendChecked C snd N b ctype content rand = none := by
  unfold sendChecked
  cases h : snd.retired N with
  | none => exact absurd h hN
  | some _ => rfl

/-! ## Rules 1–3 are sufficient: acceptance of a Retirement message -/

/-- A message that passes rule 1 at some receiver is dispatched to the
    Retirement branch by every node of its suite. -/
theorem receiveDetailed_of_retirement {now : Nat} {s : State} {sup : Suite → Bool} {M N : Bytes}
    {c : RetClaim} (hM : parseRetirement C sup s.suite M = some (N, c)) :
    receiveDetailed C rl now s M
      = (processRetirement C now s M).map fun r => (r.1, .retirement r.2.1 r.2.2) := by
  obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp hM
  obtain ⟨body, hh, hl, h8⟩ := decodeMessage_header (sup' := (· == s.suite)) hd (by simp [hs])
  rw [receiveDetailed_eq h8 hh hl]
  have ht := decodeMessage_type hd
  rcases retClaim_some hc with ⟨b, hb, -⟩ | ⟨b, hb, -⟩ <;>
    simp [ht, hb, Body.msgType]

/-- T9 (rules 1–3 are exactly the acceptance condition). A message of type 0x05
    or 0x06 that passes rules 1–3 is accepted: the node records the new status,
    no Fetch for `N` remains outstanding, and the application is informed of
    `N` and its new status. -/
theorem T9_rules_complete {now : Nat} {s : State} {M N : Bytes} {st : RetStatus}
    (h : checkRetirement C s none M = some (N, st)) :
    receive C rl now s M = some (applyRetirement C now s N st, .retirement N st) := by
  obtain ⟨c, hp, -, -⟩ := checkRetirement_some.mp h
  unfold receive
  rw [receiveDetailed_of_retirement hp]
  simp only [processRetirement, h]
  rfl

theorem stepState_of_receive {now : Nat} {s s' : State} {M : Bytes} {o : Outcome}
    (h : receive C rl now s M = some (s', o)) : stepState C rl now s M = s' := by
  unfold receive at h
  unfold stepState
  cases hx : receiveDetailed C rl now s M with
  | none => rw [hx] at h; cases h
  | some p =>
    rw [hx] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1

/-! ## T9.7: equivocation and revocation -/

/-- A Node Identifier that has a status concerns the node (rule 2). -/
theorem concernedBy_of_status {s : State} {N : Bytes} (via : Option Bytes)
    (h : s.retired N ≠ none) : concernedBy C s via N = true := by
  refine concernedBy_iff.mpr (Or.inl ?_)
  cases hr : s.retired N with
  | none => exact absurd hr h
  | some _ => simp [State.concerned, hr]

/-- T9 (conflict). If `N` is rotated by a Rotation with (`ns`, `nn`, `h`), a
    valid Rotation for `N` that conflicts with it passes rules 1–3 and makes
    `N` revoked, whether it is received directly or in a Retirement Notice. -/
theorem T9_equivocation_check {s : State} {via : Option Bytes} {M N : Bytes} {ns ns' : Nat}
    {nn nn' h h' : Bytes} (hst : s.retired N = some (.rotated ns nn h))
    (hM : parseRetirement C s.supports s.suite M = some (N, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    checkRetirement C s via M = some (N, .revoked) :=
  checkRetirement_some.mpr ⟨_, hM, concernedBy_of_status via (by rw [hst]; simp),
    by rw [hst]; exact nextStatus_rotate_other hne⟩

/-- T9 (conflict, spec "Two Rotations that conflict"). After a Rotation with
    (`ns`, `nn`, `h`) was accepted for `N`, a valid Rotation for `N` that
    conflicts with it is accepted and makes `N` revoked. -/
theorem T9_equivocation_revokes {now : Nat} {s : State} {M N : Bytes} {ns ns' : Nat}
    {nn nn' h h' : Bytes} (hst : s.retired N = some (.rotated ns nn h))
    (hM : parseRetirement C s.supports s.suite M = some (N, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    receive C rl now s M = some (applyRetirement C now s N .revoked, .retirement N .revoked) ∧
    (applyRetirement C now s N .revoked).retired N = some .revoked :=
  ⟨T9_rules_complete (T9_equivocation_check hst hM hne), by simp [applyRetirement]⟩

/-- T9 (a Rotation that agrees with the recorded one changes nothing: it is
    rejected). -/
theorem T9_same_rotation_rejected {now : Nat} {s : State} {M N : Bytes} {ns : Nat}
    {nn h : Bytes} (hst : s.retired N = some (.rotated ns nn h))
    (hM : parseRetirement C s.supports s.suite M = some (N, .rotate ns nn h)) :
    receive C rl now s M = none := by
  have hc : checkRetirement C s none M = none := by
    cases h : checkRetirement C s none M with
    | none => rfl
    | some r =>
      obtain ⟨N', st⟩ := r
      obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp h
      rw [hM] at hp
      cases hp
      rw [hst, nextStatus_rotate_same] at hn
      cases hn
  unfold receive
  rw [receiveDetailed_of_retirement hM]
  simp only [processRetirement, hc]
  rfl

/-- T9 ("A Revocation also applies after a Rotation"). A valid Revocation for an
    `N` that concerns the node makes `N` revoked from any status other than
    revoked (active or rotated). -/
theorem T9_revocation_revokes {now : Nat} {s : State} {M N : Bytes}
    (hM : parseRetirement C s.supports s.suite M = some (N, .revoke))
    (hc : concernedBy C s none N = true) (hst : s.retired N ≠ some .revoked) :
    receive C rl now s M = some (applyRetirement C now s N .revoked, .retirement N .revoked) ∧
    (applyRetirement C now s N .revoked).retired N = some .revoked :=
  ⟨T9_rules_complete (checkRetirement_some.mpr ⟨_, hM, hc, nextStatus_revoke hst⟩),
    by simp [applyRetirement]⟩

/-- T9 (a revoked `N` stays as it is: every Retirement message for it is
    rejected, received directly or in a Retirement Notice). -/
theorem T9_revoked_final {s : State} {via : Option Bytes} {M N : Bytes} {st : RetStatus}
    (hst : s.retired N = some .revoked) : checkRetirement C s via M ≠ some (N, st) := by
  intro h
  obtain ⟨c, -, -, hn⟩ := checkRetirement_some.mp h
  rw [hst, nextStatus_revoked] at hn
  cases hn

/-! ## The validity of a Retirement message is the same for every receiver
    (spec "Rotation": "Every party that supports `suite` therefore reaches the
    same decision on the same Rotation, whichever other suites it supports") -/

theorem parseRetirement_of_sup {sup sup' : Suite → Bool} {X : Suite} (hX' : sup' X = true)
    {M : Bytes} {r : Bytes × RetClaim} (h : parseRetirement C sup X M = some r) :
    parseRetirement C sup' X M = some r := by
  obtain ⟨N, c⟩ := r
  obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp h
  exact parseRetirement_some.mpr ⟨msg, (decodeMessage_iff sup' M msg).mpr
    ⟨((decodeMessage_iff sup M msg).mp hd).1, by rw [hs]; exact hX'⟩, hs, hc⟩

/-- T9 (validity does not depend on the receiver). Two parties that support
    the suite `X`, whichever other suites each supports, make the same
    decision on every byte string as a Retirement message of suite `X`: both
    reject it, or both find it valid with the same Node Identifier and the
    same claim. -/
theorem T9_validity_same_for_all {sup sup' : Suite → Bool} {X : Suite} (hX : sup X = true)
    (hX' : sup' X = true) (M : Bytes) :
    parseRetirement C sup X M = parseRetirement C sup' X M := by
  cases h : parseRetirement C sup X M with
  | some r => exact (parseRetirement_of_sup hX' h).symm
  | none =>
    cases h' : parseRetirement C sup' X M with
    | none => rfl
    | some r => rw [parseRetirement_of_sup hX h'] at h; cases h

theorem State.supports_suite (s : State) : s.supports s.suite = true := by
  simp [State.supports]

/-- T9 (two Rotations that conflict, node). Let `R1` and `R2` be valid
    Rotations of `N` that conflict. Every node of that suite, whichever other
    suites it supports, that is concerned by `N`, has `N` active and receives
    `R1` then `R2` ends with `N` revoked. -/
theorem T9_conflicting_rotations_revoke {now now' : Nat} {s : State} {R1 R2 N : Bytes}
    {ns1 ns2 : Nat} {nn1 nn2 h1 h2 : Bytes}
    (p1 : parseRetirement C (fun _ => true) s.suite R1 = some (N, .rotate ns1 nn1 h1))
    (p2 : parseRetirement C (fun _ => true) s.suite R2 = some (N, .rotate ns2 nn2 h2))
    (hne : ¬ (ns2 = ns1 ∧ nn2 = nn1 ∧ h2 = h1))
    (hc : concernedBy C s none N = true) (ha : s.retired N = none) :
    (runTrace C rl s [(now, R1), (now', R2)]).1.retired N = some .revoked := by
  have p1 := parseRetirement_of_sup (sup' := s.supports) s.supports_suite p1
  have p2 := parseRetirement_of_sup (sup' := s.supports) s.supports_suite p2
  have e1 : stepState C rl now s R1 = applyRetirement C now s N (.rotated ns1 nn1 h1) :=
    stepState_of_receive (T9_rules_complete (rl := rl) (now := now)
      (checkRetirement_some.mpr ⟨_, p1, hc, by rw [ha]; rfl⟩))
  have e2 := stepState_of_receive (T9_equivocation_revokes (rl := rl) (now := now')
    (s := applyRetirement C now s N (.rotated ns1 nn1 h1)) (N := N) (ns := ns1) (nn := nn1)
    (h := h1) (M := R2) (by simp [applyRetirement]) p2 hne).1
  simp only [runTrace_cons_fst]
  rw [e1, e2]
  simp [applyRetirement, runTrace]

/-! ## T9.9: completeness (uses `Crypto.Correct`) -/

theorem nik_nsig_lt (X : Suite) : Nik X + Nsig X < 256 ^ 4 := by
  cases X <;> decide

theorem rotation_len_lt (X X' : Suite) : Nik X + 33 + Nsig X + (Nik X' + Nsig X') < 256 ^ 4 := by
  cases X <;> cases X' <;> decide

theorem Suite.toByte_lt (X : Suite) : X.toByte < 256 := by cases X <;> decide

theorem Suite.toByte_inj {X Y : Suite} (h : X.toByte = Y.toByte) : X = Y := by
  cases X <;> cases Y <;> first | rfl | cases h

/-- A Revocation message with fields of the right sizes decodes to itself. -/
theorem decode_revocationMessage (sup : Suite → Bool) (X : Suite) (b : RevocationBody)
    (hX : sup X = true) (h1 : b.ik.length = Nik X) (h2 : b.signature.length = Nsig X) :
    decodeMessage sup (revocationMessage X b)
      = some ⟨⟨0x01, .revocation, X, 0x00, Nik X + Nsig X⟩, .revocation b⟩ := by
  apply T1_message_decode_encode
  simp only [WfMessage, messageCodec, Codec.iso, Codec.seq, Codec.exact, headerCodec_wf,
    bodyCodec, revocationCodec_wf, revocationCodec_enc, List.length_append, h1, h2, and_true,
    true_and]
  exact ⟨hX, nik_nsig_lt X⟩

/-- A Rotation message whose signed fields have the right sizes decodes to
    itself, whatever its `new_suite` and its `successor`, at every receiver
    that supports its `suite`. -/
theorem decode_rotationMessage (sup : Suite → Bool) (X : Suite) (b : RotationBody)
    (hX : sup X = true) (h1 : b.ik.length = Nik X) (h2 : b.newSuite < 256)
    (h3 : b.newNodeId.length = 32) (h4 : b.signature.length = Nsig X)
    (hlen : Nik X + 33 + Nsig X + b.successor.length < 256 ^ 4) :
    decodeMessage sup (rotationMessage X b)
      = some ⟨⟨0x01, .rotation, X, 0x00, Nik X + 33 + Nsig X + b.successor.length⟩,
          .rotation b⟩ := by
  apply T1_message_decode_encode
  simp only [WfMessage, messageCodec, Codec.iso, Codec.seq, Codec.exact, headerCodec_wf,
    bodyCodec, rotationCodec_wf, rotationCodec_enc, List.length_append, h1, h3, h4,
    u8, encodeBE_length, and_true, true_and]
  refine ⟨⟨hX, hlen⟩, ?_, ?_⟩ <;> first | omega | exact ⟨h2, by omega⟩ | (constructor <;> omega)

/-- An honest Revocation passes rule 1 at every receiver that supports its suite. -/
theorem parse_buildRevocation (hC : C.Correct) (sup : Suite → Bool) (X : Suite) (r : Bytes)
    (hX : sup X = true) :
    parseRetirement C sup X (buildRevocation C X (C.sigKeyGen X r).1 (C.sigKeyGen X r).2)
      = some (nodeId C X (C.sigKeyGen X r).2, .revoke) := by
  refine parseRetirement_some.mpr ⟨_, decode_revocationMessage sup X _ hX (hC.ik_length _ _)
    (hC.sig_length _ _ _), rfl, ?_⟩
  simp [retClaim, validRevocation, hC.verify_sign]

/-- "A registered suite MUST have `Nik + Nsig` at most 16384" (spec "IANA
    Considerations"): it holds for the two suites of the document, so the
    `successor` of an honest Rotation satisfies condition 2. -/
theorem suite_successor_le (X : Suite) : Nik X + Nsig X ≤ maxSuccessor := by
  cases X <;> decide

theorem honestSuccessor_length (hC : C.Correct) (X : Suite) (ikPk : Bytes) (X' : Suite)
    (r' : Bytes) :
    (honestSuccessor C X ikPk X' (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2).length
      = Nik X' + Nsig X' := by
  rw [honestSuccessor, List.length_append, hC.ik_length, signSuccessor, hC.sig_length]

/-- An honest Rotation, with both signatures, passes rule 1 at every receiver
    that supports its suite, whether or not the receiver supports the suite of
    the successor. -/
theorem parse_buildRotation (hC : C.Correct) (sup : Suite → Bool) (X : Suite) (r : Bytes)
    (X' : Suite) (r' : Bytes) (hX : sup X = true)
    (hne : X' ≠ X ∨ nodeId C X' (C.sigKeyGen X' r').2 ≠ nodeId C X (C.sigKeyGen X r).2) :
    parseRetirement C sup X (buildRotation C X (C.sigKeyGen X r).1 (C.sigKeyGen X r).2 X'
        (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2)
      = some (nodeId C X (C.sigKeyGen X r).2,
          .rotate X'.toByte (nodeId C X' (C.sigKeyGen X' r').2)
            (C.sha256 (honestSuccessor C X (C.sigKeyGen X r).2 X' (C.sigKeyGen X' r').1
              (C.sigKeyGen X' r').2))) := by
  have hsl := honestSuccessor_length hC X (C.sigKeyGen X r).2 X' r'
  have hle := suite_successor_le X'
  refine parseRetirement_some.mpr ⟨_, decode_rotationMessage sup X _ hX (hC.ik_length _ _)
    (Suite.toByte_lt X') (hC.sha256_length _) (hC.sig_length _ _ _)
    (by rw [show ∀ a b : Bytes, (a ++ b) = a ++ b from fun _ _ => rfl]
        have := rotation_len_lt X X'
        unfold honestSuccessor at hsl
        simp only at hsl ⊢
        rw [hsl]; exact this), rfl, ?_⟩
  have hne' : (X'.toByte != X.toByte
      || nodeId C X' (C.sigKeyGen X' r').2 != nodeId C X (C.sigKeyGen X r).2) = true := by
    rcases hne with h | h
    · have : X'.toByte ≠ X.toByte := fun e => h (Suite.toByte_inj e)
      simp [this]
    · simp [h]
  have hlen : ((C.sigKeyGen X' r').2 ++ signSuccessor C X (nodeId C X (C.sigKeyGen X r).2) X'
      (C.sigKeyGen X' r').1 (nodeId C X' (C.sigKeyGen X' r').2)).length ≤ maxSuccessor := by
    have h := hsl
    unfold honestSuccessor at h
    omega
  simp only [retClaim, validRotation, hne', hC.verify_sign, hlen, decide_true, Bool.and_self,
    ↓reduceIte, honestSuccessor]

/-- T9 (completeness of the successor check). A node that supports the suite
    of the successor verifies the successor of an honest Rotation, in which
    the successor key signed `successor_signed_data`.
    Hypothesis: `Crypto.Correct`. -/
theorem T9_honest_successor_verified (hC : C.Correct) (rcv : State) (r : Bytes) (X' : Suite)
    (r' : Bytes) (hsup : rcv.supports X' = true) :
    successorVerifiedIn C rcv
      (buildRotation C rcv.suite (C.sigKeyGen rcv.suite r).1 (C.sigKeyGen rcv.suite r).2 X'
        (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2) = true := by
  have hsl := honestSuccessor_length hC rcv.suite (C.sigKeyGen rcv.suite r).2 X' r'
  unfold honestSuccessor at hsl
  have hdec := decode_rotationMessage rcv.supports rcv.suite
    ⟨(C.sigKeyGen rcv.suite r).2, X'.toByte, nodeId C X' (C.sigKeyGen X' r').2,
      C.sign rcv.suite (C.sigKeyGen rcv.suite r).1
        (rotationSignedData rcv.suite (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) X'.toByte
          (nodeId C X' (C.sigKeyGen X' r').2)
          (C.sha256 ((C.sigKeyGen X' r').2 ++ signSuccessor C rcv.suite
            (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) X' (C.sigKeyGen X' r').1
            (nodeId C X' (C.sigKeyGen X' r').2)))),
      (C.sigKeyGen X' r').2 ++ signSuccessor C rcv.suite
        (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) X' (C.sigKeyGen X' r').1
        (nodeId C X' (C.sigKeyGen X' r').2)⟩
    rcv.supports_suite (hC.ik_length _ _) (Suite.toByte_lt X') (hC.sha256_length _)
    (hC.sig_length _ _ _) (by simp only; rw [hsl]; exact rotation_len_lt rcv.suite X')
  have hd := (T1_successor X' ⟨(C.sigKeyGen X' r').2,
      signSuccessor C rcv.suite (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) X'
        (C.sigKeyGen X' r').1 (nodeId C X' (C.sigKeyGen X' r').2)⟩ []).1 (hC.ik_length _ _)
      (by rw [signSuccessor, hC.sig_length])
  simp only at hd
  unfold successorVerifiedIn
  unfold buildRotation buildRotationWith
  rw [hdec]
  simp only [successorVerified, Suite.ofByte_toByte, hsup, hd, beq_self_eq_true, Bool.true_and]
  simp [signSuccessor, hC.verify_sign]

/-- T9 (completeness, Revocation). An honestly built Revocation of an identity
    key of the node's suite is accepted by a node that is concerned by `N` and
    has not recorded `N` as revoked (so `N` is active or rotated); `N` is then
    revoked. Hypothesis: `Crypto.Correct`. -/
theorem T9_revocation_complete (hC : C.Correct) (now : Nat) (rcv : State) (r : Bytes)
    (hc : concernedBy C rcv none (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) = true)
    (hst : rcv.retired (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) ≠ some .revoked) :
    receive C rl now rcv
        (buildRevocation C rcv.suite (C.sigKeyGen rcv.suite r).1 (C.sigKeyGen rcv.suite r).2)
      = some (applyRetirement C now rcv (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) .revoked,
          .retirement (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) .revoked) :=
  (T9_revocation_revokes
    (parse_buildRevocation hC rcv.supports rcv.suite r (by simp [State.supports])) hc hst).1

/-- T9 (completeness, Rotation). An honestly built Rotation, signed with the
    retired key and with the successor key, is accepted by every node of its
    suite that is concerned by `N` and has `N` active, whether or not the node
    supports the suite of the successor; `N` is then rotated to the successor.
    Hypothesis: `Crypto.Correct`. -/
theorem T9_rotation_complete (hC : C.Correct) (now : Nat) (rcv : State) (r : Bytes)
    (X' : Suite) (r' : Bytes)
    (hne : X' ≠ rcv.suite ∨ nodeId C X' (C.sigKeyGen X' r').2
      ≠ nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2)
    (hc : concernedBy C rcv none (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) = true)
    (hst : rcv.retired (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) = none) :
    receive C rl now rcv
        (buildRotation C rcv.suite (C.sigKeyGen rcv.suite r).1 (C.sigKeyGen rcv.suite r).2 X'
          (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2)
      = some (applyRetirement C now rcv (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2)
            (.rotated X'.toByte (nodeId C X' (C.sigKeyGen X' r').2)
              (C.sha256 (honestSuccessor C rcv.suite (C.sigKeyGen rcv.suite r).2 X'
                (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2))),
          .retirement (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2)
            (.rotated X'.toByte (nodeId C X' (C.sigKeyGen X' r').2)
              (C.sha256 (honestSuccessor C rcv.suite (C.sigKeyGen rcv.suite r).2 X'
                (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2)))) :=
  T9_rules_complete (checkRetirement_some.mpr
    ⟨_, parse_buildRotation hC rcv.supports rcv.suite r X' r' (by simp [State.supports]) hne,
      hc, by rw [hst]; rfl⟩)

/-- T9 (completeness, second Rotation). If `N` is rotated, an honestly built
    Rotation of the same key that conflicts with the recorded one is accepted
    and makes `N` revoked, whichever suites the node supports.
    Hypothesis: `Crypto.Correct`. -/
theorem T9_second_rotation_complete (hC : C.Correct) (now : Nat) (rcv : State) (r : Bytes)
    (X' : Suite) (r' : Bytes) (ns : Nat) (nn hh : Bytes)
    (hne : X' ≠ rcv.suite ∨ nodeId C X' (C.sigKeyGen X' r').2
      ≠ nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2)
    (hst : rcv.retired (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2)
      = some (.rotated ns nn hh))
    (hdiff : ¬ (X'.toByte = ns ∧ nodeId C X' (C.sigKeyGen X' r').2 = nn ∧
      C.sha256 (honestSuccessor C rcv.suite (C.sigKeyGen rcv.suite r).2 X'
        (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2) = hh)) :
    receive C rl now rcv
        (buildRotation C rcv.suite (C.sigKeyGen rcv.suite r).1 (C.sigKeyGen rcv.suite r).2 X'
          (C.sigKeyGen X' r').1 (C.sigKeyGen X' r').2)
      = some (applyRetirement C now rcv (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) .revoked,
          .retirement (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) .revoked) :=
  (T9_equivocation_revokes hst
    (parse_buildRotation hC rcv.supports rcv.suite r X' r' (by simp [State.supports]) hne)
    hdiff).1

/-- T9 (rule 2, second case: "`N` is the node's own Node Identifier"). A node
    accepts a Revocation of its own identity key whenever it has not recorded
    its own Node Identifier as revoked: no Fetch is needed. (`keyless = false`:
    the state is that of an identity key, not of a suite without one.)
    Hypothesis: `Crypto.Correct`. -/
theorem T9_own_revocation_complete (hC : C.Correct) (now : Nat) (rcv : State) (r : Bytes)
    (hown : rcv.ikPk = (C.sigKeyGen rcv.suite r).2) (hkl : rcv.keyless = false)
    (hst : rcv.retired (rcv.ownId C) ≠ some .revoked) :
    receive C rl now rcv (buildRevocation C rcv.suite (C.sigKeyGen rcv.suite r).1 rcv.ikPk)
      = some (applyRetirement C now rcv (rcv.ownId C) .revoked,
          .retirement (rcv.ownId C) .revoked) := by
  have hid : rcv.ownId C = nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2 := by
    rw [State.ownId, hown]
  have hc : concernedBy C rcv none (rcv.ownId C) = true := concernedBy_own hkl
  rw [hid] at hc hst ⊢
  rw [hown]
  exact T9_revocation_complete hC now rcv r hc hst

/-- T9 (completeness, Retirement Notice). An honest sender that the receiver
    has not recorded as retired sends a Retirement Notice whose content is a
    Retirement message that passes rules 1–3 at the receiver (for example an
    honest Revocation or Rotation, by `parse_buildRevocation` and
    `parse_buildRotation`). The receiver accepts the Sealed Message, delivers
    it, and records the new status of `N`; if `N` is the sender itself, the
    notice is the last message the receiver accepts from it
    (`T9_retired_never_accepted`). Hypothesis: `Crypto.Correct`. -/
theorem T9_notice_complete (hC : C.Correct) {snd rcv : State} {p : Prekey} {content : Bytes}
    (rand : Bytes) (rl : RateLimit) (now : Nat) {N : Bytes} {st : RetStatus}
    (H : HonestSetup C snd rcv p 4 content)
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now = false)
    (hc : checkRetirement C rcv (some (snd.ownId C)) content = some (N, st)) :
    ∃ rcv', receive C rl now rcv
        (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk 4 content rand).2
      = some (rcv', .delivered ⟨snd.ownId C, 4, content⟩) ∧
      rcv'.retired N = some st ∧ N ∉ rcv'.pendingFetches := by
  obtain ⟨-, -, hsnd, hct, hcont, -⟩ := honest_inner C hC rand H
  have hd := T4_completeness_detailed C hC rand rl now H hrate
  refine ⟨acceptState C now rcv (honestAccepted C snd rcv p 4 content rand).body
      (honestAccepted C snd rcv p 4 content rand).inner
      (honestAccepted C snd rcv p 4 content rand).retirement, ?_, ?_, ?_⟩
  · unfold receive
    rw [receiveDetailed_sealed_iff.mpr hd]
    simp only [Option.map_some, Event.outcome, Accepted.delivery, hsnd, hct, hcont]
  · rw [acceptState_retired]
    simp [honestAccepted, hc]
  · rw [acceptState_pendingFetches]
    simp [honestAccepted, hc]

/-- T9 (rule 2, third case: "the message is the content of a Retirement Notice
    whose `sender` is `N`"). The Revocation of its own key that a node `N`
    sends in a Retirement Notice passes rules 1–3 at every receiver of its
    suite that has not recorded `N` as revoked, also at a receiver that has no
    peer record, no status, no Fetch and no Bundle for `N` (first contact).
    With `T9_notice_complete`, the Sealed Message is accepted: the peer record
    of `N` is created and `N` is revoked in the same step.
    Hypothesis: `Crypto.Correct`. -/
theorem T9_first_contact_notice (hC : C.Correct) (rcv : State) (r : Bytes)
    (hst : rcv.retired (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2) ≠ some .revoked) :
    checkRetirement C rcv (some (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2))
        (buildRevocation C rcv.suite (C.sigKeyGen rcv.suite r).1 (C.sigKeyGen rcv.suite r).2)
      = some (nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2, .revoked) :=
  checkRetirement_some.mpr ⟨_, parse_buildRevocation hC rcv.supports rcv.suite r
    (by simp [State.supports]), concernedBy_iff.mpr (Or.inr (Or.inr rfl)), nextStatus_revoke hst⟩

/-- T9 (the fix of the first-contact notice; rule 2, third case). An honest
    node `snd` sends the Revocation of its own identity key in a Retirement
    Notice to a receiver that has not recorded it as retired: also to a
    receiver that has no peer record, no Fetch and no Bundle for it. The
    receiver accepts the Sealed Message, delivers the notice, and has the
    sender revoked. `H` gives the conditions of `T4_completeness` on the
    Sealed Message itself; its condition on the content of the notice is not
    assumed but proved here. Hypothesis: `Crypto.Correct`. -/
theorem T9_first_contact_notice_accepted (hC : C.Correct) {snd rcv : State} {p : Prekey}
    (rand : Bytes) (rl : RateLimit) (now : Nat) (r : Bytes) (hsu : snd.suite = rcv.suite)
    (hsk : snd.ikSk = (C.sigKeyGen rcv.suite r).1) (hpk : snd.ikPk = (C.sigKeyGen rcv.suite r).2)
    (hst : rcv.retired (snd.ownId C) = none)
    (H : (checkRetirement C rcv (some (snd.ownId C))
            (buildRevocation C rcv.suite snd.ikSk snd.ikPk)).isSome = true →
          HonestSetup C snd rcv p 4 (buildRevocation C rcv.suite snd.ikSk snd.ikPk))
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now = false) :
    ∃ rcv', receive C rl now rcv
        (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk 4
          (buildRevocation C rcv.suite snd.ikSk snd.ikPk) rand).2
      = some (rcv', .delivered ⟨snd.ownId C, 4, buildRevocation C rcv.suite snd.ikSk snd.ikPk⟩) ∧
      rcv'.retired (snd.ownId C) = some .revoked := by
  have hid : snd.ownId C = nodeId C rcv.suite (C.sigKeyGen rcv.suite r).2 := by
    simp only [State.ownId, hsu, hpk]
  have hc : checkRetirement C rcv (some (snd.ownId C))
      (buildRevocation C rcv.suite snd.ikSk snd.ikPk) = some (snd.ownId C, .revoked) := by
    rw [hid, hsk, hpk]
    exact T9_first_contact_notice hC rcv r (by rw [← hid, hst]; simp)
  obtain ⟨rcv', h1, h2, -⟩ := T9_notice_complete hC rand rl now (H (by rw [hc]; rfl)) hrate hc
  exact ⟨rcv', h1, h2⟩

/-! ## Comparing the statuses of two parties -/

/-- `StatusLe a b`: the status `b` is the status `a` or a later one in the
    order active, rotated (by one Rotation), revoked. Two statuses "rotated"
    by Rotations that conflict are not comparable. -/
def StatusLe (a b : Option RetStatus) : Prop := a = none ∨ b = some .revoked ∨ a = b

theorem StatusLe.refl (a : Option RetStatus) : StatusLe a a := Or.inr (Or.inr rfl)

theorem StatusLe.trans {a b c : Option RetStatus} (h1 : StatusLe a b) (h2 : StatusLe b c) :
    StatusLe a c := by
  rcases h1 with rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases h2 with h | h | h
    · cases h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h.symm)
  · exact h2

/-- A change of status by the table leads to a later status. -/
theorem statusLe_next {c : RetClaim} {old : Option RetStatus} {st : RetStatus}
    (h : nextStatus c old = some st) : StatusLe old (some st) := by
  obtain ⟨-, h2, -⟩ := nextStatus_mono h
  cases old with
  | none => exact Or.inl rfl
  | some o => exact Or.inr (Or.inl (by rw [h2 (by simp)]))

/-- A Retirement message has one Node Identifier and one claim, whoever
    validates it. -/
theorem parseRetirement_unique {sup sup' : Suite → Bool} {X : Suite} {M : Bytes}
    {r r' : Bytes × RetClaim} (h : parseRetirement C sup X M = some r)
    (h' : parseRetirement C sup' X M = some r') : r = r' := by
  obtain ⟨N, c⟩ := r
  obtain ⟨N', c'⟩ := r'
  obtain ⟨msg, hd, -, hc⟩ := parseRetirement_some.mp h
  obtain ⟨msg', hd', -, hc'⟩ := parseRetirement_some.mp h'
  have e : msg = msg' := by
    have h1 := ((decodeMessage_iff sup M msg).mp hd).1
    have h2 := ((decodeMessage_iff sup' M msg').mp hd').1
    rw [h1] at h2; exact Option.some.inj h2
  subst e
  rcases retClaim_some hc with ⟨b, hb, -, rfl, rfl⟩ | ⟨b, hb, -, rfl, rfl⟩ <;>
    rcases retClaim_some hc' with ⟨b', hb', -, rfl, rfl⟩ | ⟨b', hb', -, rfl, rfl⟩ <;>
    rw [hb] at hb' <;> cases hb' <;> rfl

/-- What a node does with a byte string that some receiver accepts as a
    Retirement message of the node's suite: it applies it if it passes rules
    1–3 at the node, and changes nothing otherwise. -/
theorem stepState_retirement_msg {now : Nat} {s : State} {sup : Suite → Bool} {M N : Bytes}
    {c : RetClaim} (hM : parseRetirement C sup s.suite M = some (N, c)) :
    stepState C rl now s M =
      match checkRetirement C s none M with
      | some r => applyRetirement C now s r.1 r.2
      | none => s := by
  unfold stepState
  rw [receiveDetailed_of_retirement hM]
  unfold processRetirement
  cases checkRetirement C s none M <;> rfl

theorem applyRetirement_concerned {now : Nat} {s : State} {N N' : Bytes} {st : RetStatus}
    (h : concernedBy C s none N = true) :
    concernedBy C (applyRetirement C now s N' st) none N = true := by
  by_cases e : N = N'
  · exact concernedBy_of_status none (by simp [applyRetirement, e])
  · rcases concernedBy_iff.mp h with h1 | h1 | h1
    · refine concernedBy_iff.mpr (Or.inl ?_)
      simp only [State.concerned, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
        beq_iff_eq] at h1 ⊢
      simp only [applyRetirement, e, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq,
        not_false_eq_true, and_true]
      rcases h1 with ((h1 | h1) | h1) | ⟨x, hx, hxN⟩
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨x, ⟨hx, by rw [hxN]; exact e⟩, hxN⟩
    · exact concernedBy_iff.mpr (Or.inr (Or.inl h1))
    · cases h1

/-! ## The status depends only on the set of valid Retirement messages
    (spec "Retirement Status": "The status that results from a set of valid
    Retirement messages for `N` does not depend on the order in which they are
    processed, nor on the suites that the party supports other than that of
    `N`") -/

/-- The status of `N` after a valid Retirement message for `N` with claim `c`
    is processed by a party that recorded `st`: the table "Changes of
    Retirement Status", with "In every other case it does not change the
    status" written out. -/
def joinStatus (st : Option RetStatus) (c : RetClaim) : Option RetStatus :=
  match nextStatus c st with
  | some st' => some st'
  | none => st

/-- The status after the valid Retirement messages with the claims `cs` are
    processed in this order, starting from `st`. -/
def foldStatus (st : Option RetStatus) (cs : List RetClaim) : Option RetStatus :=
  cs.foldl joinStatus st

theorem joinStatus_revoked (c : RetClaim) : joinStatus (some .revoked) c = some .revoked := by
  simp [joinStatus, nextStatus_revoked]

theorem joinStatus_revoke (st : Option RetStatus) : joinStatus st .revoke = some .revoked := by
  rcases st with _ | ⟨ns, nn, h⟩ | _ <;> rfl

theorem joinStatus_rotate_none (ns : Nat) (nn h : Bytes) :
    joinStatus none (.rotate ns nn h) = some (.rotated ns nn h) := rfl

theorem joinStatus_rotate_agree (ns : Nat) (nn h : Bytes) :
    joinStatus (some (.rotated ns nn h)) (.rotate ns nn h) = some (.rotated ns nn h) := by
  simp [joinStatus, nextStatus]

theorem joinStatus_rotate_conflict {ns ns' : Nat} {nn nn' h h' : Bytes}
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    joinStatus (some (.rotated ns nn h)) (.rotate ns' nn' h') = some .revoked := by
  simp only [joinStatus, nextStatus_rotate_other hne]

/-- Two valid Retirement messages for `N` have the same effect in either order. -/
theorem joinStatus_comm (st : Option RetStatus) (a b : RetClaim) :
    joinStatus (joinStatus st a) b = joinStatus (joinStatus st b) a := by
  rcases a with _ | ⟨a1, a2, a3⟩ <;> rcases b with _ | ⟨b1, b2, b3⟩
  · rfl
  · simp only [joinStatus_revoke, joinStatus_revoked]
  · simp only [joinStatus_revoke, joinStatus_revoked]
  · rcases st with _ | ⟨ns, nn, h⟩ | _
    · rw [joinStatus_rotate_none, joinStatus_rotate_none]
      by_cases e : b1 = a1 ∧ b2 = a2 ∧ b3 = a3
      · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
      · rw [joinStatus_rotate_conflict e,
          joinStatus_rotate_conflict (fun e' => e ⟨e'.1.symm, e'.2.1.symm, e'.2.2.symm⟩)]
    · by_cases ea : a1 = ns ∧ a2 = nn ∧ a3 = h <;> by_cases eb : b1 = ns ∧ b2 = nn ∧ b3 = h
      · obtain ⟨rfl, rfl, rfl⟩ := ea
        obtain ⟨rfl, rfl, rfl⟩ := eb
        rfl
      · obtain ⟨rfl, rfl, rfl⟩ := ea
        rw [joinStatus_rotate_agree, joinStatus_rotate_conflict eb, joinStatus_revoked]
      · obtain ⟨rfl, rfl, rfl⟩ := eb
        rw [joinStatus_rotate_agree, joinStatus_rotate_conflict ea, joinStatus_revoked]
      · rw [joinStatus_rotate_conflict ea, joinStatus_rotate_conflict eb, joinStatus_revoked,
          joinStatus_revoked]
    · simp only [joinStatus_revoked]

/-- Processing a valid Retirement message a second time changes nothing. -/
theorem joinStatus_idem (st : Option RetStatus) (a : RetClaim) :
    joinStatus (joinStatus st a) a = joinStatus st a := by
  rcases a with _ | ⟨a1, a2, a3⟩
  · simp only [joinStatus_revoke]
  · rcases st with _ | ⟨ns, nn, h⟩ | _
    · rw [joinStatus_rotate_none, joinStatus_rotate_agree]
    · by_cases ea : a1 = ns ∧ a2 = nn ∧ a3 = h
      · obtain ⟨rfl, rfl, rfl⟩ := ea
        rw [joinStatus_rotate_agree, joinStatus_rotate_agree]
      · rw [joinStatus_rotate_conflict ea, joinStatus_revoked]
    · simp only [joinStatus_revoked]

theorem foldStatus_cons (st : Option RetStatus) (a : RetClaim) (cs : List RetClaim) :
    foldStatus st (a :: cs) = foldStatus (joinStatus st a) cs := rfl

theorem foldStatus_join (a : RetClaim) : ∀ (cs : List RetClaim) (st : Option RetStatus),
    foldStatus (joinStatus st a) cs = joinStatus (foldStatus st cs) a
  | [], _ => rfl
  | b :: cs, st => by
    rw [foldStatus_cons, foldStatus_cons, joinStatus_comm]
    exact foldStatus_join a cs _

theorem foldStatus_append (st : Option RetStatus) (cs cs' : List RetClaim) :
    foldStatus st (cs ++ cs') = foldStatus (foldStatus st cs) cs' := by
  simp [foldStatus, List.foldl_append]

theorem foldStatus_absorb {a : RetClaim} : ∀ (cs : List RetClaim) (st : Option RetStatus),
    a ∈ cs → joinStatus (foldStatus st cs) a = foldStatus st cs
  | [], _, h => by cases h
  | b :: cs, st, h => by
    rw [foldStatus_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [foldStatus_join, joinStatus_idem]
    · exact foldStatus_absorb cs _ h

theorem foldStatus_subset (st : Option RetStatus) (cs : List RetClaim) :
    ∀ cs' : List RetClaim, (∀ c ∈ cs', c ∈ cs) →
      foldStatus (foldStatus st cs) cs' = foldStatus st cs
  | [], _ => rfl
  | a :: cs', h => by
    rw [foldStatus_cons, foldStatus_absorb cs st (h a (List.mem_cons_self ..))]
    exact foldStatus_subset st cs cs' fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem foldStatus_comm (st : Option RetStatus) : ∀ cs cs' : List RetClaim,
    foldStatus (foldStatus st cs) cs' = foldStatus (foldStatus st cs') cs
  | [], _ => rfl
  | a :: cs, cs' => by
    rw [foldStatus_cons, foldStatus_cons, foldStatus_comm (joinStatus st a) cs cs',
      foldStatus_join]

/-- T9 (the status depends only on the set of messages). Starting from the
    same status, two lists of valid Retirement messages for `N` that contain
    the same claims, in any order and with any repetitions, lead to the same
    status. -/
theorem T9_status_depends_on_set (st : Option RetStatus) {cs cs' : List RetClaim}
    (h : ∀ c, c ∈ cs ↔ c ∈ cs') : foldStatus st cs = foldStatus st cs' := by
  rw [← foldStatus_subset st cs cs' (fun c hc => (h c).mpr hc), foldStatus_comm,
    foldStatus_subset st cs' cs (fun c hc => (h c).mp hc)]

theorem foldStatus_revoked : ∀ cs : List RetClaim, foldStatus (some .revoked) cs = some .revoked
  | [] => rfl
  | a :: cs => by rw [foldStatus_cons, joinStatus_revoked]; exact foldStatus_revoked cs

/-- The status reached from active, read from the set of claims: active if
    there is none; rotated, by a Rotation, if every message is a Rotation that
    agrees with it; revoked if there is a Revocation or there are two messages
    with different claims (two Rotations that conflict). -/
theorem T9_status_of_set : ∀ cs : List RetClaim,
    (foldStatus none cs = none ↔ cs = []) ∧
    (∀ ns nn h, foldStatus none cs = some (.rotated ns nn h) ↔
      cs ≠ [] ∧ ∀ c ∈ cs, c = .rotate ns nn h) ∧
    (foldStatus none cs = some .revoked ↔
      .revoke ∈ cs ∨ ∃ a ∈ cs, ∃ b ∈ cs, a ≠ b)
  | [] => by
    refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun ns nn h => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro e; cases e
    · intro e; exact (e.1 rfl).elim
    · intro e; cases e
    · intro e
      rcases e with e | ⟨a, ha, -⟩
      · cases e
      · cases ha
  | a :: cs => by
    obtain ⟨ih1, ih2, ih3⟩ := T9_status_of_set cs
    have hfold : foldStatus none (a :: cs) = joinStatus (foldStatus none cs) a := by
      rw [foldStatus_cons, foldStatus_join]
    have hcons : a :: cs ≠ [] := by simp
    rw [hfold]
    cases hf : foldStatus none cs with
    | none =>
      have hnil := ih1.mp hf
      subst hnil
      rcases a with _ | ⟨a1, a2, a3⟩
      · rw [joinStatus_revoke]
        refine ⟨⟨?_, ?_⟩, fun ns nn h => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro e; cases e
        · intro e; cases e
        · intro e; cases e
        · intro e; cases e.2 _ (List.mem_cons_self ..)
        · intro _; exact Or.inl (List.mem_cons_self ..)
        · intro _; rfl
      · rw [joinStatus_rotate_none]
        refine ⟨⟨?_, ?_⟩, fun ns nn h => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro e; cases e
        · intro e; cases e
        · intro e
          cases e
          exact ⟨hcons, fun c hc => by simpa using hc⟩
        · intro e
          have := e.2 _ (List.mem_cons_self ..)
          cases this; rfl
        · intro e; cases e
        · intro e
          rcases e with e | ⟨x, hx, y, hy, hxy⟩
          · simp at e
          · simp only [List.mem_singleton] at hx hy
            exact absurd (hx.trans hy.symm) hxy
    | some o =>
      have hne : cs ≠ [] := fun e => by rw [ih1.mpr e] at hf; cases hf
      cases o with
      | revoked =>
        rw [joinStatus_revoked]
        have hr := ih3.mp hf
        refine ⟨⟨?_, ?_⟩, fun ns nn h => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro e; cases e
        · intro e; cases e
        · intro e; cases e
        · intro e
          have hall : ∀ c ∈ cs, c = .rotate ns nn h :=
            fun c hc => e.2 c (List.mem_cons_of_mem _ hc)
          rw [(ih2 ns nn h).mpr ⟨hne, hall⟩] at hf
          cases hf
        · intro _
          rcases hr with hr | ⟨x, hx, y, hy, hxy⟩
          · exact Or.inl (List.mem_cons_of_mem _ hr)
          · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩
        · intro _; rfl
      | rotated ns nn h =>
        obtain ⟨-, hall⟩ := (ih2 ns nn h).mp hf
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs hne
        have hxe := hall x hx
        subst hxe
        rcases a with _ | ⟨a1, a2, a3⟩
        · rw [joinStatus_revoke]
          refine ⟨⟨?_, ?_⟩, fun ns' nn' h' => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · intro e; cases e
          · intro e; cases e
          · intro e; cases e
          · intro e; cases e.2 _ (List.mem_cons_self ..)
          · intro _; exact Or.inl (List.mem_cons_self ..)
          · intro _; rfl
        · by_cases ea : a1 = ns ∧ a2 = nn ∧ a3 = h
          · obtain ⟨rfl, rfl, rfl⟩ := ea
            rw [joinStatus_rotate_agree]
            have hall' : ∀ c ∈ RetClaim.rotate a1 a2 a3 :: cs, c = .rotate a1 a2 a3 := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · rfl
              · exact hall c hc
            refine ⟨⟨?_, ?_⟩, fun ns' nn' h' => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · intro e; cases e
            · intro e; cases e
            · intro e
              cases e
              exact ⟨hcons, hall'⟩
            · intro e
              have := e.2 _ (List.mem_cons_self ..)
              cases this; rfl
            · intro e; cases e
            · intro e
              rcases e with e | ⟨y, hy, z, hz, hyz⟩
              · cases hall' _ e
              · exact absurd ((hall' y hy).trans (hall' z hz).symm) hyz
          · rw [joinStatus_rotate_conflict ea]
            refine ⟨⟨?_, ?_⟩, fun ns' nn' h' => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · intro e; cases e
            · intro e; cases e
            · intro e; cases e
            · intro e
              have h1 := e.2 _ (List.mem_cons_self ..)
              have h2 := e.2 _ (List.mem_cons_of_mem _ hx)
              cases h1
              cases h2
              exact (ea ⟨rfl, rfl, rfl⟩).elim
            · intro _
              refine Or.inr ⟨_, List.mem_cons_self .., _, List.mem_cons_of_mem _ hx, ?_⟩
              intro e
              cases e
              exact ea ⟨rfl, rfl, rfl⟩
            · intro _; rfl

/-- Starting from a status that the claims `cs` lead to or pass, the result is
    what `cs` leads to from active. -/
theorem foldStatus_of_le {a : Option RetStatus} {cs : List RetClaim}
    (h : StatusLe a (foldStatus none cs)) : foldStatus a cs = foldStatus none cs := by
  rcases h with rfl | h | rfl
  · rfl
  · rcases a with _ | ⟨ns, nn, hh⟩ | _
    · rfl
    · rw [show (some (RetStatus.rotated ns nn hh)) = joinStatus none (.rotate ns nn hh) from rfl,
        foldStatus_join, h, joinStatus_revoked]
    · rw [foldStatus_revoked, h]
  · exact foldStatus_subset none cs cs (fun _ hc => hc)

/-- The claims of the valid Retirement messages for `N`, of suite `X`, among
    the byte strings `Ms`, in order. Validity does not depend on the receiver
    (`T9_validity_same_for_all`), so neither does this list. -/
def claimsFor (C : Crypto) (X : Suite) (N : Bytes) (Ms : List Bytes) : List RetClaim :=
  Ms.filterMap fun M =>
    match parseRetirement C (fun _ => true) X M with
    | some (N', c) => if N' = N then some c else none
    | none => none

theorem claimsFor_cons_valid {X : Suite} {N M : Bytes} {c : RetClaim} (Ms : List Bytes)
    (h : parseRetirement C (fun _ => true) X M = some (N, c)) :
    claimsFor C X N (M :: Ms) = c :: claimsFor C X N Ms := by
  simp [claimsFor, h]

theorem claimsFor_cons_other {X : Suite} {N N' M : Bytes} {c : RetClaim} (Ms : List Bytes)
    (h : parseRetirement C (fun _ => true) X M = some (N', c)) (hne : N' ≠ N) :
    claimsFor C X N (M :: Ms) = claimsFor C X N Ms := by
  simp [claimsFor, h, hne]

theorem claimsFor_cons_invalid {X : Suite} {N M : Bytes} (Ms : List Bytes)
    (h : parseRetirement C (fun _ => true) X M = none) :
    claimsFor C X N (M :: Ms) = claimsFor C X N Ms := by
  simp [claimsFor, h]

/-- One valid Retirement message at a node. If it is for an `N` that concerns
    the node, the status of `N` becomes the join of the recorded status and
    the claim; the node stays concerned by `N`. The status of every other
    Node Identifier is unchanged. -/
theorem stepState_join {now : Nat} {s : State} {M N : Bytes} {c : RetClaim}
    (hM : parseRetirement C (fun _ => true) s.suite M = some (N, c)) :
    (concernedBy C s none N = true →
      (stepState C rl now s M).retired N = joinStatus (s.retired N) c) ∧
    (∀ N', N' ≠ N → (stepState C rl now s M).retired N' = s.retired N') ∧
    (∀ N', concernedBy C s none N' = true →
      concernedBy C (stepState C rl now s M) none N' = true) ∧
    (stepState C rl now s M).suite = s.suite := by
  have hp := parseRetirement_of_sup (sup' := s.supports) s.supports_suite hM
  rw [stepState_retirement_msg hM]
  cases hA : checkRetirement C s none M with
  | none =>
    refine ⟨fun hc => ?_, fun _ _ => rfl, fun _ h => h, rfl⟩
    simp only [joinStatus]
    cases hn : nextStatus c (s.retired N) with
    | none => rfl
    | some st => rw [checkRetirement_some.mpr ⟨c, hp, hc, hn⟩] at hA; cases hA
  | some r =>
    obtain ⟨N0, st⟩ := r
    obtain ⟨c0, hp0, -, hn⟩ := checkRetirement_some.mp hA
    rw [hp] at hp0
    simp only [Option.some.injEq, Prod.mk.injEq] at hp0
    obtain ⟨rfl, rfl⟩ := hp0
    refine ⟨fun _ => ?_, fun N' hne => ?_, fun N' h => applyRetirement_concerned h, rfl⟩
    · simp [applyRetirement, joinStatus, hn]
    · simp [applyRetirement, hne]

/-- T9 (the status at a node is the join of the messages it processed). A node
    that is concerned by `N` and processes the valid Retirement messages `Ms`
    of its suite, received as messages of type 0x05 or 0x06 in this order and
    at any times, records for `N` the status `foldStatus` of the claims for
    `N` among them, starting from the status it had. No hypothesis on the
    suites that the node supports. -/
theorem T9_node_status_is_join (N : Bytes) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    (∀ x ∈ Ms, ∃ r, parseRetirement C (fun _ => true) s.suite x.2 = some r) →
    concernedBy C s none N = true →
    (runTrace C rl s Ms).1.retired N =
      foldStatus (s.retired N) (claimsFor C s.suite N (Ms.map (·.2)))
  | [], _, _, _ => rfl
  | (now, M) :: Ms, s, hMs, hc => by
    rw [runTrace_cons_fst]
    obtain ⟨⟨N0, c⟩, hM⟩ := hMs (now, M) (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3, h4⟩ := stepState_join (rl := rl) (now := now) hM
    have ih := T9_node_status_is_join N Ms (stepState C rl now s M)
      (fun x hx => by rw [h4]; exact hMs x (List.mem_cons_of_mem _ hx)) (h3 N hc)
    rw [ih, h4, List.map_cons]
    by_cases e : N0 = N
    · subst e
      rw [claimsFor_cons_valid _ hM, foldStatus_cons, h1 hc]
    · rw [claimsFor_cons_other _ hM e, h2 N (fun e' => e e'.symm)]

/-- T9 (same messages, same status: nodes). Two nodes of the same suite that
    are concerned by `N`, start from the same status of `N` (for example
    active) and process valid Retirement messages whose claims for `N` are
    the same as sets — in any order, any number of times, and whichever other
    suites each node supports — end with the same status of `N`. -/
theorem T9_nodes_same_status (N : Bytes) (A B : State) (Ms Ms' : List (Nat × Bytes))
    (hX : A.suite = B.suite)
    (hA : ∀ x ∈ Ms, ∃ r, parseRetirement C (fun _ => true) A.suite x.2 = some r)
    (hB : ∀ x ∈ Ms', ∃ r, parseRetirement C (fun _ => true) B.suite x.2 = some r)
    (cA : concernedBy C A none N = true) (cB : concernedBy C B none N = true)
    (h0 : A.retired N = B.retired N)
    (hset : ∀ c, c ∈ claimsFor C A.suite N (Ms.map (·.2)) ↔
      c ∈ claimsFor C A.suite N (Ms'.map (·.2))) :
    (runTrace C rl A Ms).1.retired N = (runTrace C rl B Ms').1.retired N := by
  rw [T9_node_status_is_join N Ms A hA cA, T9_node_status_is_join N Ms' B hB cB, h0, ← hX]
  exact T9_status_depends_on_set _ hset

/-- Every change that an accepted message of any kind makes to the retirement
    table is the join with the claim of a valid Retirement message for that
    Node Identifier, received directly or carried in a Retirement Notice. -/
theorem T9_every_change_is_a_join {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) (N : Bytes) :
    s'.retired N = s.retired N ∨
    ∃ M' c, parseRetirement C s.supports s.suite M' = some (N, c) ∧
      s'.retired N = joinStatus (s.retired N) c := by
  rcases step_retired h N with heq | ⟨via, M', st, hc, hst, -⟩
  · exact Or.inl heq
  · obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp hc
    exact Or.inr ⟨M', c, hp, by rw [hst]; simp [joinStatus, hn]⟩

/-! ## Two Rotations that conflict, or a Revocation, among the messages
    processed: revoked, from any status and in any order -/

theorem joinStatus_rotated_fixed {ns : Nat} {nn h : Bytes} {a : RetClaim}
    (h1 : joinStatus (some (.rotated ns nn h)) a = some (.rotated ns nn h)) :
    a = .rotate ns nn h := by
  rcases a with _ | ⟨a1, a2, a3⟩
  · rw [joinStatus_revoke] at h1; cases h1
  · by_cases e : a1 = ns ∧ a2 = nn ∧ a3 = h
    · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
    · rw [joinStatus_rotate_conflict e] at h1; cases h1

theorem foldStatus_two_claims {st : Option RetStatus} {cs : List RetClaim} {a b : RetClaim}
    (ha : a ∈ cs) (hb : b ∈ cs) (hne : a ≠ b) : foldStatus st cs = some .revoked := by
  have h1 := foldStatus_absorb (a := a) cs st ha
  have h2 := foldStatus_absorb (a := b) cs st hb
  generalize foldStatus st cs = x at h1 h2
  rcases x with _ | ⟨ns, nn, h⟩ | _
  · rcases a with _ | ⟨a1, a2, a3⟩ <;> cases h1
  · exact absurd ((joinStatus_rotated_fixed h1).trans (joinStatus_rotated_fixed h2).symm) hne
  · rfl

theorem foldStatus_revoke_mem {st : Option RetStatus} {cs : List RetClaim}
    (h : RetClaim.revoke ∈ cs) : foldStatus st cs = some .revoked := by
  have h1 := foldStatus_absorb (a := .revoke) cs st h
  rw [joinStatus_revoke] at h1
  exact h1.symm

theorem mem_claimsFor {X : Suite} {N M : Bytes} {c : RetClaim} {Ms : List Bytes} (hM : M ∈ Ms)
    (h : parseRetirement C (fun _ => true) X M = some (N, c)) : c ∈ claimsFor C X N Ms := by
  simp only [claimsFor, List.mem_filterMap]
  exact ⟨M, hM, by simp [h]⟩

/-- T9 (spec "Security Considerations": "every node that receives both and
    that the identity concerns, records the identity as revoked"). A node that
    is concerned by `N` and processes valid Retirement messages of its suite
    among which are two Rotations of `N` that conflict ends with `N` revoked:
    whatever status it had for `N`, in whatever order the messages arrive,
    whatever the other messages are, and whichever suites it supports. -/
theorem T9_node_conflict_always_revokes (N : Bytes) (Ms : List (Nat × Bytes)) (s : State)
    (hMs : ∀ x ∈ Ms, ∃ r, parseRetirement C (fun _ => true) s.suite x.2 = some r)
    (hc : concernedBy C s none N = true) {R1 R2 : Bytes} {ns1 ns2 : Nat} {nn1 nn2 h1 h2 : Bytes}
    (m1 : R1 ∈ Ms.map (·.2)) (m2 : R2 ∈ Ms.map (·.2))
    (p1 : parseRetirement C (fun _ => true) s.suite R1 = some (N, .rotate ns1 nn1 h1))
    (p2 : parseRetirement C (fun _ => true) s.suite R2 = some (N, .rotate ns2 nn2 h2))
    (hne : ¬ (ns2 = ns1 ∧ nn2 = nn1 ∧ h2 = h1)) :
    (runTrace C rl s Ms).1.retired N = some .revoked := by
  rw [T9_node_status_is_join N Ms s hMs hc]
  refine foldStatus_two_claims (mem_claimsFor m1 p1) (mem_claimsFor m2 p2) ?_
  intro e
  cases e
  exact hne ⟨rfl, rfl, rfl⟩

/-- T9 (a Revocation among the messages processed). A node that is concerned
    by `N` and processes valid Retirement messages of its suite among which is
    a Revocation of `N` ends with `N` revoked, whatever came before or after. -/
theorem T9_node_revocation_always_revokes (N : Bytes) (Ms : List (Nat × Bytes)) (s : State)
    (hMs : ∀ x ∈ Ms, ∃ r, parseRetirement C (fun _ => true) s.suite x.2 = some r)
    (hc : concernedBy C s none N = true) {V : Bytes} (m : V ∈ Ms.map (·.2))
    (p : parseRetirement C (fun _ => true) s.suite V = some (N, .revoke)) :
    (runTrace C rl s Ms).1.retired N = some .revoked := by
  rw [T9_node_status_is_join N Ms s hMs hc]
  exact foldStatus_revoke_mem (mem_claimsFor m p)

/-! ## What the hash in `rotation_signed_data` gives (spec "Rotation": "the
    retired key then signs data that includes the hash of the complete
    `successor` field") -/

/-- The parts of a valid Rotation message. -/
theorem rotation_parts {sup : Suite → Bool} {X : Suite} {M N : Bytes} {ns : Nat} {nn hh : Bytes}
    (hM : parseRetirement C sup X M = some (N, .rotate ns nn hh)) :
    ∃ h b, decodeMessage sup M = some ⟨h, .rotation b⟩ ∧ h.suite = X ∧
      validRotation C X b = true ∧ N = nodeId C X b.ik ∧ b.newSuite = ns ∧
      b.newNodeId = nn ∧ C.sha256 b.successor = hh ∧ b.ik.length = Nik X ∧ b.newSuite < 256 ∧
      b.newNodeId.length = 32 ∧ b.signature.length = Nsig X := by
  obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp hM
  obtain ⟨hdr, body⟩ := msg
  rcases retClaim_some hc with ⟨b, -, -, -, hcl⟩ | ⟨b, hb, hv, hN, hcl⟩
  · cases hcl
  · simp only at hb hs
    subst hb
    simp only [RetClaim.rotate.injEq] at hcl
    have hd' := ((decodeMessage_iff sup M _).mp hd).1
    obtain ⟨-, l1, l2, l3, l4, -⟩ := T1_rotation_body_length _ M hdr b hd'
    rw [hs] at l1 l4
    exact ⟨hdr, b, hd, hs, hv, hN, hcl.1.symm, hcl.2.1.symm, hcl.2.2.symm, l1, l2, l3, l4⟩

theorem u8_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : u8 a = u8 b) : a = b := by
  have e := congrArg decodeBE h
  simp only [u8, decodeBE_encodeBE] at e
  omega

/-- `rotation_signed_data` determines `new_suite`, `new_node_id` and the hash
    of `successor`. -/
theorem rotationSignedData_inj {X : Suite} {N : Bytes} {ns ns' : Nat} {nn nn' h h' : Bytes}
    (hns : ns < 256) (hns' : ns' < 256) (hnn : nn.length = 32) (hnn' : nn'.length = 32)
    (e : rotationSignedData X N ns nn h = rotationSignedData X N ns' nn' h') :
    ns = ns' ∧ nn = nn' ∧ h = h' := by
  unfold rotationSignedData at e
  simp only [List.append_assoc] at e
  have e1 := List.append_cancel_left (List.append_cancel_left
    (List.append_cancel_left (List.append_cancel_left e)))
  obtain ⟨e2, e3⟩ := List.append_inj e1 (by simp [u8])
  obtain ⟨e4, e5⟩ := List.append_inj e3 (hnn.trans hnn'.symm)
  exact ⟨u8_inj hns hns' e2, e4, e5⟩

/-- T9 (what the hash gives). Let `Signed` be the set of the Rotations
    (`new_suite`, `new_node_id`, `successor`) for which the holders of the
    identity keys of `N` signed `rotation_signed_data`, and suppose that they
    signed no other `rotation_signed_data` for `N` (`hOnly`). Then every
    Rotation for `N` that any receiver finds valid has the `new_suite` and the
    `new_node_id` of a Rotation in `Signed` and a `successor` with the same
    SHA-256 hash; if SHA-256 has no collision on `successor` fields
    (`SuccessorHashInjective`), it has the same `successor`, byte for byte.
    So no party can make a receiver accept a Rotation that differs in
    `new_suite`, `new_node_id` or `successor` from one that the retired key
    signed. Hypothesis: `Unforgeable`; `SuccessorHashInjective` for the last
    part only. -/
theorem T9_rotation_only_as_signed {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) {sup : Suite → Bool} {X : Suite} {M N : Bytes} {ns : Nat}
    {nn hh : Bytes} (hM : parseRetirement C sup X M = some (N, .rotate ns nn hh))
    (Signed : Nat → Bytes → Bytes → Prop)
    (hwf : ∀ ns0 nn0 s0, Signed ns0 nn0 s0 → ns0 < 256 ∧ nn0.length = 32)
    (hOnly : ∀ ik ns' nn' h', nodeId C X ik = N →
      signedBy X ik (rotationSignedData X N ns' nn' h') →
      ∃ ns0 nn0 s0, Signed ns0 nn0 s0 ∧
        rotationSignedData X N ns' nn' h' = rotationSignedData X N ns0 nn0 (C.sha256 s0)) :
    ∃ h b s0, decodeMessage sup M = some ⟨h, .rotation b⟩ ∧ b.newSuite = ns ∧ b.newNodeId = nn ∧
      Signed ns nn s0 ∧ C.sha256 b.successor = C.sha256 s0 ∧
      (SuccessorHashInjective C → b.successor = s0) := by
  obtain ⟨h, b, hd, -, hv, hN, e1, e2, e3, -, l2, l3, -⟩ := rotation_parts hM
  simp only [validRotation, Bool.and_eq_true] at hv
  have hs := hUF _ _ _ _ hv.2
  rw [← hN] at hs
  obtain ⟨ns0, nn0, s0, hS, he⟩ := hOnly b.ik _ _ _ hN.symm hs
  obtain ⟨w1, w2⟩ := hwf _ _ _ hS
  obtain ⟨i1, i2, i3⟩ := rotationSignedData_inj l2 w1 l3 w2 he
  refine ⟨h, b, s0, hd, e1, e2, ?_, i3, fun hH => hH _ _ i3⟩
  rw [← e1, ← e2, i1, i2]
  exact hS

/-- The converse: collision resistance is needed for the `successor`. If two
    `successor` fields of at most 16384 bytes have the same SHA-256 hash, then
    replacing one by the other in a valid Rotation gives a valid Rotation with
    the same signature, which agrees with the first. -/
theorem T9_successor_collision_accepted {X : Suite} {b : RotationBody} {s' : Bytes}
    (hv : validRotation C X b = true) (hcol : C.sha256 s' = C.sha256 b.successor)
    (hlen : s'.length ≤ maxSuccessor) :
    validRotation C X { b with successor := s' } = true ∧
    retClaim C X (.rotation { b with successor := s' }) = retClaim C X (.rotation b) := by
  simp only [validRotation, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hv' : validRotation C X { b with successor := s' } = true := by
    simp only [validRotation, Bool.and_eq_true, decide_eq_true_eq, hcol]
    exact ⟨⟨hv.1.1, hlen⟩, hv.2⟩
  refine ⟨hv', ?_⟩
  have hvb : validRotation C X b = true := by
    simp only [validRotation, Bool.and_eq_true, decide_eq_true_eq]
    exact hv
  simp only [retClaim, hv', hvb, ↓reduceIte, hcol]

/-- T9 (every copy gives the same verification). Without collisions on
    `successor` fields, two Rotations that agree have the same `successor`,
    so a node reaches the same result on "the successor is verified" from any
    copy of a Rotation that agrees with the one it accepted — which is what
    the rule "MAY verify the successor later, from any copy of a Rotation that
    agrees with the recorded status" relies on.
    Hypothesis: `SuccessorHashInjective`. -/
theorem T9_agreeing_rotations_same_verification (hH : SuccessorHashInjective C) {s : State}
    {M M' N : Bytes} {ns : Nat} {nn hh : Bytes}
    (h : parseRetirement C s.supports s.suite M = some (N, .rotate ns nn hh))
    (h' : parseRetirement C s.supports s.suite M' = some (N, .rotate ns nn hh)) :
    successorVerifiedIn C s M = successorVerifiedIn C s M' := by
  obtain ⟨hd, b, d, sX, -, hN, e1, e2, e3, -⟩ := rotation_parts h
  obtain ⟨hd', b', d', sX', -, hN', e1', e2', e3', -⟩ := rotation_parts h'
  have es : b.successor = b'.successor := hH _ _ (e3.trans e3'.symm)
  have ek : nodeId C s.suite b.ik = nodeId C s.suite b'.ik := hN.symm.trans hN'
  simp only [successorVerifiedIn, d, d', sX, sX', successorVerified, e1, e1', e2, e2', es, ek]

end Pqsm
