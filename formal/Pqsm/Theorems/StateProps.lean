/-
  T2 (state changes), T3 (replay), T7 (forward-secrecy state property).
  No cryptographic hypothesis is used. Steps are `receiveDetailed` (the full
  node receive, with the step-2 dispatch to Sealed / Bundle / Retirement
  processing).
-/
import Pqsm.Trace

namespace Pqsm

variable {C : Crypto} {rl : RateLimit}

/-! ## T2 -/

/-- T2(a): a rejected message never changes the state. -/
theorem T2_reject_unchanged {now : Nat} {s : State} {M : Bytes}
    (h : receive C rl now s M = none) : stepState C rl now s M = s := by
  unfold receive at h
  unfold stepState
  cases hr : receiveDetailed C rl now s M with
  | none => rfl
  | some p => rw [hr] at h; cases h

/-- T2(b): acceptance changes only (a) the one-time prekey that was used
    (deleted, if kind 0x02), (b) the peer record of the sender and, (c) for a
    Retirement Notice only, the retirement status of the Node Identifier `N`
    of the carried message, the outstanding Fetches for `N`, the Bundles held
    for `N` and, if `N` is the node's own identifier, its own retirement. -/
theorem T2_accept_frame {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h' : receiveDetailed C rl now s M = some (s', .sealed a)) :
    s'.suite = s.suite ∧ s'.ikPk = s.ikPk ∧ s'.ikSk = s.ikSk ∧ s'.sequence = s.sequence ∧
    s'.usedOneTime = s.usedOneTime ∧ s'.otherSuites = s.otherSuites ∧
    s'.presigned = s.presigned ∧ s'.nextPrekeyId = s.nextPrekeyId ∧
    -- retirement table, outstanding Fetches, held Bundles and own retirement:
    -- unchanged unless the message is a Retirement Notice; then `N` gets its
    -- new status, the Fetches for `N` are no longer outstanding, the Bundles
    -- of `N` are discarded, and nothing else changes
    (a.inner.contentType ≠ 4 → a.retirement = none) ∧
    (a.retirement = none → s'.retired = s.retired ∧ s'.pendingFetches = s.pendingFetches ∧
      s'.bundles = s.bundles ∧ s'.own = s.own) ∧
    (∀ N st, a.retirement = some (N, st) →
      a.inner.contentType = 4 ∧
      s'.retired N = some st ∧ (∀ n, n ≠ N → s'.retired n = s.retired n) ∧
      s'.pendingFetches = s.pendingFetches.filter (fun n => n != N) ∧
      s'.bundles = s.bundles.filter (fun x => x.1 != N) ∧
      s'.own = if N = s.ownId C then some (ownExposed now s.own) else s.own) ∧
    -- the prekey used is one the node held, with the kind/id of the envelope
    (a.prekey ∈ s.prekeys ∧ a.prekey.kind = a.body.prekeyKind ∧
      a.prekey.prekeyId = a.body.prekeyId) ∧
    -- prekeys: unchanged for kind ≠ 0x02; for kind 0x02 exactly the one-time
    -- prekeys with that id are removed, nothing else
    (a.body.prekeyKind ≠ 2 → s'.prekeys = s.prekeys) ∧
    (a.body.prekeyKind = 2 → ∀ p, p ∈ s'.prekeys ↔
        p ∈ s.prekeys ∧ ¬ (p.kind = 2 ∧ p.prekeyId = a.body.prekeyId)) ∧
    -- peer table: only the sender's record changes
    (∀ n, n ≠ a.inner.sender → s'.peers n = s.peers n) ∧
    -- the sender's record: existing identity key kept (or sender_ik if new),
    -- last_sequence set to the accepted sequence
    s'.peers a.inner.sender =
      some ⟨(match s.peers a.inner.sender with
              | some r => r.ik
              | none => a.inner.senderIk), a.inner.sequence⟩ := by
  have h := receiveDetailed_sealed_iff.mp h'
  obtain ⟨hA, rfl⟩ := receive_iff.mp h
  have hn := noticeCheck_some.mp hA.notice
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_,
    findPrekey_some hA.pk, ?_, ?_, ?_, ?_⟩
  · intro h4
    rcases hn with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h4
  · intro hr
    rw [acceptState_retired, acceptState_pendingFetches, acceptState_bundles, acceptState_own, hr]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro N st hr
    rw [acceptState_retired, acceptState_pendingFetches, acceptState_bundles, acceptState_own, hr]
    refine ⟨?_, by simp, fun n hne => by simp [hne], rfl, rfl, rfl⟩
    rcases hn with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h] at hr; cases hr
    · exact h
  · intro hk; simp [deleteOneTime, hk]
  · intro hk p
    simp only [acceptState_prekeys, deleteOneTime, hk, List.mem_filter, ite_true]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    constructor
    · rintro ⟨hm, h1⟩; exact ⟨hm, fun ⟨a1, a2⟩ => h1.elim (· a1) (· a2)⟩
    · rintro ⟨hm, h1⟩
      refine ⟨hm, ?_⟩
      by_cases h2 : p.kind = 2
      · exact Or.inr (fun h3 => h1 ⟨h2, h3⟩)
      · exact Or.inl h2
  · intro n hn; rw [acceptState_peers]; exact updatePeers_other _ _ _ _ n hn
  · cases hp : s.peers a.inner.sender <;> simp [updatePeers, hp]

/-- T2(c): an accepted Bundle changes only the set of outstanding Fetches (the
    Fetch it answers, for `N`, which was outstanding, is removed) and the
    Bundles the node holds (the accepted Bundle is added). -/
theorem T2_bundle_frame {now : Nat} {s s' : State} {M N : Bytes} {b : BundleBody}
    (h : receiveDetailed C rl now s M = some (s', .bundle N b)) :
    s' = { s with pendingFetches := s.pendingFetches.erase N
                  bundles := s.bundles ++ [(N, b)] } ∧ N ∈ s.pendingFetches :=
  let r := processBundle_some (receiveDetailed_bundle h)
  ⟨r.1, r.2.1⟩

/-- T2(d): an accepted Retirement message (type 0x05 or 0x06) changes only the
    retirement status of its Node Identifier `N`, the outstanding Fetches for
    `N`, the Bundles held for `N` and, if `N` is the node's own identifier, the
    node's own retirement. -/
theorem T2_retirement_frame {now : Nat} {s s' : State} {M N : Bytes} {st : RetStatus}
    (h : receiveDetailed C rl now s M = some (s', .retirement N st)) :
    s' = { s with retired := fun n => if n = N then some st else s.retired n
                  pendingFetches := s.pendingFetches.filter (fun n => n != N)
                  bundles := s.bundles.filter (fun x => x.1 != N)
                  own := if N = s.ownId C then some (ownExposed now s.own) else s.own } :=
  (processRetirement_some.mp (receiveDetailed_retirement h)).2

/-- Dispatch: a byte string with a valid Sealed header goes to the Sealed branch. -/
theorem receiveDetailed_of_sealed {now : Nat} {s : State} {M body : Bytes} {h : OuterHeader}
    (h8 : 8 ≤ M.length) (hh : (headerCodec (· == s.suite)).dec M = some (h, body))
    (hl : body.length = h.bodyLength) (ht : h.type = .sealed) :
    receiveDetailed C rl now s M = (receiveSealedDetailed C rl now s M).map fun p => (p.1, .sealed p.2) := by
  rw [receiveDetailed_eq h8 hh hl]
  simp only [ht, reduceCtorEq, ↓reduceIte, or_self, ne_eq, not_true_eq_false]

/-! ## T3 -/

theorem sealed_replay_rejected {now now' : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h : receiveSealedDetailed C rl now s M = some (s', a)) :
    receiveSealedDetailed C rl now' s' M = none := by
  obtain ⟨hA, rfl⟩ := receive_iff.mp h
  cases h2 : receiveSealedDetailed C rl now' (acceptState C now s a.body a.inner a.retirement) M with
  | none => rfl
  | some p =>
    obtain ⟨s'', a'⟩ := p
    obtain ⟨hB, -⟩ := receive_iff.mp h2
    exfalso
    -- the deterministic parsing steps agree
    have e1 : (a'.header, a'.bodyBytes) = (a.header, a.bodyBytes) := by
      have := hB.hdr; simp only [acceptState_suite] at this; rw [hA.hdr] at this
      exact (Option.some.inj this).symm
    simp only [Prod.mk.injEq] at e1
    obtain ⟨eh1, eb1⟩ := e1
    have e2 : a'.body = a.body := by
      have := hB.sb; simp only [acceptState_suite] at this; rw [eh1, eb1, hA.sb] at this
      exact (Option.some.inj this).symm
    have hfind := hB.pk
    simp only [acceptState_prekeys] at hfind
    rw [e2] at hfind
    by_cases hk : a.body.prekeyKind = 2
    · -- one-time prekey: it has been deleted
      rw [findPrekey_none_of] at hfind
      · cases hfind
      · rw [hk]; exact deleteOneTime_absent _ _
    · -- otherwise: same prekey, same plaintext, same inner message
      simp only [deleteOneTime, hk, ite_false] at hfind
      rw [hA.pk] at hfind
      have e3 : a'.prekey = a.prekey := (Option.some.inj hfind).symm
      have e4 : a'.plaintext = a.plaintext := by
        have := hB.pt; simp only [acceptState_suite] at this
        rw [e2, e3, hB.eh, ← hA.eh, hA.pt] at this
        exact (Option.some.inj this).symm
      have e5 : a'.inner = a.inner := by
        have := hB.inner; simp only [acceptState_suite] at this
        rw [e4, hA.inner] at this
        exact (Option.some.inj this).symm
      have hf := hB.fresh
      simp only [acceptState_peers, e5, seqFresh] at hf
      obtain ⟨r, hr, hq⟩ := updatePeers_self s.peers a.inner.sender a.inner.senderIk a.inner.sequence
      rw [hr] at hf
      simp at hf; omega

/-- T3(a): a Sealed Message accepted once is rejected when received again,
    at any later time. -/
theorem T3_replay_rejected {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (now' : Nat) :
    receiveDetailed C rl now' s' M = none := by
  have hs := receiveDetailed_sealed_iff.mp h
  obtain ⟨hA, rfl⟩ := receive_iff.mp hs
  have e := @receiveDetailed_of_sealed C rl now' (acceptState C now s a.body a.inner a.retirement) M _ _
    hA.len (by rw [acceptState_suite]; exact hA.hdr) hA.blen hA.sealed
  rw [e, sealed_replay_rejected hs]
  rfl

/-- One step never adds prekeys. -/
theorem step_prekeys_sublist (now : Nat) (s : State) (M : Bytes) :
    (stepState C rl now s M).prekeys.Sublist s.prekeys := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hr⟩
    · obtain ⟨-, rfl⟩ := receive_iff.mp hs
      rw [acceptState_prekeys]
      exact deleteOneTime_sublist _ _ _
    · obtain ⟨rfl, -⟩ := processBundle_some hb
      exact List.Sublist.refl _
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
      exact List.Sublist.refl _
  · exact List.Sublist.refl _

theorem accept_lastSeq_mono {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h : receiveSealedDetailed C rl now s M = some (s', a)) (S : Bytes) (q : Nat)
    (hq : ∃ r, s.peers S = some r ∧ q ≤ r.lastSequence) :
    ∃ r, s'.peers S = some r ∧ q ≤ r.lastSequence := by
  obtain ⟨hA, rfl⟩ := receive_iff.mp h
  obtain ⟨r, hr, hle⟩ := hq
  by_cases hS : S = a.inner.sender
  · subst hS
    have hf := hA.fresh
    simp only [seqFresh, hr, decide_eq_true_eq] at hf
    obtain ⟨r', hr', hq'⟩ := updatePeers_self s.peers a.inner.sender a.inner.senderIk a.inner.sequence
    exact ⟨r', by rw [acceptState_peers]; exact hr', by omega⟩
  · exact ⟨r, by rw [acceptState_peers, updatePeers_other _ _ _ _ _ hS, hr], hle⟩

theorem trace_seq_above (S : Bytes) : ∀ (Ms : List (Nat × Bytes)) (s : State) (q : Nat),
    (∃ r, s.peers S = some r ∧ q ≤ r.lastSequence) →
    ∀ b ∈ (runTrace C rl s Ms).2, b.inner.sender = S → q < b.inner.sequence
  | [], s, q, _, b, hb, _ => by simp [runTrace] at hb
  | (now, M) :: Ms, s, q, hq, b, hb, hS => by
    simp only [runTrace] at hb
    split at hb
    · rename_i s' a h
      have h := receiveDetailed_sealed_iff.mp h
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · obtain ⟨hA, -⟩ := receive_iff.mp h
        obtain ⟨r, hr, hle⟩ := hq
        have hf := hA.fresh
        simp only [seqFresh, hS, hr, decide_eq_true_eq] at hf
        omega
      · exact trace_seq_above S Ms s' q (accept_lastSeq_mono h S q hq) b hb hS
    · rename_i s' _ _ h
      obtain ⟨rfl, -⟩ := processBundle_some (receiveDetailed_bundle h)
      exact trace_seq_above S Ms { s with pendingFetches := s.pendingFetches.erase _,
                                          bundles := s.bundles ++ [(_, _)] } q hq b hb hS
    · rename_i s' _ _ h
      obtain ⟨-, rfl⟩ := processRetirement_some.mp (receiveDetailed_retirement h)
      exact trace_seq_above S Ms (applyRetirement C _ s _ _) q hq b hb hS
    · exact trace_seq_above S Ms s q hq b hb hS

/-- T3(b): along any trace, the accepted sequence numbers of each sender are
    strictly increasing. -/
theorem T3_sequences_increasing : ∀ (s : State) (Ms : List (Nat × Bytes)),
    (runTrace C rl s Ms).2.Pairwise
      (fun a b => a.inner.sender = b.inner.sender → a.inner.sequence < b.inner.sequence)
  | s, [] => by simp [runTrace]
  | s, (now, M) :: Ms => by
    simp only [runTrace]
    split
    · rename_i s' a h
      refine List.Pairwise.cons ?_ (T3_sequences_increasing s' Ms)
      intro b hb hS
      obtain ⟨-, rfl⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
      obtain ⟨r, hr, hq⟩ :=
        updatePeers_self s.peers a.inner.sender a.inner.senderIk a.inner.sequence
      exact trace_seq_above a.inner.sender Ms _ a.inner.sequence
        ⟨r, by rw [acceptState_peers]; exact hr, by omega⟩ b hb hS.symm
    · rename_i s' _ _ _; exact T3_sequences_increasing s' Ms
    · rename_i s' _ _ _; exact T3_sequences_increasing s' Ms
    · exact T3_sequences_increasing s Ms

/-- If no one-time prekey `k` is held, none is held after any trace, and no
    message of the trace uses one-time prekey `k`. -/
theorem trace_otp_absent (k : Nat) : ∀ (Ms : List (Nat × Bytes)) (s : State),
    (∀ p ∈ s.prekeys, ¬ (p.kind = 2 ∧ p.prekeyId = k)) →
    (∀ p ∈ (runTrace C rl s Ms).1.prekeys, ¬ (p.kind = 2 ∧ p.prekeyId = k)) ∧
    (∀ b ∈ (runTrace C rl s Ms).2, ¬ (b.body.prekeyKind = 2 ∧ b.body.prekeyId = k))
  | [], s, h => ⟨h, by simp [runTrace]⟩
  | (now, M) :: Ms, s, h => by
    simp only [runTrace]
    split
    · rename_i s' a hr
      obtain ⟨hA, rfl⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp hr)
      have h' : ∀ p ∈ (acceptState C now s a.body a.inner a.retirement).prekeys,
          ¬ (p.kind = 2 ∧ p.prekeyId = k) :=
        fun p hp => h p ((deleteOneTime_sublist _ _ _).subset (by simpa using hp))
      obtain ⟨ih1, ih2⟩ := trace_otp_absent k Ms _ h'
      refine ⟨ih1, ?_⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · obtain ⟨hm, hk, hi⟩ := findPrekey_some hA.pk
        intro ⟨h1, h2⟩
        exact h _ hm ⟨hk.trans h1, hi.trans h2⟩
      · exact ih2 b hb
    · rename_i s' _ _ hr
      obtain ⟨rfl, -⟩ := processBundle_some (receiveDetailed_bundle hr)
      exact trace_otp_absent k Ms _ h
    · rename_i s' _ _ hr
      obtain ⟨-, rfl⟩ := processRetirement_some.mp (receiveDetailed_retirement hr)
      exact trace_otp_absent k Ms (applyRetirement C _ s _ _) h
    · exact trace_otp_absent k Ms s h

/-- T3(c): along any trace, a one-time prekey is used by at most one accepted
    message. -/
theorem T3_one_time_prekey_used_once : ∀ (s : State) (Ms : List (Nat × Bytes)),
    (runTrace C rl s Ms).2.Pairwise
      (fun a b => a.body.prekeyKind = 2 → b.body.prekeyKind = 2 →
        a.body.prekeyId ≠ b.body.prekeyId)
  | s, [] => by simp [runTrace]
  | s, (now, M) :: Ms => by
    simp only [runTrace]
    split
    · rename_i s' a h
      refine List.Pairwise.cons ?_ (T3_one_time_prekey_used_once s' Ms)
      intro b hb hk1 hk2 hid
      obtain ⟨-, rfl⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
      have habs : ∀ p ∈ (acceptState C now s a.body a.inner a.retirement).prekeys,
          ¬ (p.kind = 2 ∧ p.prekeyId = a.body.prekeyId) := by
        simp only [acceptState_prekeys, hk1]; exact deleteOneTime_absent _ _
      exact (trace_otp_absent _ Ms _ habs).2 b hb ⟨hk2, hid.symm⟩
    · rename_i s' _ _ _; exact T3_one_time_prekey_used_once s' Ms
    · rename_i s' _ _ _; exact T3_one_time_prekey_used_once s' Ms
    · exact T3_one_time_prekey_used_once s Ms

/-- T3(d) (spec "Node State": "MUST NOT delete a peer record or decrease its
    `last_sequence`"): no receive step removes a peer record or decreases its
    `last_sequence`. -/
theorem T3_peer_records_persist (now : Nat) (s : State) (M : Bytes) (S : Bytes)
    (r : PeerRecord) (hr : s.peers S = some r) :
    ∃ r', (stepState C rl now s M).peers S = some r' ∧ r.lastSequence ≤ r'.lastSequence := by
  unfold stepState
  split
  · rename_i s' e h
    rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hb⟩
    · exact accept_lastSeq_mono hs S _ ⟨r, hr, Nat.le_refl _⟩
    · obtain ⟨rfl, -⟩ := processBundle_some hb
      exact ⟨r, hr, Nat.le_refl _⟩
    · obtain ⟨-, rfl⟩ := processRetirement_some.mp hb
      exact ⟨r, hr, Nat.le_refl _⟩
  · exact ⟨r, hr, Nat.le_refl _⟩

/-! ## T7 -/

/-- T7: after accepting a message encrypted to one-time prekey `k`, the private
    key of `k` is absent from the state (in particular the exact prekey record
    used, with its `sk`, is gone), and it stays absent after any further
    sequence of received messages. -/
theorem T7_forward_secrecy {now : Nat} {s s' : State} {M : Bytes} {a : Accepted}
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (hk : a.body.prekeyKind = 2) :
    a.prekey ∉ s'.prekeys ∧
    ∀ Ms : List (Nat × Bytes), ∀ p ∈ (runTrace C rl s' Ms).1.prekeys,
      ¬ (p.kind = 2 ∧ p.prekeyId = a.body.prekeyId) := by
  obtain ⟨hA, rfl⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  have habs : ∀ p ∈ (acceptState C now s a.body a.inner a.retirement).prekeys,
      ¬ (p.kind = 2 ∧ p.prekeyId = a.body.prekeyId) := by
    simp only [acceptState_prekeys, hk]; exact deleteOneTime_absent _ _
  obtain ⟨-, hkk, hid⟩ := findPrekey_some hA.pk
  exact ⟨fun hm => habs _ hm ⟨hkk.trans hk, hid⟩,
    fun Ms => (trace_otp_absent _ Ms _ habs).1⟩

/-- T7 (no re-adding): no receive step, accepting or rejecting, ever adds a
    prekey (private key) to the state. -/
theorem T7_no_readd (now : Nat) (s : State) (M : Bytes) :
    ∀ p ∈ (stepState C rl now s M).prekeys, p ∈ s.prekeys :=
  fun _ hp => (step_prekeys_sublist now s M).subset hp

end Pqsm
