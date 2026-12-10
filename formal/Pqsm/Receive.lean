import Pqsm.Node

namespace Pqsm

/-- All checks of steps 1–11 succeed for `M` in state `s`, producing `a`. -/
structure Accepts (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) (a : Accepted) : Prop where
  len : 8 ≤ M.length
  hdr : (headerCodec (· == s.suite)).dec M = some (a.header, a.bodyBytes)
  blen : a.bodyBytes.length = a.header.bodyLength
  sealed : a.header.type = .sealed
  minlen : minSealedBodyLength s.suite ≤ a.header.bodyLength
  sb : Codec.decodeFull (sealedBodyCodec s.suite a.header.bodyLength) a.bodyBytes = some a.body
  rcv : a.body.receiver = s.ownId C
  pk : findPrekey s.prekeys a.body.prekeyKind a.body.prekeyId = some a.prekey
  eh : a.envelopeHeader = M.take 45
  pt : C.openBase s.suite a.body.enc a.prekey.sk
        (sealedInfo s.suite a.body.receiver a.body.prekeyKind a.body.prekeyId)
        a.envelopeHeader a.body.ciphertext = some a.plaintext
  inner : parseInner s.suite a.plaintext = some a.inner
  sender : a.inner.sender = nodeId C s.suite a.inner.senderIk
  notZero : a.inner.sender ≠ zeroId
  notSelf : a.inner.sender ≠ s.ownId C
  sig : C.verify s.suite a.inner.senderIk
        (messageSignedData a.envelopeHeader a.body.enc a.inner) a.inner.signature = true
  /-- step 10: the sender is not retired, or the message is a Retirement
      Notice that carries a Retirement message for the sender -/
  notRetired : s.retired a.inner.sender = none ∨ noticeForSender C s a.inner = true
  fresh : seqFresh s.peers a.inner = true
  ack : ackStatusOk a.inner = true
  /-- step 11: the content of a Retirement Notice is a Retirement message that
      the node accepts in its current state; `a.retirement` is its effect -/
  notice : noticeCheck C s a.inner = some a.retirement
  rate : ((s.peers a.inner.sender).isSome || !rl s now) = true

theorem check_eq_some {b : Bool} {u : Unit} : check b = some u ↔ b = true := by
  cases b <;> simp [check]

theorem receive_iff {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes} {a : Accepted} :
    receiveSealedDetailed C rl now s M = some (s', a) ↔
      Accepts C rl now s M a ∧ s' = acceptState C now s a.body a.inner a.retirement := by
  constructor
  · intro h
    simp only [receiveSealedDetailed, bind, Option.bind_eq_some_iff, check_eq_some, pure,
      decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, Bool.or_eq_true] at h
    obtain ⟨_, h1, ⟨hh, bb⟩, h2, _, h3, _, h4, _, h5, sb, h6, _, h7, pk, h8, pt, h9, m, h10,
      _, ⟨⟨h11a, h11b⟩, h11c⟩, _, h12, _, h12b, _, h13, _, h14, ret, h14a, _, h14b, h15⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h15
    obtain ⟨rfl, rfl⟩ := h15
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, h9, h10, h11a, h11b, h11c, h12, h12b, h13, h14,
      h14a, Bool.or_eq_true _ _ ▸ h14b⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨hdr, bb, sb, eh, pk, pt, m, ret⟩ := a
    have e := h.eh
    simp only at e
    subst e
    simp only [receiveSealedDetailed, bind, Option.bind_eq_some_iff, check_eq_some, pure,
      decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, Bool.or_eq_true]
    exact ⟨(), h.len, _, h.hdr, (), h.blen, (), h.sealed, (), h.minlen, _, h.sb, (), h.rcv, _, h.pk,
      _, h.pt, _, h.inner, (), ⟨⟨h.sender, h.notZero⟩, h.notSelf⟩, (), h.sig, (), h.notRetired,
      (), h.fresh, (), h.ack, _, h.notice, (), (Bool.or_eq_true _ _ ▸ h.rate), rfl⟩

end Pqsm

namespace Pqsm

/-! ## The state after acceptance, field by field -/

section
variable (C : Crypto) (now : Nat) (s : State) (sb : SealedBody) (m : InnerMessage)
  (ret : Option (Bytes × RetStatus))

@[simp] theorem acceptState_suite : (acceptState C now s sb m ret).suite = s.suite := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_ikPk : (acceptState C now s sb m ret).ikPk = s.ikPk := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_ikSk : (acceptState C now s sb m ret).ikSk = s.ikSk := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_sequence : (acceptState C now s sb m ret).sequence = s.sequence := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_usedOneTime :
    (acceptState C now s sb m ret).usedOneTime = s.usedOneTime := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_otherSuites :
    (acceptState C now s sb m ret).otherSuites = s.otherSuites := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_prekeys :
    (acceptState C now s sb m ret).prekeys = deleteOneTime s.prekeys sb.prekeyKind sb.prekeyId := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_peers :
    (acceptState C now s sb m ret).peers = updatePeers s.peers m.sender m.senderIk m.sequence := by
  unfold acceptState; cases ret <;> rfl
theorem acceptState_retired : (acceptState C now s sb m ret).retired =
    match ret with
    | some (N, st) => fun n => if n = N then some st else s.retired n
    | none => s.retired := by
  unfold acceptState; cases ret <;> rfl
theorem acceptState_pendingFetches : (acceptState C now s sb m ret).pendingFetches =
    match ret with
    | some (N, _) => s.pendingFetches.filter (fun n => n != N)
    | none => s.pendingFetches := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_peersElsewhere :
    (acceptState C now s sb m ret).peersElsewhere = s.peersElsewhere := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_ownIds :
    (acceptState C now s sb m ret).ownIds = s.ownIds := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_presigned :
    (acceptState C now s sb m ret).presigned = s.presigned := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_nextPrekeyId :
    (acceptState C now s sb m ret).nextPrekeyId = s.nextPrekeyId := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_replaced :
    (acceptState C now s sb m ret).replaced = s.replaced := by
  unfold acceptState; cases ret <;> rfl
theorem acceptState_bundles : (acceptState C now s sb m ret).bundles =
    match ret with
    | some (N, _) => s.bundles.filter (fun x => x.1 != N)
    | none => s.bundles := by
  unfold acceptState; cases ret <;> rfl
theorem acceptState_own : (acceptState C now s sb m ret).own =
    match ret with
    | some (N, _) => if N = s.ownId C then some (ownExposed now s.own) else s.own
    | none => s.own := by
  unfold acceptState; cases ret <;> rfl
@[simp] theorem acceptState_ownId (C' : Crypto) :
    (acceptState C now s sb m ret).ownId C' = s.ownId C' := by
  simp [State.ownId]

end

/-! ## The step-2 dispatch -/

/-- Steps 1 and 2 on `M`: the header that the node decodes, when the length
    checks pass. -/
theorem receiveDetailed_eq {C : Crypto} {rl : RateLimit} {now : Nat} {s : State} {M body : Bytes}
    {h : OuterHeader} (h8 : 8 ≤ M.length)
    (hh : (headerCodec (· == s.suite)).dec M = some (h, body)) (hl : body.length = h.bodyLength) :
    receiveDetailed C rl now s M =
      if h.type = .bundle then
        (processBundle C now s M).map fun r => (r.1, .bundle r.2.1 r.2.2)
      else if h.type = .revocation ∨ h.type = .rotation then
        (processRetirement C now s M).map fun r => (r.1, .retirement r.2.1 r.2.2)
      else if h.type ≠ .sealed then none
      else (receiveSealedDetailed C rl now s M).map fun p => (p.1, .sealed p.2) := by
  unfold receiveDetailed
  have h8' : ¬ M.length < 8 := by omega
  simp only [h8', ↓reduceIte, hh, hl, ne_eq, not_true_eq_false]

/-- An accepted byte string passed steps 1 and 2. -/
theorem receiveDetailed_some_header {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M : Bytes} {e : Event} (h : receiveDetailed C rl now s M = some (s', e)) :
    ∃ hd body, 8 ≤ M.length ∧ (headerCodec (· == s.suite)).dec M = some (hd, body) ∧
      body.length = hd.bodyLength := by
  unfold receiveDetailed at h
  split at h
  · cases h
  · rename_i h8
    split at h
    · cases h
    · rename_i hd body hh
      split at h
      · cases h
      · rename_i hl
        exact ⟨hd, body, by omega, hh, by omega⟩

/-- Every accepted message is an accepted Sealed Message, an accepted Bundle
    or an accepted Retirement message, according to its `type`. -/
theorem receiveDetailed_cases' {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {e : Event} (h : receiveDetailed C rl now s M = some (s', e)) :
    ∃ hd body, 8 ≤ M.length ∧ (headerCodec (· == s.suite)).dec M = some (hd, body) ∧
      body.length = hd.bodyLength ∧
      ((∃ a, e = .sealed a ∧ hd.type = .sealed ∧
          receiveSealedDetailed C rl now s M = some (s', a)) ∨
       (∃ N b, e = .bundle N b ∧ hd.type = .bundle ∧ processBundle C now s M = some (s', N, b)) ∨
       (∃ N st, e = .retirement N st ∧ (hd.type = .revocation ∨ hd.type = .rotation) ∧
          processRetirement C now s M = some (s', N, st))) := by
  obtain ⟨hd, body, h8, hh, hl⟩ := receiveDetailed_some_header h
  refine ⟨hd, body, h8, hh, hl, ?_⟩
  rw [receiveDetailed_eq h8 hh hl] at h
  split at h
  · rename_i ht
    cases hp : processBundle C now s M with
    | none => rw [hp] at h; cases h
    | some r =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨_, _, rfl, ht, rfl⟩)
  · split at h
    · rename_i ht
      cases hp : processRetirement C now s M with
      | none => rw [hp] at h; cases h
      | some r =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inr ⟨_, _, rfl, ht, rfl⟩)
    · split at h
      · cases h
      · rename_i ht
        cases hp : receiveSealedDetailed C rl now s M with
        | none => rw [hp] at h; cases h
        | some r =>
          rw [hp] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨_, rfl, by simpa using ht, rfl⟩

/-- Every accepted message is an accepted Sealed Message, an accepted Bundle
    or an accepted Retirement message. -/
theorem receiveDetailed_cases {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) :
    (∃ a, e = .sealed a ∧ receiveSealedDetailed C rl now s M = some (s', a)) ∨
    (∃ N b, e = .bundle N b ∧ processBundle C now s M = some (s', N, b)) ∨
    (∃ N st, e = .retirement N st ∧ processRetirement C now s M = some (s', N, st)) := by
  obtain ⟨_, _, -, -, -, h | h | h⟩ := receiveDetailed_cases' h
  · obtain ⟨a, e, -, h⟩ := h; exact Or.inl ⟨a, e, h⟩
  · obtain ⟨N, b, e, -, h⟩ := h; exact Or.inr (Or.inl ⟨N, b, e, h⟩)
  · obtain ⟨N, st, e, -, h⟩ := h; exact Or.inr (Or.inr ⟨N, st, e, h⟩)

theorem receiveDetailed_sealed_iff {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {a : Accepted} :
    receiveDetailed C rl now s M = some (s', .sealed a) ↔
      receiveSealedDetailed C rl now s M = some (s', a) := by
  constructor
  · intro h
    rcases receiveDetailed_cases h with ⟨a', e, h⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩
    · cases e; exact h
    · cases e
    · cases e
  · intro h
    obtain ⟨hA, -⟩ := receive_iff.mp h
    rw [receiveDetailed_eq hA.len hA.hdr hA.blen]
    simp only [hA.sealed, reduceCtorEq, ↓reduceIte, or_self, ne_eq, not_true_eq_false, h,
      Option.map_some]

theorem receiveDetailed_bundle {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {N : Bytes} {b : BundleBody}
    (h : receiveDetailed C rl now s M = some (s', .bundle N b)) :
    processBundle C now s M = some (s', N, b) := by
  rcases receiveDetailed_cases h with ⟨_, e, -⟩ | ⟨_, _, e, h⟩ | ⟨_, _, e, -⟩
  · cases e
  · cases e; exact h
  · cases e

theorem receiveDetailed_retirement {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M : Bytes} {N : Bytes} {st : RetStatus}
    (h : receiveDetailed C rl now s M = some (s', .retirement N st)) :
    processRetirement C now s M = some (s', N, st) := by
  rcases receiveDetailed_cases h with ⟨_, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, h⟩
  · cases e
  · cases e
  · cases e; exact h

theorem processBundle_some {C : Crypto} {now : Nat} {s s' : State} {M N : Bytes}
    {b : BundleBody} (h : processBundle C now s M = some (s', N, b)) :
    s' = { s with pendingFetches := s.pendingFetches.erase N
                  bundles := s.bundles ++ [(N, b)] } ∧ N ∈ s.pendingFetches ∧
    validateBundle C now N s.suite M = some b ∧ s.retired N = none := by
  unfold processBundle at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨msg, -, h⟩ := h
  split at h
  · rename_i bb _
    simp only [Option.bind_eq_some_iff, check_eq_some, pure, Option.some.injEq,
      Prod.mk.injEq, Option.isNone_iff_eq_none] at h
    obtain ⟨-, hc, -, hr, b', hv, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, List.contains_iff_mem.mp hc, hv, hr⟩
  · cases h

/-! ## Retirement messages -/

theorem retClaim_some {C : Crypto} {X : Suite} {body : Body} {N : Bytes}
    {c : RetClaim} (h : retClaim C X body = some (N, c)) :
    (∃ b, body = .revocation b ∧ validRevocation C X b = true ∧ N = nodeId C X b.ik ∧
        c = .revoke) ∨
    (∃ b, body = .rotation b ∧ validRotation C X b = true ∧ N = nodeId C X b.ik ∧
        c = .rotate b.newSuite b.newNodeId (C.sha256 b.successor)) := by
  cases body <;> simp only [retClaim] at h <;> try cases h
  · rename_i b
    split at h
    · rename_i hv; cases h; exact Or.inl ⟨b, rfl, hv, rfl, rfl⟩
    · cases h
  · rename_i b
    split at h
    · rename_i hv; cases h; exact Or.inr ⟨b, rfl, hv, rfl, rfl⟩
    · cases h

theorem parseRetirement_some {C : Crypto} {sup : Suite → Bool} {X : Suite} {M N : Bytes}
    {c : RetClaim} :
    parseRetirement C sup X M = some (N, c) ↔
      ∃ msg, decodeMessage sup M = some msg ∧ msg.header.suite = X ∧
        retClaim C X msg.body = some (N, c) := by
  simp only [parseRetirement, bind, Option.bind_eq_some_iff, check_eq_some, beq_iff_eq]
  constructor
  · rintro ⟨msg, h1, _, h2, h3⟩; exact ⟨msg, h1, h2, h3⟩
  · rintro ⟨msg, h1, h2, h3⟩; exact ⟨msg, h1, (), h2, h3⟩

/-- `checkRetirement` succeeds exactly when rules 1–3 hold. -/
theorem checkRetirement_some {C : Crypto} {s : State} {via : Option Bytes} {M N : Bytes}
    {st : RetStatus} :
    checkRetirement C s via M = some (N, st) ↔
      ∃ c, parseRetirement C s.supports s.suite M = some (N, c) ∧
        concernedBy C s via N = true ∧ nextStatus c (s.retired N) = some st := by
  simp only [checkRetirement, bind, Option.bind_eq_some_iff, check_eq_some, pure,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨N', c⟩, h1, _, h2, st', h3, rfl, rfl⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨(N, c), h1, (), h2, st, h3, rfl, rfl⟩

/-- Rule 2, the three cases. -/
theorem concernedBy_iff {C : Crypto} {s : State} {via : Option Bytes} {N : Bytes} :
    concernedBy C s via N = true ↔
      s.concerned N = true ∨ ((s.keyless = false ∧ N = s.ownId C) ∨ N ∈ s.ownIds) ∨
        via = some N := by
  simp [concernedBy, State.isOwnId, State.ownId, or_assoc]

theorem concernedBy_own {C : Crypto} {s : State} {via : Option Bytes} (hk : s.keyless = false) :
    concernedBy C s via (s.ownId C) = true :=
  concernedBy_iff.mpr (Or.inr (Or.inl (Or.inl ⟨hk, rfl⟩)))

theorem processRetirement_some {C : Crypto} {now : Nat} {s s' : State} {M N : Bytes}
    {st : RetStatus} :
    processRetirement C now s M = some (s', N, st) ↔
      checkRetirement C s none M = some (N, st) ∧ s' = applyRetirement C now s N st := by
  unfold processRetirement
  cases h : checkRetirement C s none M with
  | none => simp
  | some r =>
    obtain ⟨N', st'⟩ := r
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩

/-- Step 11 for a Retirement Notice, as two cases. -/
theorem noticeCheck_some {C : Crypto} {s : State} {m : InnerMessage}
    {ret : Option (Bytes × RetStatus)} :
    noticeCheck C s m = some ret ↔
      (m.contentType ≠ 4 ∧ ret = none) ∨
      (m.contentType = 4 ∧ ∃ N st, ret = some (N, st) ∧
        checkRetirement C s (some m.sender) m.content = some (N, st)) := by
  unfold noticeCheck
  split
  · rename_i h4
    cases hc : checkRetirement C s (some m.sender) m.content with
    | none => simp [h4]
    | some r =>
      obtain ⟨N, st⟩ := r
      simp only [Option.map_some, Option.some.injEq, ne_eq, h4, not_true_eq_false, false_and,
        true_and, false_or, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨N, st, rfl, rfl, rfl⟩
      · rintro ⟨N', st', rfl, rfl, rfl⟩; rfl
  · rename_i h4
    simp only [Option.some.injEq, ne_eq, h4, not_false_eq_true, true_and, false_and, or_false]
    exact eq_comm

end Pqsm
