import Ecdp.Node

namespace Ecdp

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
  fresh : seqFresh s.peers a.inner = true
  ack : ackStatusOk a.inner = true
  rate : ((s.peers a.inner.sender).isSome || !rl s now) = true

theorem check_eq_some {b : Bool} {u : Unit} : check b = some u ↔ b = true := by
  cases b <;> simp [check]

theorem receive_iff {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes} {a : Accepted} :
    receiveSealedDetailed C rl now s M = some (s', a) ↔
      Accepts C rl now s M a ∧ s' = acceptState s a.body a.inner := by
  constructor
  · intro h
    simp only [receiveSealedDetailed, bind, Option.bind_eq_some_iff, check_eq_some, pure,
      decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨_, h1, ⟨hh, bb⟩, h2, _, h3, _, h4, _, h5, sb, h6, _, h7, pk, h8, pt, h9, m, h10,
      _, ⟨⟨h11a, h11b⟩, h11c⟩, _, h12, _, h13, _, h14, _, h14b, h15⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h15
    obtain ⟨rfl, rfl⟩ := h15
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, h9, h10, h11a, h11b, h11c, h12, h13, h14, h14b⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨hdr, bb, sb, eh, pk, pt, m⟩ := a
    have e := h.eh
    simp only at e
    subst e
    simp only [receiveSealedDetailed, bind, Option.bind_eq_some_iff, check_eq_some, pure,
      decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨(), h.len, _, h.hdr, (), h.blen, (), h.sealed, (), h.minlen, _, h.sb, (), h.rcv, _, h.pk,
      _, h.pt, _, h.inner, (), ⟨⟨h.sender, h.notZero⟩, h.notSelf⟩, (), h.sig, (), h.fresh, (),
      h.ack, (), h.rate, rfl⟩

end Ecdp

namespace Ecdp

theorem receiveDetailed_sealed_iff {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {a : Accepted} :
    receiveDetailed C rl now s M = some (s', .sealed a) ↔
      receiveSealedDetailed C rl now s M = some (s', a) := by
  constructor
  · intro h
    unfold receiveDetailed at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hh body _
        split at h
        · cases h
        · split at h
          · cases hp : processBundle C now s M <;> rw [hp] at h <;> simp at h
          · split at h
            · cases h
            · cases hr : receiveSealedDetailed C rl now s M with
              | none => rw [hr] at h; cases h
              | some p =>
                rw [hr] at h
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Event.sealed.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rfl
  · intro h
    obtain ⟨hA, -⟩ := receive_iff.mp h
    unfold receiveDetailed
    have h8 : ¬ M.length < 8 := by have := hA.len; omega
    simp only [h8, ↓reduceIte, hA.hdr, hA.blen, ne_eq, not_true_eq_false, hA.sealed,
      reduceCtorEq, h, Option.map_some]

theorem receiveDetailed_bundle {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {N : Bytes} {b : BundleBody}
    (h : receiveDetailed C rl now s M = some (s', .bundle N b)) :
    processBundle C now s M = some (s', N, b) := by
  unfold receiveDetailed at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases hp : processBundle C now s M with
          | none => rw [hp] at h; cases h
          | some r =>
            rw [hp] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Event.bundle.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rfl
        · split at h
          · cases h
          · cases hr : receiveSealedDetailed C rl now s M <;> rw [hr] at h <;> simp at h

/-- Every accepted message is either an accepted Sealed Message or an accepted Bundle. -/
theorem receiveDetailed_cases {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes} {e : Event}
    (h : receiveDetailed C rl now s M = some (s', e)) :
    (∃ a, e = .sealed a ∧ receiveSealedDetailed C rl now s M = some (s', a)) ∨
    (∃ N b, e = .bundle N b ∧ processBundle C now s M = some (s', N, b)) := by
  cases e with
  | sealed a => exact Or.inl ⟨a, rfl, receiveDetailed_sealed_iff.mp h⟩
  | bundle N b => exact Or.inr ⟨N, b, rfl, receiveDetailed_bundle h⟩

theorem processBundle_some {C : Crypto} {now : Nat} {s s' : State} {M N : Bytes}
    {b : BundleBody} (h : processBundle C now s M = some (s', N, b)) :
    s' = { s with pendingFetches := s.pendingFetches.erase N } ∧ N ∈ s.pendingFetches ∧
    validateBundle C now N s.suite M = some b := by
  unfold processBundle at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨msg, -, h⟩ := h
  split at h
  · rename_i bb _
    simp only [Option.bind_eq_some_iff, check_eq_some, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, hc, b', hv, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, List.contains_iff_mem.mp hc, hv⟩
  · cases h

end Ecdp
