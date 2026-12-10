/-
  T6: authentication and binding (spec "Inner Message", "Security
  Considerations: Authentication"). Uses `Unforgeable` and `NodeIdInjective`.
-/
import Pqsm.FormatLemmas
import Pqsm.Theorems.StateProps

namespace Pqsm

variable {C : Crypto} {rl : RateLimit} {now : Nat}

/-- T6 (authentication). If a node accepts a message with sender `S`, then
    the EnvelopeHeader covered by the signature is the exact first 45 bytes of
    the received message — Outer Header, `receiver` (= this node's NodeID),
    `prekey_kind`, `prekey_id` — and, under unforgeability and NodeID-hash
    injectivity, the holder of the (unique) identity key whose hash is `S`
    signed `message_signed_data(EnvelopeHeader, enc, inner)`.
    Hypotheses: `Unforgeable` (signature), `NodeIdInjective` (uniqueness). -/
theorem T6_authentication {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) (hInj : NodeIdInjective C)
    {s s' : State} {M : Bytes} {a : Accepted}
    (h' : receiveDetailed C rl now s M = some (s', .sealed a)) :
    a.envelopeHeader = M.take 45 ∧
    a.envelopeHeader = encodeHeader a.header ++ a.body.receiver ++ u8 a.body.prekeyKind
        ++ u32 a.body.prekeyId ∧
    M = a.envelopeHeader ++ a.body.enc ++ a.body.ciphertext ∧
    a.body.receiver = s.ownId C ∧
    a.prekey.kind = a.body.prekeyKind ∧ a.prekey.prekeyId = a.body.prekeyId ∧
    nodeId C s.suite a.inner.senderIk = a.inner.sender ∧
    ∀ ik, nodeId C s.suite ik = a.inner.sender →
      signedBy s.suite ik (messageSignedData a.envelopeHeader a.body.enc a.inner) := by
  have h := receiveDetailed_sealed_iff.mp h'
  obtain ⟨hA, -⟩ := receive_iff.mp h
  obtain ⟨hl1, -, -, hl4⟩ := sealed_layout hA.hdr hA.minlen hA.sb
  obtain ⟨-, hk, hi⟩ := findPrekey_some hA.pk
  refine ⟨hA.eh, hA.eh ▸ hl1, hA.eh ▸ hl4, hA.rcv, hk, hi, hA.sender.symm, ?_⟩
  intro ik hik
  have := hInj _ _ _ (hik.trans hA.sender)
  subst this
  exact hUF _ _ _ _ hA.sig

theorem msd_inj {E E' e e' : Bytes} {m m' : InnerMessage}
    (hE : E.length = E'.length) (he : e.length = e'.length)
    (h : messageSignedData E e m = messageSignedData E' e' m') :
    E = E' ∧ e = e' ∧ innerSignedPart m = innerSignedPart m' := by
  simp only [messageSignedData, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  obtain ⟨rfl, h3⟩ := List.append_inj h2 hE
  obtain ⟨rfl, h4⟩ := List.append_inj h3 he
  exact ⟨rfl, rfl, h4⟩

/-- T6 (binding). Suppose the holder of identity key `ik` signed only the
    `message_signed_data` of the envelopes listed in `sent` (each an
    EnvelopeHeader of 45 bytes, an `enc` of `Nenc` bytes and an inner message).
    Then any accepted message whose sender is `nodeId ik` carries exactly one of
    those (EnvelopeHeader, enc) pairs together with the same signed inner fields:
    a signed Inner Message cannot be accepted inside a different envelope
    (other receiver, prekey, suite, length or `enc`).
    Hypotheses: `Unforgeable`, `NodeIdInjective`. -/
theorem T6_binding {signedBy : Suite → Bytes → Bytes → Prop}
    (hUF : Unforgeable C signedBy) (hInj : NodeIdInjective C)
    {s s' : State} {M : Bytes} {a : Accepted} (ik : Bytes)
    (sent : List (Bytes × Bytes × InnerMessage))
    (hsent : ∀ x ∈ sent, x.1.length = 45 ∧ x.2.1.length = Nenc s.suite)
    (hOnly : ∀ d, signedBy s.suite ik d →
      ∃ x ∈ sent, d = messageSignedData x.1 x.2.1 x.2.2)
    (h' : receiveDetailed C rl now s M = some (s', .sealed a))
    (hS : a.inner.sender = nodeId C s.suite ik) :
    ∃ x ∈ sent, x.1 = M.take 45 ∧ x.2.1 = a.body.enc ∧
      innerSignedPart x.2.2 = innerSignedPart a.inner := by
  have h := receiveDetailed_sealed_iff.mp h'
  obtain ⟨heh, -, -, -, -, -, -, hsig⟩ := T6_authentication hUF hInj h'
  obtain ⟨hA, -⟩ := receive_iff.mp h
  obtain ⟨-, hl45, hle, -⟩ := sealed_layout hA.hdr hA.minlen hA.sb
  obtain ⟨x, hx, hd⟩ := hOnly _ (hsig ik hS.symm)
  obtain ⟨hx1, hx2⟩ := hsent x hx
  have := msd_inj (by rw [heh, hl45, hx1]) (by rw [hle, hx2]) hd
  exact ⟨x, hx, this.1.symm.trans heh, this.2.1.symm, this.2.2.symm⟩

/-- Every peer record's identity key hashes to its Node Identifier. -/
def PeersConsistent (C : Crypto) (s : State) : Prop :=
  ∀ S r, s.peers S = some r → nodeId C s.suite r.ik = S

/-- T6 (peer table, spec "Since a Node Identifier is the hash of the identity
    public key, an existing peer record always contains the same identity public
    key as any later accepted message from that peer"). The invariant is
    preserved by every receive step (no hypothesis), and under
    `NodeIdInjective` the stored key equals `sender_ik` of the accepted message. -/
theorem T6_peer_ik_consistent (hInj : NodeIdInjective C)
    {s s' : State} {M : Bytes} {a : Accepted} (hinv : PeersConsistent C s)
    (h' : receiveDetailed C rl now s M = some (s', .sealed a)) :
    PeersConsistent C s' ∧
    ∀ r, s.peers a.inner.sender = some r → r.ik = a.inner.senderIk := by
  have h := receiveDetailed_sealed_iff.mp h'
  obtain ⟨hA, rfl⟩ := receive_iff.mp h
  refine ⟨?_, ?_⟩
  · intro S r hr
    simp only [acceptState_peers, acceptState_suite, updatePeers] at hr ⊢
    split at hr
    · rename_i hS
      subst hS
      cases hp : s.peers a.inner.sender with
      | none => rw [hp] at hr; cases hr; exact hA.sender.symm
      | some r0 => rw [hp] at hr; cases hr; exact hinv _ r0 hp
    · exact hinv _ _ hr
  · intro r hr
    exact hInj _ _ _ ((hinv _ _ hr).trans hA.sender)

end Pqsm
