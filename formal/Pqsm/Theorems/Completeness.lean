/-
  T4: completeness of honest sending/receiving (uses `Crypto.Correct` only),
  using the step-7 constant 45 of the spec.
-/
import Pqsm.FormatLemmas
import Pqsm.Theorems.StateProps

namespace Pqsm

theorem contentLengthOk_ge {ct cl : Nat} (h : contentLengthOk ct cl = true) : 6 ≤ cl := by
  unfold contentLengthOk at h
  split at h
  · simp at h; omega
  · split at h
    · simp at h; omega
    · split at h
      · simp at h; omega
      · split at h
        · simp at h; omega
        · split at h
          · simpa using h
          · cases h

theorem contentTypeValid_lt {ct : Nat} (h : contentTypeValid ct = true) : ct < 256 := by
  simp [contentTypeValid] at h; omega

/-- Hypotheses of the completeness theorem: an honest sender `snd` and a
    receiver `rcv` holding prekey `p`. -/
structure HonestSetup (C : Crypto) (snd rcv : State) (p : Prekey) (ctype : Nat)
    (content : Bytes) : Prop where
  suite : snd.suite = rcv.suite
  /-- the sender's identity key pair was generated honestly -/
  ik_gen : ∃ r, snd.ikSk = (C.sigKeyGen snd.suite r).1 ∧ snd.ikPk = (C.sigKeyGen snd.suite r).2
  /-- the receiver's prekey pair was generated honestly -/
  pre_gen : ∃ r, p.sk = (C.kemKeyGen rcv.suite r).1 ∧ p.pk = (C.kemKeyGen rcv.suite r).2
  /-- the receiver holds the prekey (either kind) -/
  held : findPrekey rcv.prekeys p.kind p.prekeyId = some p
  kind_lt : p.kind < 256
  id_lt : p.prekeyId < 256 ^ 4
  ct_valid : contentTypeValid ctype = true
  cl_ok : contentLengthOk ctype content.length = true
  /-- a Relay List carries a valid RelayList (true for every other type) -/
  rl_ok : relayListContentOk ctype content = true
  ack_ok : ctype = 2 → (content.getD 40 0).toNat ≤ 2
  seq_lt : snd.sequence + 1 < 256 ^ 8
  /-- the sender is unknown to the receiver, or its sequence is fresh -/
  fresh : ∀ r, rcv.peers (snd.ownId C) = some r → r.lastSequence < snd.sequence + 1
  not_zero : snd.ownId C ≠ zeroId
  not_self : snd.ownId C ≠ rcv.ownId C
  len_lt : sealedBodyLengthFor snd.suite content.length < 256 ^ 4
  /-- the receiver has not recorded the sender as retired, or the message is
      a Retirement Notice that carries a Retirement message for the sender
      (step 10) -/
  not_retired : rcv.retired (snd.ownId C) = none ∨
    (ctype = 4 ∧ retirementSubject C rcv.supports content = some (snd.ownId C))
  /-- the content of a Retirement Notice is a Retirement message that the
      receiver accepts in its current state (step 11) -/
  notice_ok : ctype = 4 → (checkRetirement C rcv (some (snd.ownId C)) content).isSome = true

/-- The accepted record that the honest message produces. -/
def honestAccepted (C : Crypto) (snd rcv : State) (p : Prekey) (ctype : Nat)
    (content rand : Bytes) : Accepted :=
  let s := snd.suite
  let rid := rcv.ownId C
  let eh := envelopeHeaderFor s content.length rid p.kind p.prekeyId
  let ec := C.setupBaseS s p.pk (sealedInfo s rid p.kind p.prekeyId) rand
  let m := signedInner C snd eh ec.1 ctype content
  let ct := C.ctxSeal s ec.2 eh (encodeInner s m)
  { header := ⟨0x01, .sealed, s, 0x00, sealedBodyLengthFor s content.length⟩
    bodyBytes := rid ++ u8 p.kind ++ u32 p.prekeyId ++ ec.1 ++ ct
    body := ⟨rid, p.kind, p.prekeyId, ec.1, ct⟩
    envelopeHeader := eh
    prekey := p
    plaintext := encodeInner s m
    inner := m
    retirement := if ctype = 4 then checkRetirement C rcv (some (snd.ownId C)) content else none }

/-- Steps 1–6 and 8–11 succeed on an honest message; the step-7 result is taken
    as a hypothesis (`h7`), proved below. -/
theorem honest_accepts (C : Crypto) (hC : C.Correct) {snd rcv : State} {p : Prekey}
    {ctype : Nat} {content : Bytes} (rand : Bytes) (rl : RateLimit) (now : Nat)
    (H : HonestSetup C snd rcv p ctype content)
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now = false)
    (h7 : parseInner rcv.suite (honestAccepted C snd rcv p ctype content rand).plaintext
      = some (honestAccepted C snd rcv p ctype content rand).inner) :
    Accepts C rl now rcv (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk ctype content rand).2
      (honestAccepted C snd rcv p ctype content rand) := by
  obtain ⟨hsuite, ⟨ikr, hikSk, hikPk⟩, ⟨pkr, hpSk, hpPk⟩, hheld, hkind, hid, hct, hcl, -, hack, hseq,
    hfresh, hnz, hne, hL, hnr, hnot⟩ := H
  have hcl32 := contentLengthOk_ge hcl
  simp only [buildSealed, honestAccepted] at h7 ⊢
  rw [hsuite] at h7 ⊢
  generalize hrid : rcv.ownId C = rid at *
  generalize hec : C.setupBaseS rcv.suite p.pk (sealedInfo rcv.suite rid p.kind p.prekeyId) rand = ec at *
  generalize heh : envelopeHeaderFor rcv.suite content.length rid p.kind p.prekeyId = eh at *
  generalize hm : signedInner C snd eh ec.1 ctype content = m at *
  generalize hct' : C.ctxSeal rcv.suite ec.2 eh (encodeInner rcv.suite m) = ct at *
  -- lengths
  have hridl : rid.length = 32 := by rw [← hrid]; exact hC.sha256_length _
  have hencl : ec.1.length = Nenc rcv.suite := by rw [← hec]; exact hC.enc_length _ _ _ _
  have hsndid : (snd.ownId C).length = 32 := hC.sha256_length _
  have hikl : snd.ikPk.length = Nik rcv.suite := by rw [hikPk, ← hsuite]; exact hC.ik_length _ _
  have hsigl : m.signature.length = Nsig rcv.suite := by
    rw [← hm]; simp only [signedInner]; rw [hikSk, ← hsuite]; exact hC.sig_length _ _ _
  have hmf : m.sender = snd.ownId C ∧ m.senderIk = snd.ikPk ∧ m.contentType = ctype ∧
      m.sequence = snd.sequence + 1 ∧ m.contentLength = content.length ∧ m.content = content := by
    rw [← hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinl : (encodeInner rcv.suite m).length
      = 1 + 32 + Nik rcv.suite + 8 + 4 + content.length + Nsig rcv.suite := by
    rw [encodeInner_length, hmf.1, hsndid, hmf.2.1, hikl, hmf.2.2.2.2.2, hsigl]
  have hctl : ct.length
      = 1 + 32 + Nik rcv.suite + 8 + 4 + content.length + Nsig rcv.suite + Nt rcv.suite := by
    rw [← hct', hC.seal_length, hinl]
  have hehd : eh = encodeHeader ⟨1, .sealed, rcv.suite, 0, sealedBodyLengthFor rcv.suite content.length⟩
      ++ rid ++ u8 p.kind ++ u32 p.prekeyId := by rw [← heh]; rfl
  have hehl : eh.length = 45 := by rw [hehd]; simp [u8, u32, hridl]
  have hM : eh ++ ec.1 ++ ct
      = encodeHeader ⟨1, .sealed, rcv.suite, 0, sealedBodyLengthFor rcv.suite content.length⟩
        ++ (rid ++ u8 p.kind ++ u32 p.prekeyId ++ ec.1 ++ ct) := by rw [hehd]; simp
  have hmin : minSealedBodyLength rcv.suite ≤ sealedBodyLengthFor rcv.suite content.length := by
    simp only [minSealedBodyLength, sealedBodyLengthFor]; omega
  refine ⟨?g_len, ?g_hdr, ?g_blen, rfl, hmin, ?g_sb, hrid.symm, hheld, ?g_eh, ?g_pt, h7, ?g_snd, ?g_nz, ?g_ns, ?g_sig,
    ?g_nr, ?g_fresh, ?g_ack, ?g_notice, ?g_rate⟩
  case g_len => simp [hehl]; omega
  case g_hdr =>
    rw [hM, ← headerCodec_enc (· == rcv.suite)]
    apply Codec.roundtrip
    rw [headerCodec_wf]; exact ⟨rfl, rfl, by simp, by rw [← hsuite]; exact hL⟩
  case g_blen =>
    simp only [List.length_append, hridl, u8, u32, encodeBE_length, hencl, hctl,
      sealedBodyLengthFor]; omega
  case g_sb =>
    have := Codec.decodeFull_enc (sealedBodyCodec rcv.suite (sealedBodyLengthFor rcv.suite content.length))
      ⟨rid, p.kind, p.prekeyId, ec.1, ct⟩
      ((sealedBodyCodec_wf _ _ _ hmin).mpr ⟨hridl, hkind, hid, hencl, by
        simp only [hctl, sealedBodyLengthFor]; omega⟩)
    rw [sealedBodyCodec_enc _ _ _ hmin] at this
    exact this
  case g_eh => simp only; rw [List.append_assoc, List.take_left' hehl]
  case g_pt =>
    simp only
    rw [← hct', ← hec, hpSk, hpPk]
    exact hC.open_seal _ _ _ _ _ _
  case g_snd => simp only; rw [hmf.1, hmf.2.1, ← hsuite]; rfl
  case g_nz => simp only; rw [hmf.1]; exact hnz
  case g_ns => simp only; rw [hmf.1]; rw [hrid]; exact hne
  case g_sig =>
    simp only
    have e : messageSignedData eh ec.1 m
        = messageSignedData eh ec.1 (unsignedInner C snd ctype content) := by
      rw [← hm]; rfl
    have es : m.signature
        = C.sign snd.suite snd.ikSk (messageSignedData eh ec.1 (unsignedInner C snd ctype content)) := by
      rw [← hm]; rfl
    rw [e, es, hmf.2.1, hikSk, hikPk, ← hsuite]
    exact hC.verify_sign _ _ _
  case g_nr =>
    simp only
    rcases hnr with hnr | ⟨h4, hsub⟩
    · left; rw [hmf.1]; exact hnr
    · right
      simp [noticeForSender, hmf.1, hmf.2.2.1, hmf.2.2.2.2.2, h4, hsub]
  case g_notice =>
    simp only [noticeCheck, hmf.1, hmf.2.2.1, hmf.2.2.2.2.2]
    by_cases h4 : ctype = 4
    · have := hnot h4
      cases hc : checkRetirement C rcv (some (snd.ownId C)) content with
      | none => rw [hc] at this; cases this
      | some r => simp [h4]
    · simp [h4]
  case g_fresh =>
    simp only [seqFresh, hmf.1, hmf.2.2.2.1]
    cases hp : rcv.peers (snd.ownId C) with
    | none => rfl
    | some r => simpa using hfresh r hp
  case g_ack =>
    simp only [ackStatusOk, hmf.2.2.1, hmf.2.2.2.2.2]
    by_cases h2 : ctype = 2
    · have := hack h2; simp only [h2, bne_self_eq_false, Bool.false_or, decide_eq_true_eq]; exact this
    · simp [h2]
  case g_rate =>
    simp only [hmf.1]
    rcases hrate with h | h <;> simp [h]

theorem parseInner_encode_some (S : Suite) (m : InnerMessage)
    (hw : (innerFieldsCodec S).wf m) (h1 : contentTypeValid m.contentType = true)
    (h2 : (encodeInner S m).length = innerFixed + Nik S + m.contentLength + Nsig S)
    (h3 : contentLengthOk m.contentType m.contentLength = true)
    (h4 : relayListContentOk m.contentType m.content = true) :
    parseInner S (encodeInner S m) = some m := by
  have hd := (innerFieldsCodec S).roundtrip m [] hw
  simp only [List.append_nil] at hd
  have h0 : innerFixed + Nik S + Nsig S ≤ (encodeInner S m).length := by rw [h2]; omega
  unfold parseInner
  rw [show (innerFieldsCodec S).enc m = encodeInner S m from rfl] at hd
  simp only [bind, check, h0, decide_true, ↓reduceIte, Option.bind_some, hd]
  simp [h1, h2, h3, h4]

/-- Facts about the honest inner message. -/
theorem honest_inner (C : Crypto) (hC : C.Correct) {snd rcv : State} {p : Prekey}
    {ctype : Nat} {content : Bytes} (rand : Bytes)
    (H : HonestSetup C snd rcv p ctype content) :
    let a := honestAccepted C snd rcv p ctype content rand
    a.plaintext = encodeInner rcv.suite a.inner ∧ (innerFieldsCodec rcv.suite).wf a.inner ∧
    a.inner.sender = snd.ownId C ∧ a.inner.contentType = ctype ∧ a.inner.content = content ∧
    a.inner.contentLength = content.length := by
  obtain ⟨hsuite, ⟨ikr, hikSk, hikPk⟩, -, -, -, -, hct, hcl, -, -, hseq, -, -, -, hL, -, -⟩ := H
  intro a
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [a, honestAccepted]; rw [hsuite]
  · rw [innerFieldsCodec_wf]
    simp only [a, honestAccepted, signedInner, unsignedInner]
    refine ⟨contentTypeValid_lt hct, hC.sha256_length _, ?_, hseq, ?_, trivial, ?_⟩
    · rw [hikPk, ← hsuite]; exact hC.ik_length _ _
    · simp only [sealedBodyLengthFor] at hL; omega
    · rw [hikSk, ← hsuite]; exact hC.sig_length _ _ _

/-- The honest plaintext passes step 7. -/
theorem honest_step7 (C : Crypto) (hC : C.Correct) {snd rcv : State} {p : Prekey}
    {ctype : Nat} {content : Bytes} (rand : Bytes)
    (H : HonestSetup C snd rcv p ctype content) :
    parseInner rcv.suite (honestAccepted C snd rcv p ctype content rand).plaintext
      = some (honestAccepted C snd rcv p ctype content rand).inner := by
  obtain ⟨hpt, hw, -, hct, hcc, hcl⟩ := honest_inner C hC rand H
  have hw' := hw
  rw [innerFieldsCodec_wf] at hw'
  rw [hpt]
  refine parseInner_encode_some _ _ hw (by rw [hct]; exact H.ct_valid) ?_
    (by rw [hct, hcl]; exact H.cl_ok) (by rw [hct, hcc]; exact H.rl_ok)
  rw [encodeInner_length, hw'.2.1, hw'.2.2.1, hw'.2.2.2.2.2.1, hw'.2.2.2.2.2.2, innerFixed]
  omega

/-- T4 (completeness), Sealed branch in detail: the receiver accepts exactly the
    honest record (prekey kind/id, inner message, and for a Retirement Notice
    the effect of the carried message) and moves to `acceptState`. -/
theorem T4_completeness_detailed (C : Crypto) (hC : C.Correct) {snd rcv : State} {p : Prekey}
    {ctype : Nat} {content : Bytes} (rand : Bytes) (rl : RateLimit) (now : Nat)
    (H : HonestSetup C snd rcv p ctype content)
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now = false) :
    receiveSealedDetailed C rl now rcv
        (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk ctype content rand).2
      = some (acceptState C now rcv (honestAccepted C snd rcv p ctype content rand).body
          (honestAccepted C snd rcv p ctype content rand).inner
          (honestAccepted C snd rcv p ctype content rand).retirement,
        honestAccepted C snd rcv p ctype content rand) :=
  receive_iff.mpr ⟨honest_accepts C hC rand rl now H hrate (honest_step7 C hC rand H), rfl⟩

/-- T4 (completeness). For an honest sender that the receiver has not recorded
    as retired, and a receiver holding the prekey (kind 0x01 or 0x02) for which
    the sender is unknown or its new sequence exceeds `last_sequence`, the
    honestly built Sealed Message of any content type is accepted by `receive`
    (at any time) and delivers exactly the sender's NodeID, the content type and
    the content, provided the sender is already known or the receiver's limit on
    new peer records (`rl`) is not exceeded and, for a Retirement Notice,
    provided its content is a Retirement message that the receiver accepts in
    its current state. Hypotheses: `Crypto.Correct` only. -/
theorem T4_completeness (C : Crypto) (hC : C.Correct) {snd rcv : State} {p : Prekey}
    {ctype : Nat} {content : Bytes} (rand : Bytes) (rl : RateLimit) (now : Nat)
    (H : HonestSetup C snd rcv p ctype content)
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now = false) :
    ∃ rcv', receive C rl now rcv
        (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk ctype content rand).2
      = some (rcv', .delivered ⟨snd.ownId C, ctype, content⟩) := by
  obtain ⟨-, -, hsnd, hct, hc, -⟩ := honest_inner C hC rand H
  refine ⟨acceptState C now rcv (honestAccepted C snd rcv p ctype content rand).body
      (honestAccepted C snd rcv p ctype content rand).inner
      (honestAccepted C snd rcv p ctype content rand).retirement, ?_⟩
  unfold receive
  rw [receiveDetailed_sealed_iff.mpr (T4_completeness_detailed C hC rand rl now H hrate)]
  simp only [Option.map_some, Event.outcome, Accepted.delivery, hsnd, hct, hc]

end Pqsm
