/- Explicit characterizations of the codec-generated encoders / well-formedness. -/
import Pqsm.Node

namespace Pqsm

theorem headerCodec_wf (sup : Suite → Bool) (h : OuterHeader) :
    (headerCodec sup).wf h ↔
      h.version = 1 ∧ h.flags = 0 ∧ sup h.suite = true ∧ h.bodyLength < 256 ^ 4 := by
  obtain ⟨v, t, s, f, l⟩ := h
  cases t <;> cases s <;>
    simp [headerCodec, Codec.iso, Codec.seq, Codec.uint, fixedByte, Codec.filter, enumCodec,
      MsgType.toByte, MsgType.ofByte, Suite.toByte, Suite.ofByte] <;>
    exact ⟨fun ⟨⟨_, h1⟩, h2, ⟨_, h3⟩, h4⟩ => ⟨h1, h3, h2, h4⟩,
      fun ⟨h1, h3, h2, h4⟩ => ⟨⟨by omega, h1⟩, h2, ⟨by omega, h3⟩, h4⟩⟩

theorem sealedBodyCodec_enc (s : Suite) (L : Nat) (b : SealedBody)
    (h : minSealedBodyLength s ≤ L) :
    (sealedBodyCodec s L).enc b =
      b.receiver ++ u8 b.prekeyKind ++ u32 b.prekeyId ++ b.enc ++ b.ciphertext := by
  simp [sealedBodyCodec, h, Codec.iso, Codec.seq, Codec.bytes, Codec.uint, u8, u32]

theorem sealedBodyCodec_wf (s : Suite) (L : Nat) (b : SealedBody)
    (h : minSealedBodyLength s ≤ L) :
    (sealedBodyCodec s L).wf b ↔ b.receiver.length = 32 ∧ b.prekeyKind < 256 ∧
      b.prekeyId < 256 ^ 4 ∧ b.enc.length = Nenc s ∧ b.ciphertext.length = L - 37 - Nenc s := by
  simp [sealedBodyCodec, h, Codec.iso, Codec.seq, Codec.bytes, Codec.uint]

theorem innerFieldsCodec_wf (s : Suite) (m : InnerMessage) :
    (innerFieldsCodec s).wf m ↔ m.contentType < 256 ∧ m.sender.length = 32 ∧
      m.senderIk.length = Nik s ∧ m.sequence < 256 ^ 8 ∧ m.contentLength < 256 ^ 4 ∧
      m.content.length = m.contentLength ∧ m.signature.length = Nsig s := by
  simp [innerFieldsCodec, Codec.iso, Codec.seq, Codec.bytes, Codec.uint]

theorem encodeInner_eq (s : Suite) (m : InnerMessage) :
    encodeInner s m = u8 m.contentType ++ m.sender ++ m.senderIk ++ u64 m.sequence
      ++ u32 m.contentLength ++ m.content ++ m.signature := by
  simp [encodeInner, innerFieldsCodec, Codec.iso, Codec.seq, Codec.bytes, Codec.uint, u8, u32, u64]

theorem encodeInner_length (s : Suite) (m : InnerMessage) :
    (encodeInner s m).length = 1 + m.sender.length + m.senderIk.length + 8 + 4
      + m.content.length + m.signature.length := by
  simp [encodeInner_eq, u8, u32, u64]; omega

theorem encodeHeader_eq (h : OuterHeader) :
    encodeHeader h = u8 h.version ++ u8 h.type.toByte ++ u8 h.suite.toByte ++ u8 h.flags
      ++ u32 h.bodyLength := by
  simp [encodeHeader, headerCodec, Codec.iso, Codec.seq, Codec.uint, fixedByte, Codec.filter,
    enumCodec, u8, u32]

/-- A successfully decoded Sealed Message starts with its 45-byte Envelope Header
    `OuterHeader || receiver || prekey_kind || prekey_id`, followed by `enc`. -/
theorem sealed_layout {sup : Suite → Bool} {M body : Bytes} {h : OuterHeader} {s : Suite}
    {sb : SealedBody}
    (hh : (headerCodec sup).dec M = some (h, body))
    (hmin : minSealedBodyLength s ≤ h.bodyLength)
    (hsb : Codec.decodeFull (sealedBodyCodec s h.bodyLength) body = some sb) :
    M.take 45 = encodeHeader h ++ sb.receiver ++ u8 sb.prekeyKind ++ u32 sb.prekeyId ∧
    (M.take 45).length = 45 ∧ sb.enc.length = Nenc s ∧
    M = M.take 45 ++ sb.enc ++ sb.ciphertext := by
  obtain ⟨-, hM⟩ := (headerCodec sup).sound _ _ _ hh
  obtain ⟨hw, hb⟩ := Codec.decodeFull_sound _ hsb
  rw [sealedBodyCodec_wf _ _ _ hmin] at hw
  rw [sealedBodyCodec_enc _ _ _ hmin] at hb
  rw [headerCodec_enc] at hM
  have hl : (encodeHeader h ++ sb.receiver ++ u8 sb.prekeyKind ++ u32 sb.prekeyId).length = 45 := by
    simp [u8, u32, hw.1]
  have hM' : M = (encodeHeader h ++ sb.receiver ++ u8 sb.prekeyKind ++ u32 sb.prekeyId)
      ++ (sb.enc ++ sb.ciphertext) := by
    rw [hM, ← hb]; simp
  have ht : M.take 45 = encodeHeader h ++ sb.receiver ++ u8 sb.prekeyKind ++ u32 sb.prekeyId := by
    rw [hM']; exact List.take_left' hl
  refine ⟨ht, by rw [ht, hl], hw.2.2.2.1, ?_⟩
  rw [ht, hM']; simp

/-! ## Revocation and Rotation -/

theorem revocationCodec_wf (s : Suite) (b : RevocationBody) :
    (revocationCodec s).wf b ↔ b.ik.length = Nik s ∧ b.signature.length = Nsig s := by
  simp [revocationCodec, Codec.iso, Codec.seq, Codec.bytes]

theorem revocationCodec_enc (s : Suite) (b : RevocationBody) :
    (revocationCodec s).enc b = b.ik ++ b.signature := by
  simp [revocationCodec, Codec.iso, Codec.seq, Codec.bytes]

/-- A Rotation body is well-formed for `body_length = L` exactly when `L` is at
    least `Nik + 33 + Nsig`, every signed field has its size, `new_suite` is a
    byte and `successor` is the rest of the body. -/
theorem rotationCodec_wf (s : Suite) (L : Nat) (b : RotationBody) :
    (rotationCodec s L).wf b ↔ b.ik.length = Nik s ∧ b.newSuite < 256 ∧
      b.newNodeId.length = 32 ∧ b.signature.length = Nsig s ∧
      b.successor.length = L - Nik s - 33 - Nsig s := by
  obtain ⟨ik, ns, nn, sg, sc⟩ := b
  simp [rotationCodec, Codec.iso, Codec.seq, Codec.bytes, Codec.uint]

theorem rotationCodec_enc (s : Suite) (L : Nat) (b : RotationBody) :
    (rotationCodec s L).enc b
      = b.ik ++ u8 b.newSuite ++ b.newNodeId ++ b.signature ++ b.successor := by
  simp [rotationCodec, Codec.iso, Codec.seq, Codec.bytes, Codec.uint, u8]

theorem successorCodec_wf (ns : Suite) (x : Successor) :
    (successorCodec ns).wf x ↔ x.newIk.length = Nik ns ∧ x.newSignature.length = Nsig ns := by
  simp [successorCodec, Codec.iso, Codec.seq, Codec.bytes]

theorem successorCodec_enc (ns : Suite) (x : Successor) :
    (successorCodec ns).enc x = x.newIk ++ x.newSignature := by
  simp [successorCodec, Codec.iso, Codec.seq, Codec.bytes]

/-- Well-formedness of a message for a receiver that supports `sup`: it is
    well-formed for a receiver that supports every suite, and its `suite` is
    supported. Nothing else depends on the supported suites. -/
theorem wfMessage_iff (sup : Suite → Bool) (m : PqsmMessage) :
    WfMessage sup m ↔ WfMessage (fun _ => true) m ∧ sup m.header.suite = true := by
  obtain ⟨h, b⟩ := m
  simp only [WfMessage, messageCodec, Codec.iso, Codec.seq, Codec.exact, headerCodec_wf,
    and_true]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2, trivial, h4⟩, h5⟩, h3⟩
  · rintro ⟨⟨⟨h1, h2, -, h4⟩, h5⟩, h3⟩
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩

/-- Decoding for a receiver that supports `sup`, in terms of decoding for a
    receiver that supports every suite. -/
theorem decodeMessage_iff (sup : Suite → Bool) (M : Bytes) (m : PqsmMessage) :
    decodeMessage sup M = some m ↔ decodeMessage (fun _ => true) M = some m ∧
      sup m.header.suite = true := by
  constructor
  · intro h
    obtain ⟨hw, he⟩ := Codec.decodeFull_sound _ h
    rw [messageCodec_enc] at he
    obtain ⟨hw1, hw2⟩ := (wfMessage_iff sup m).mp hw
    refine ⟨?_, hw2⟩
    rw [← he, ← messageCodec_enc (fun _ => true)]
    exact Codec.decodeFull_enc _ _ hw1
  · rintro ⟨h, h2⟩
    obtain ⟨hw, he⟩ := Codec.decodeFull_sound _ h
    rw [messageCodec_enc] at he
    rw [← he, ← messageCodec_enc sup]
    exact Codec.decodeFull_enc _ _ ((wfMessage_iff sup m).mpr ⟨hw, h2⟩)

/-- A decoded message starts with its Outer Header, which any receiver that
    supports its `suite` decodes, followed by exactly `body_length` bytes. -/
theorem decodeMessage_header {sup sup' : Suite → Bool} {M : Bytes} {m : PqsmMessage}
    (h : decodeMessage sup M = some m) (hs : sup' m.header.suite = true) :
    ∃ body, (headerCodec sup').dec M = some (m.header, body) ∧
      body.length = m.header.bodyLength ∧ 8 ≤ M.length := by
  obtain ⟨hw, he⟩ := Codec.decodeFull_sound _ h
  rw [messageCodec_enc] at he
  simp only [messageCodec, Codec.iso, Codec.seq, Codec.exact] at hw
  obtain ⟨⟨hh, -, hl⟩, -⟩ := hw
  rw [headerCodec_wf] at hh
  have hh' : (headerCodec sup').wf m.header := by
    rw [headerCodec_wf]; exact ⟨hh.1, hh.2.1, hs, hh.2.2.2⟩
  have hM : M = encodeHeader m.header
      ++ (bodyCodec m.header.type m.header.suite m.header.bodyLength).enc m.body := by
    rw [← he]; rfl
  refine ⟨_, ?_, hl, ?_⟩
  · rw [hM, ← headerCodec_enc sup']
    exact (headerCodec sup').roundtrip _ _ hh'
  · rw [hM, List.length_append, encodeHeader_length]; omega

/-- The body of a decoded message is of the type named in its Outer Header. -/
theorem decodeMessage_type {sup : Suite → Bool} {M : Bytes} {m : PqsmMessage}
    (h : decodeMessage sup M = some m) : m.header.type = m.body.msgType := by
  obtain ⟨hw, -⟩ := Codec.decodeFull_sound _ h
  simp only [messageCodec, Codec.iso, Codec.seq, Codec.exact] at hw
  obtain ⟨⟨-, hb, -⟩, -⟩ := hw
  cases ht : m.header.type <;> rw [ht] at hb <;> simp only [bodyCodec, Codec.iso] at hb <;>
    rw [← hb.2] <;> rfl

/-- The header that a receiver decodes from a byte string does not depend on
    its set of supported suites. -/
theorem headerCodec_dec_unique {sup sup' : Suite → Bool} {M : Bytes} {h h' : OuterHeader}
    {b b' : Bytes} (h1 : (headerCodec sup).dec M = some (h, b))
    (h2 : (headerCodec sup').dec M = some (h', b')) : h = h' ∧ b = b' := by
  obtain ⟨w1, e1⟩ := (headerCodec sup).sound _ _ _ h1
  rw [headerCodec_wf] at w1
  have w1' : (headerCodec sup').wf h := by
    rw [headerCodec_wf]
    obtain ⟨w2, e2⟩ := (headerCodec sup').sound _ _ _ h2
    rw [headerCodec_wf] at w2
    refine ⟨w1.1, w1.2.1, ?_, w1.2.2.2⟩
    -- the suite byte is the same in both encodings
    rw [headerCodec_enc] at e1 e2
    rw [e1, encodeHeader_eq, encodeHeader_eq] at e2
    have hl : ∀ x y : OuterHeader, (u8 x.version ++ u8 x.type.toByte).length
        = (u8 y.version ++ u8 y.type.toByte).length := by intro x y; simp [u8]
    simp only [List.append_assoc] at e2
    have e3 := (List.append_inj (List.append_inj e2 (by simp [u8])).2 (by simp [u8])).2
    have e4 := (List.append_inj e3 (by simp [u8])).1
    have e5 : h.suite = h'.suite := by
      have := congrArg decodeBE e4
      simp only [u8, decodeBE_encodeBE] at this
      revert this
      cases h.suite <;> cases h'.suite <;> simp [Suite.toByte]
    rw [e5]; exact w2.2.2.1
  have := (headerCodec sup').roundtrip h b w1'
  rw [headerCodec_enc] at this
  rw [headerCodec_enc] at e1
  rw [← e1, h2] at this
  simpa using this.symm

end Pqsm
