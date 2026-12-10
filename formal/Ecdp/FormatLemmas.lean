/- Explicit characterizations of the codec-generated encoders / well-formedness. -/
import Ecdp.Node

namespace Ecdp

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

end Ecdp
