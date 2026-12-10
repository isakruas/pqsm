/-
  Suites, sizes and the wire format (spec sections "Cipher Suites",
  "Prekey Records", "Message Format").
-/
import Ecdp.Codec

set_option linter.unusedVariables false

namespace Ecdp

/-! ## Suites and sizes (spec "Cipher Suites", size table) -/

inductive Suite | s01 | s02 | s03 | s04
  deriving DecidableEq, Repr, Inhabited

def Suite.toByte : Suite → Nat
  | .s01 => 0x01 | .s02 => 0x02 | .s03 => 0x03 | .s04 => 0x04

def Suite.ofByte : Nat → Option Suite
  | 0x01 => some .s01 | 0x02 => some .s02 | 0x03 => some .s03 | 0x04 => some .s04
  | _ => none

theorem Suite.ofByte_toByte (s : Suite) : Suite.ofByte s.toByte = some s := by
  cases s <;> rfl

theorem Suite.toByte_of_ofByte {n : Nat} {s : Suite} (h : Suite.ofByte n = some s) :
    s.toByte = n := by
  unfold Suite.ofByte at h
  split at h <;> first | (cases h; rfl) | cases h

/-- The sizes of the size table: `Nik`, `Nsig`, `Npk`, `Nenc`, `Nt`. -/
structure Sizes where
  nik : Nat
  nsig : Nat
  npk : Nat
  nenc : Nat
  nt : Nat
  deriving Repr, DecidableEq

def Suite.sizes : Suite → Sizes
  | .s01 => ⟨32, 64, 1216, 1120, 16⟩
  | .s02 => ⟨1984, 3373, 1216, 1120, 16⟩
  | .s03 => ⟨32, 64, 1249, 1153, 16⟩
  | .s04 => ⟨2624, 4691, 1665, 1665, 16⟩

abbrev Nik (s : Suite) : Nat := s.sizes.nik
abbrev Nsig (s : Suite) : Nat := s.sizes.nsig
abbrev Npk (s : Suite) : Nat := s.sizes.npk
abbrev Nenc (s : Suite) : Nat := s.sizes.nenc
abbrev Nt (s : Suite) : Nat := s.sizes.nt

/-! ## Message types and content types -/

inductive MsgType | sealed | publish | fetch | bundle
  deriving DecidableEq, Repr, Inhabited

def MsgType.toByte : MsgType → Nat
  | .sealed => 0x01 | .publish => 0x02 | .fetch => 0x03 | .bundle => 0x04

def MsgType.ofByte : Nat → Option MsgType
  | 0x01 => some .sealed | 0x02 => some .publish | 0x03 => some .fetch
  | 0x04 => some .bundle | _ => none

theorem MsgType.toByte_of_ofByte {n : Nat} {t : MsgType} (h : MsgType.ofByte n = some t) :
    t.toByte = n := by
  unfold MsgType.ofByte at h
  split at h <;> first | (cases h; rfl) | cases h

/-- Content types: Data, Acknowledgment, Data Request. -/
def ctData : Nat := 0x01
def ctAck : Nat := 0x02
def ctRequest : Nat := 0x03

def contentTypeValid (ct : Nat) : Bool := ct == 1 || ct == 2 || ct == 3

/-- The `content_length` constraint of each content type (spec "Inner Message"). -/
def contentLengthOk (ct cl : Nat) : Bool :=
  if ct = 1 then decide (32 ≤ cl)
  else if ct = 2 then cl == 41
  else if ct = 3 then cl == 32
  else false

/-! ## Structures -/

structure OuterHeader where
  version : Nat
  type : MsgType
  suite : Suite
  flags : Nat
  bodyLength : Nat
  deriving DecidableEq, Repr, Inhabited

structure SealedBody where
  receiver : Bytes
  prekeyKind : Nat
  prekeyId : Nat
  enc : Bytes
  ciphertext : Bytes
  deriving DecidableEq, Repr, Inhabited

structure InnerMessage where
  contentType : Nat
  sender : Bytes
  senderIk : Bytes
  sequence : Nat
  contentLength : Nat
  content : Bytes
  signature : Bytes
  deriving DecidableEq, Repr, Inhabited

inductive Content
  | data (dataId : Bytes) (payload : Bytes)
  | ack (ackedSequence : Nat) (messageHash : Bytes) (status : Nat)
  | request (dataId : Bytes)
  deriving DecidableEq, Repr, Inhabited

structure PrekeyRecord where
  kind : Nat
  prekeyId : Nat
  notAfter : Nat
  prekeyPk : Bytes
  signature : Bytes
  deriving DecidableEq, Repr, Inhabited

structure PublishBody where
  ik : Bytes
  signedPrekey : PrekeyRecord
  count : Nat
  oneTimePrekeys : List PrekeyRecord
  deriving DecidableEq, Repr, Inhabited

structure FetchBody where
  nodeId : Bytes
  deriving DecidableEq, Repr, Inhabited

structure BundleBody where
  ik : Bytes
  signedPrekey : PrekeyRecord
  hasOneTimePrekey : Nat
  oneTimePrekey : Option PrekeyRecord
  deriving DecidableEq, Repr, Inhabited

inductive Body
  | sealed (b : SealedBody)
  | publish (b : PublishBody)
  | fetch (b : FetchBody)
  | bundle (b : BundleBody)
  deriving DecidableEq, Repr, Inhabited

structure EcdpMessage where
  header : OuterHeader
  body : Body
  deriving DecidableEq, Repr, Inhabited

/-! ## Codecs -/

open Codec

/-- A one-byte enumeration, restricted to the values accepted by `ok`. -/
def enumCodec {β : Type} [Inhabited β] (toB : β → Nat) (ofB : Nat → Option β)
    (hof : ∀ n t, ofB n = some t → toB t = n) (ok : β → Bool) : Codec β :=
  iso (filter (uint 1) (fun n => match ofB n with | some t => ok t | none => false))
    (fun n => (ofB n).getD default) toB
    (by
      intro n ⟨_, h⟩
      simp only at h
      split at h
      · rename_i t ht; simp [ht, hof n t ht]
      · cases h)

/-- A one-byte field that must equal `v`. -/
def fixedByte (v : Nat) : Codec Nat := filter (uint 1) (fun n => n == v)

/-- Outer Header (8 bytes). `supported` is the receiver's set of supported suites.
    Decoding fails exactly when `version` ≠ 0x01, `type` is not in the type
    table, `suite` is not supported, or `flags` ≠ 0x00. -/
def headerCodec (supported : Suite → Bool) : Codec OuterHeader :=
  iso (seq (fixedByte 0x01) fun _ =>
       seq (enumCodec MsgType.toByte MsgType.ofByte
              (fun _ _ h => MsgType.toByte_of_ofByte h) (fun _ => true)) fun _ =>
       seq (enumCodec Suite.toByte Suite.ofByte
              (fun _ _ h => Suite.toByte_of_ofByte h) supported) fun _ =>
       seq (fixedByte 0x00) fun _ =>
       uint 4)
    (fun ⟨v, t, s, f, l⟩ => ⟨v, t, s, f, l⟩)
    (fun h => (h.version, h.type, h.suite, h.flags, h.bodyLength))
    (by intro ⟨v, t, s, f, l⟩ _; rfl)

/-- `37 + Nenc + Nt + 45 + Nik + Nsig`, the minimum `body_length` of a Sealed
    Message, verbatim from the spec ("Sealed Message", step 3). -/
def minSealedBodyLength (s : Suite) : Nat := 37 + Nenc s + Nt s + 45 + Nik s + Nsig s

/-- SealedBody for suite `s` and `body_length = L`. -/
def sealedBodyCodec (s : Suite) (L : Nat) : Codec SealedBody :=
  if minSealedBodyLength s ≤ L then
    iso (seq (bytes 32) fun _ =>
         seq (uint 1) fun _ =>
         seq (uint 4) fun _ =>
         seq (bytes (Nenc s)) fun _ =>
         bytes (L - 37 - Nenc s))
      (fun ⟨r, k, i, e, c⟩ => ⟨r, k, i, e, c⟩)
      (fun b => (b.receiver, b.prekeyKind, b.prekeyId, b.enc, b.ciphertext))
      (by intro ⟨r, k, i, e, c⟩ _; rfl)
  else fail

/-- The fields of an Inner Message, without the content-type constraints. -/
def innerFieldsCodec (s : Suite) : Codec InnerMessage :=
  iso (seq (uint 1) fun _ =>
       seq (bytes 32) fun _ =>
       seq (bytes (Nik s)) fun _ =>
       seq (uint 8) fun _ =>
       seq (uint 4) fun cl =>
       seq (bytes cl) fun _ =>
       bytes (Nsig s))
    (fun ⟨ct, snd, ik, sq, cl, c, sg⟩ => ⟨ct, snd, ik, sq, cl, c, sg⟩)
    (fun m => (m.contentType, m.sender, m.senderIk, m.sequence, m.contentLength,
               m.content, m.signature))
    (by intro ⟨ct, snd, ik, sq, cl, c, sg⟩ _; rfl)

/-- An Inner Message satisfying the per-content-type constraints of the spec. -/
def innerCodec (s : Suite) : Codec InnerMessage :=
  filter (innerFieldsCodec s)
    (fun m => contentTypeValid m.contentType && contentLengthOk m.contentType m.contentLength)

/-- Content of the given type and length. -/
def contentCodec (ct cl : Nat) : Codec Content :=
  if ct = 1 ∧ 32 ≤ cl then
    iso (seq (bytes 32) fun _ => bytes (cl - 32))
      (fun ⟨d, p⟩ => .data d p)
      (fun | .data d p => (d, p) | _ => default)
      (by intro _ _; rfl)
  else if ct = 2 ∧ cl = 41 then
    iso (seq (uint 8) fun _ => seq (bytes 32) fun _ => uint 1)
      (fun ⟨a, h, st⟩ => .ack a h st)
      (fun | .ack a h st => (a, h, st) | _ => default)
      (by intro _ _; rfl)
  else if ct = 3 ∧ cl = 32 then
    iso (bytes 32) (fun d => .request d) (fun | .request d => d | _ => default)
      (by intro _ _; rfl)
  else fail

/-- Prekey Record (any kind byte; validity is checked separately). -/
def recordCodec (s : Suite) : Codec PrekeyRecord :=
  iso (seq (uint 1) fun _ =>
       seq (uint 4) fun _ =>
       seq (uint 8) fun _ =>
       seq (bytes (Npk s)) fun _ =>
       bytes (Nsig s))
    (fun ⟨k, i, n, p, sg⟩ => ⟨k, i, n, p, sg⟩)
    (fun r => (r.kind, r.prekeyId, r.notAfter, r.prekeyPk, r.signature))
    (by intro ⟨k, i, n, p, sg⟩ _; rfl)

def recordKindCodec (s : Suite) (kind : Nat) : Codec PrekeyRecord :=
  filter (recordCodec s) (fun r => r.kind == kind)

def publishCodec (s : Suite) : Codec PublishBody :=
  iso (seq (bytes (Nik s)) fun _ =>
       seq (recordKindCodec s 0x01) fun _ =>
       seq (uint 2) fun n =>
       list (recordKindCodec s 0x02) n)
    (fun ⟨ik, sp, n, l⟩ => ⟨ik, sp, n, l⟩)
    (fun p => (p.ik, p.signedPrekey, p.count, p.oneTimePrekeys))
    (by intro ⟨ik, sp, n, l⟩ _; rfl)

def fetchCodec : Codec FetchBody :=
  iso (bytes 32) (fun n => ⟨n⟩) (fun f => f.nodeId) (by intro _ _; rfl)

def optRecordCodec (s : Suite) (has : Nat) : Codec (Option PrekeyRecord) :=
  if has = 1 then
    iso (recordKindCodec s 0x02) some (fun o => o.getD default) (by intro _ _; rfl)
  else const none

def bundleCodec (s : Suite) : Codec BundleBody :=
  iso (seq (bytes (Nik s)) fun _ =>
       seq (recordKindCodec s 0x01) fun _ =>
       seq (filter (uint 1) (fun h => h ≤ 1)) fun h =>
       optRecordCodec s h)
    (fun ⟨ik, sp, h, o⟩ => ⟨ik, sp, h, o⟩)
    (fun b => (b.ik, b.signedPrekey, b.hasOneTimePrekey, b.oneTimePrekey))
    (by intro ⟨ik, sp, h, o⟩ _; rfl)

def bodyCodec (t : MsgType) (s : Suite) (L : Nat) : Codec Body :=
  match t with
  | .sealed => iso (sealedBodyCodec s L) .sealed
      (fun | .sealed b => b | _ => default) (by intro _ _; rfl)
  | .publish => iso (publishCodec s) .publish
      (fun | .publish b => b | _ => default) (by intro _ _; rfl)
  | .fetch => iso fetchCodec .fetch
      (fun | .fetch b => b | _ => default) (by intro _ _; rfl)
  | .bundle => iso (bundleCodec s) .bundle
      (fun | .bundle b => b | _ => default) (by intro _ _; rfl)

/-- A complete ECDP message: Outer Header, then a body of exactly `body_length`
    bytes, parsed according to `type` and `suite`. -/
def messageCodec (supported : Suite → Bool) : Codec EcdpMessage :=
  iso (seq (headerCodec supported) fun h =>
        exact h.bodyLength (bodyCodec h.type h.suite h.bodyLength))
    (fun ⟨h, b⟩ => ⟨h, b⟩) (fun m => (m.header, m.body)) (by intro _ _; rfl)

/-! ## Encoders / decoders -/

def encodeHeader (h : OuterHeader) : Bytes := (headerCodec (fun _ => true)).enc h
def encodeMessage (m : EcdpMessage) : Bytes := (messageCodec (fun _ => true)).enc m
def encodeInner (s : Suite) (m : InnerMessage) : Bytes := (innerFieldsCodec s).enc m
def encodeRecord (s : Suite) (r : PrekeyRecord) : Bytes := (recordCodec s).enc r

/-- Decoding with all checks of the spec: outer header validity, exact total
    length `8 + body_length`, per-type lengths and constraints, no trailing bytes. -/
def decodeMessage (supported : Suite → Bool) (b : Bytes) : Option EcdpMessage :=
  decodeFull (messageCodec supported) b
def decodeInner (s : Suite) (b : Bytes) : Option InnerMessage := decodeFull (innerCodec s) b
def decodeRecord (s : Suite) (b : Bytes) : Option PrekeyRecord := decodeFull (recordCodec s) b
def decodeContent (ct : Nat) (b : Bytes) : Option Content :=
  decodeFull (contentCodec ct b.length) b

/-- Well-formedness = the conjunction of all field-size/range constraints and
    spec constraints, as generated by the codecs. -/
def WfMessage (supported : Suite → Bool) (m : EcdpMessage) : Prop := (messageCodec supported).wf m
def WfInner (s : Suite) (m : InnerMessage) : Prop := (innerCodec s).wf m
def WfRecord (s : Suite) (r : PrekeyRecord) : Prop := (recordCodec s).wf r

theorem messageCodec_enc (sup : Suite → Bool) : (messageCodec sup).enc = encodeMessage := rfl
theorem headerCodec_enc (sup : Suite → Bool) : (headerCodec sup).enc = encodeHeader := rfl
theorem innerCodec_enc (s : Suite) : (innerCodec s).enc = encodeInner s := rfl

@[simp] theorem encodeHeader_length (h : OuterHeader) : (encodeHeader h).length = 8 := by
  simp [encodeHeader, headerCodec, Codec.iso, Codec.seq, fixedByte, Codec.filter, Codec.uint,
    enumCodec]

end Ecdp
