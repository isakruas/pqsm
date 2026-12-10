/-
  Suites, sizes and the wire format (spec sections "Cipher Suites",
  "Prekey Records", "Message Format").
-/
import Pqsm.Codec

set_option linter.unusedVariables false

namespace Pqsm

/-! ## Suites and sizes (spec "Cipher Suites", size table) -/

inductive Suite | s01 | s02
  deriving DecidableEq, Repr, Inhabited

def Suite.toByte : Suite → Nat
  | .s01 => 0x01 | .s02 => 0x02

def Suite.ofByte : Nat → Option Suite
  | 0x01 => some .s01 | 0x02 => some .s02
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

abbrev Nik (s : Suite) : Nat := s.sizes.nik
abbrev Nsig (s : Suite) : Nat := s.sizes.nsig
abbrev Npk (s : Suite) : Nat := s.sizes.npk
abbrev Nenc (s : Suite) : Nat := s.sizes.nenc
abbrev Nt (s : Suite) : Nat := s.sizes.nt

/-! ## Message types and content types -/

inductive MsgType | sealed | publish | fetch | bundle | revocation | rotation
  | retrieveRequest | challenge | retrieve | retrievalEnd | retrievalAck
  deriving DecidableEq, Repr, Inhabited

def MsgType.toByte : MsgType → Nat
  | .sealed => 0x01 | .publish => 0x02 | .fetch => 0x03 | .bundle => 0x04
  | .revocation => 0x05 | .rotation => 0x06
  | .retrieveRequest => 0x07 | .challenge => 0x08 | .retrieve => 0x09
  | .retrievalEnd => 0x0A | .retrievalAck => 0x0B

def MsgType.ofByte : Nat → Option MsgType
  | 0x01 => some .sealed | 0x02 => some .publish | 0x03 => some .fetch
  | 0x04 => some .bundle | 0x05 => some .revocation | 0x06 => some .rotation
  | 0x07 => some .retrieveRequest | 0x08 => some .challenge | 0x09 => some .retrieve
  | 0x0A => some .retrievalEnd | 0x0B => some .retrievalAck
  | _ => none

theorem MsgType.toByte_of_ofByte {n : Nat} {t : MsgType} (h : MsgType.ofByte n = some t) :
    t.toByte = n := by
  unfold MsgType.ofByte at h
  split at h <;> first | (cases h; rfl) | cases h

/-- Content types: Data, Acknowledgment, Data Request, Retirement Notice,
    Relay List. -/
def ctData : Nat := 0x01
def ctAck : Nat := 0x02
def ctRequest : Nat := 0x03
def ctNotice : Nat := 0x04
def ctRelayList : Nat := 0x05

def contentTypeValid (ct : Nat) : Bool := ct == 1 || ct == 2 || ct == 3 || ct == 4 || ct == 5

/-- The `content_length` constraint of each content type (spec "Inner Message"):
    at least 32 for Data, 41 for an Acknowledgment, 32 for a Data Request, at
    least 8 for a Retirement Notice. For a Relay List, "the size of a valid
    RelayList": the bound here is the size of the smallest one (6 bytes); the
    content itself is checked in step 7 (`relayListContentOk`). -/
def contentLengthOk (ct cl : Nat) : Bool :=
  if ct = 1 then decide (32 ≤ cl)
  else if ct = 2 then cl == 41
  else if ct = 3 then cl == 32
  else if ct = 4 then decide (8 ≤ cl)
  else if ct = 5 then decide (6 ≤ cl)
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

/-- A relay address (spec "Relay Addresses and Contacts"): `transport`,
    `port`, `host` (`host_length` is the length of `host`). -/
structure RelayAddress where
  transport : Nat
  port : Nat
  host : Bytes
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
  /-- Retirement Notice: the bytes of a complete Revocation or Rotation message,
      Outer Header included. They are parsed with `decodeMessage` (step 11 of
      "Receiving a Sealed Message"). -/
  | notice (message : Bytes)
  /-- Relay List: a valid RelayList. -/
  | relayList (relays : List RelayAddress)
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

/-- Revocation (0x05): `ik[Nik] || signature[Nsig]`. -/
structure RevocationBody where
  ik : Bytes
  signature : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- Rotation (0x06): `ik[Nik] || new_suite(1) || new_node_id[32] ||
    signature[Nsig] || successor[body_length - Nik - 33 - Nsig]`. `new_suite` is
    kept as a byte value: a receiver that does not support it accepts any value
    and does not interpret `successor`. -/
structure RotationBody where
  ik : Bytes
  newSuite : Nat
  newNodeId : Bytes
  signature : Bytes
  successor : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- The Successor structure carried in `successor`: `new_ik[Nik'] ||
    new_signature[Nsig']`, where the primes are the sizes of `new_suite`. Only
    a receiver that supports `new_suite` parses it. -/
structure Successor where
  newIk : Bytes
  newSignature : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- RetrieveBody: `ik`, `relay`, `signature`. -/
structure RetrieveBody where
  ik : Bytes
  relay : RelayAddress
  signature : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- A Contact (spec "Contacts"). -/
structure Contact where
  suite : Suite
  nodeId : Bytes
  relays : List RelayAddress
  deriving DecidableEq, Repr, Inhabited

inductive Body
  | sealed (b : SealedBody)
  | publish (b : PublishBody)
  | fetch (b : FetchBody)
  | bundle (b : BundleBody)
  | revocation (b : RevocationBody)
  | rotation (b : RotationBody)
  | retrieveRequest (nodeId : Bytes)
  | challenge (challenge : Bytes)
  | retrieve (b : RetrieveBody)
  | retrievalEnd (batch count : Nat)
  | retrievalAck (batch : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The message type of a body. -/
def Body.msgType : Body → MsgType
  | .sealed _ => .sealed
  | .publish _ => .publish
  | .fetch _ => .fetch
  | .bundle _ => .bundle
  | .revocation _ => .revocation
  | .rotation _ => .rotation
  | .retrieveRequest _ => .retrieveRequest
  | .challenge _ => .challenge
  | .retrieve _ => .retrieve
  | .retrievalEnd _ _ => .retrievalEnd
  | .retrievalAck _ => .retrievalAck

structure PqsmMessage where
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

/-- RelayAddress: `uint8 transport`, `uint16 port`, `uint8 host_length`,
    `host[host_length]`. -/
def relayAddressCodec : Codec RelayAddress :=
  iso (seq (uint 1) fun _ => seq (uint 2) fun _ => seq (uint 1) fun hl => bytes hl)
    (fun ⟨t, p, _, h⟩ => ⟨t, p, h⟩)
    (fun a => (a.transport, a.port, a.host.length, a.host))
    (by
      intro ⟨t, p, hl, h⟩ ⟨_, _, _, hh⟩
      simp only [Codec.bytes] at hh
      simp [hh])

/-- The rules on one address: `transport` 0x01 or 0x02, `port` not 0,
    `host_length` at least 1. -/
def relayAddressValid (a : RelayAddress) : Bool :=
  (a.transport == 1 || a.transport == 2) && a.port != 0 && decide (1 ≤ a.host.length)

/-- No two elements equal. -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: l => !l.contains a && allDistinct l

/-- "A RelayList is valid if `count` is between 1 and 16, every RelayAddress
    in it has a `transport` of 0x01 or 0x02 and a non-zero `port`, and no two
    of them are equal" (and `host_length` is at least 1, a MUST of the
    field). -/
def relayListValid (l : List RelayAddress) : Bool :=
  decide (1 ≤ l.length) && decide (l.length ≤ 16) && l.all relayAddressValid && allDistinct l

theorem list_wf_length {α : Type} [Inhabited α] (c : Codec α) :
    ∀ (n : Nat) (l : List α), (Codec.list c n).wf l → l.length = n
  | 0, l, h => by simp only [Codec.list, Codec.const] at h; subst h; rfl
  | n + 1, l, h => by
    simp only [Codec.list, Codec.iso, Codec.seq] at h
    obtain ⟨⟨_, h2⟩, h3⟩ := h
    have := list_wf_length c n _ h2
    rw [← h3]; simp [this]

/-- RelayList: `uint8 count`, then `count` RelayAddresses (any). -/
def relayListCodec : Codec (List RelayAddress) :=
  iso (seq (uint 1) fun n => list relayAddressCodec n) (fun p => p.2) (fun l => (l.length, l))
    (by
      intro ⟨n, l⟩ ⟨_, h⟩
      simp only at h ⊢
      rw [list_wf_length _ n l h])

/-- A valid RelayList. -/
def validRelayListCodec : Codec (List RelayAddress) := filter relayListCodec relayListValid

/-- Contact: `uint8 suite`, `node_id[32]`, a valid RelayList. -/
def contactCodec : Codec Contact :=
  iso (seq (enumCodec Suite.toByte Suite.ofByte (fun _ _ h => Suite.toByte_of_ofByte h)
              (fun _ => true)) fun _ =>
       seq (bytes 32) fun _ => validRelayListCodec)
    (fun ⟨s, n, l⟩ => ⟨s, n, l⟩) (fun c => (c.suite, c.nodeId, c.relays))
    (by intro ⟨s, n, l⟩ _; rfl)

/-- RetrieveBody for suite `s`. -/
def retrieveCodec (s : Suite) : Codec RetrieveBody :=
  iso (seq (bytes (Nik s)) fun _ => seq relayAddressCodec fun _ => bytes (Nsig s))
    (fun ⟨ik, r, sg⟩ => ⟨ik, r, sg⟩) (fun b => (b.ik, b.relay, b.signature))
    (by intro ⟨ik, r, sg⟩ _; rfl)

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
  else if ct = 4 ∧ 8 ≤ cl then
    iso (bytes cl) (fun m => .notice m) (fun | .notice m => m | _ => default)
      (by intro _ _; rfl)
  else if ct = 5 ∧ 6 ≤ cl then
    iso (exact cl validRelayListCodec) (fun l => .relayList l)
      (fun | .relayList l => l | _ => default) (by intro _ _; rfl)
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

/-- RevocationBody for suite `s`: `body_length` is `Nik + Nsig`. -/
def revocationCodec (s : Suite) : Codec RevocationBody :=
  iso (seq (bytes (Nik s)) fun _ => bytes (Nsig s))
    (fun ⟨ik, sg⟩ => ⟨ik, sg⟩) (fun b => (b.ik, b.signature))
    (by intro ⟨ik, sg⟩ _; rfl)

/-- RotationBody for suite `s` and `body_length = L`. Every field before
    `successor` has a size fixed by `s`; `successor` is the rest of the body.
    A body of `L` bytes parses only if `L` is at least `Nik + 33 + Nsig`
    ("`body_length` MUST be at least `Nik + 33 + Nsig`"). The parsing does not
    depend on `new_suite`, nor on the suites the receiver supports. -/
def rotationCodec (s : Suite) (L : Nat) : Codec RotationBody :=
  iso (seq (bytes (Nik s)) fun _ =>
       seq (uint 1) fun _ =>
       seq (bytes 32) fun _ =>
       seq (bytes (Nsig s)) fun _ =>
       bytes (L - Nik s - 33 - Nsig s))
    (fun ⟨ik, ns, nn, sg, sc⟩ => ⟨ik, ns, nn, sg, sc⟩)
    (fun b => (b.ik, b.newSuite, b.newNodeId, b.signature, b.successor))
    (by intro ⟨ik, ns, nn, sg, sc⟩ _; rfl)

/-- The Successor structure for the suite `ns` of the successor. -/
def successorCodec (ns : Suite) : Codec Successor :=
  iso (seq (bytes (Nik ns)) fun _ => bytes (Nsig ns))
    (fun ⟨ik, sg⟩ => ⟨ik, sg⟩) (fun x => (x.newIk, x.newSignature))
    (by intro ⟨ik, sg⟩ _; rfl)

/-- The body of a message of type `t`, suite `s` and `body_length = L`. -/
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
  | .revocation => iso (revocationCodec s) .revocation
      (fun | .revocation b => b | _ => default) (by intro _ _; rfl)
  | .rotation => iso (rotationCodec s L) .rotation
      (fun | .rotation b => b | _ => default) (by intro _ _; rfl)
  | .retrieveRequest => iso (bytes 32) .retrieveRequest
      (fun | .retrieveRequest b => b | _ => default) (by intro _ _; rfl)
  | .challenge => iso (bytes 32) .challenge
      (fun | .challenge b => b | _ => default) (by intro _ _; rfl)
  | .retrieve => iso (retrieveCodec s) .retrieve
      (fun | .retrieve b => b | _ => default) (by intro _ _; rfl)
  | .retrievalEnd => iso (seq (uint 4) fun _ => uint 4) (fun p => .retrievalEnd p.1 p.2)
      (fun | .retrievalEnd b k => (b, k) | _ => default) (by intro _ _; rfl)
  | .retrievalAck => iso (uint 4) .retrievalAck
      (fun | .retrievalAck b => b | _ => default) (by intro _ _; rfl)

/-- A complete PQSM message: Outer Header, then a body of exactly `body_length`
    bytes, parsed according to `type` and `suite`. -/
def messageCodec (supported : Suite → Bool) : Codec PqsmMessage :=
  iso (seq (headerCodec supported) fun h =>
        exact h.bodyLength (bodyCodec h.type h.suite h.bodyLength))
    (fun ⟨h, b⟩ => ⟨h, b⟩) (fun m => (m.header, m.body)) (by intro _ _; rfl)

/-! ## Encoders / decoders -/

def encodeHeader (h : OuterHeader) : Bytes := (headerCodec (fun _ => true)).enc h
def encodeMessage (m : PqsmMessage) : Bytes := (messageCodec (fun _ => true)).enc m
def encodeInner (s : Suite) (m : InnerMessage) : Bytes := (innerFieldsCodec s).enc m
def encodeRecord (s : Suite) (r : PrekeyRecord) : Bytes := (recordCodec s).enc r

/-- Decoding with all checks of the spec: outer header validity, exact total
    length `8 + body_length`, per-type lengths and constraints, no trailing bytes. -/
def decodeMessage (supported : Suite → Bool) (b : Bytes) : Option PqsmMessage :=
  decodeFull (messageCodec supported) b
def decodeInner (s : Suite) (b : Bytes) : Option InnerMessage := decodeFull (innerCodec s) b
def decodeRecord (s : Suite) (b : Bytes) : Option PrekeyRecord := decodeFull (recordCodec s) b
/-- The Successor structure of a Rotation, for a receiver that supports the
    suite `ns` of the successor: exactly `Nik' + Nsig'` bytes. -/
def decodeSuccessor (ns : Suite) (b : Bytes) : Option Successor :=
  decodeFull (successorCodec ns) b
def encodeRelayAddress (a : RelayAddress) : Bytes := relayAddressCodec.enc a
def encodeRelayList (l : List RelayAddress) : Bytes := relayListCodec.enc l
def encodeContact (c : Contact) : Bytes := contactCodec.enc c
/-- A complete valid RelayList (the content of a Relay List). -/
def decodeRelayList (b : Bytes) : Option (List RelayAddress) := decodeFull validRelayListCodec b
/-- A complete Contact (binary form; the text form `pqsm1:` + base64url is
    not modelled). -/
def decodeContact (b : Bytes) : Option Contact := decodeFull contactCodec b
def decodeContent (ct : Nat) (b : Bytes) : Option Content :=
  decodeFull (contentCodec ct b.length) b

/-- Well-formedness = the conjunction of all field-size/range constraints and
    spec constraints, as generated by the codecs. -/
def WfMessage (supported : Suite → Bool) (m : PqsmMessage) : Prop := (messageCodec supported).wf m
def WfInner (s : Suite) (m : InnerMessage) : Prop := (innerCodec s).wf m
def WfRecord (s : Suite) (r : PrekeyRecord) : Prop := (recordCodec s).wf r

/-- Encoding does not depend on the receiver's set of supported suites. -/
theorem messageCodec_enc (sup : Suite → Bool) : (messageCodec sup).enc = encodeMessage := rfl
theorem headerCodec_enc (sup : Suite → Bool) : (headerCodec sup).enc = encodeHeader := rfl
theorem innerCodec_enc (s : Suite) : (innerCodec s).enc = encodeInner s := rfl

@[simp] theorem encodeHeader_length (h : OuterHeader) : (encodeHeader h).length = 8 := by
  simp [encodeHeader, headerCodec, Codec.iso, Codec.seq, fixedByte, Codec.filter, Codec.uint,
    enumCodec]

end Pqsm
