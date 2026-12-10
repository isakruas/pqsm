/-
  Abstract cryptography (spec "Signatures", "Node Identifiers", "Encryption").

  `Crypto` collects the algorithms as plain (executable) functions.
  `Crypto.Correct` contains ONLY functional-correctness facts (sizes, and that
  honest operations round-trip). Security assumptions are separate predicates
  (`Unforgeable`, `NodeIdInjective`) and are taken as explicit hypotheses by
  the theorems that need them:
  * `Unforgeable`    — used by T6 (`T6_authentication`, `T6_binding`) and T8
                       (`T8_prekey_authenticity`, `T8_bundle_answers_fetch`).
  * `NodeIdInjective` — used by T6 (uniqueness of the signer,
                       `T6_authentication`, `T6_binding`, `T6_peer_ik_consistent`)
                       and T8 (`T8_prekey_authenticity_unique`).
  * `Crypto.Correct` — used by T4 (completeness) and T5 (non-vacuity).
  T1, T2, T3, T7, `T8_bundle_replay_rejected` and the relay part of T8 use no
  cryptographic hypothesis. For T9 see `Pqsm/Theorems/Retirement.lean`:
  `T9_retirement_authentic*` use `Unforgeable` (and `NodeIdInjective` for the
  `_unique` form), the completeness theorems use `Crypto.Correct`, the rest
  use no cryptographic hypothesis.
-/
import Pqsm.Format

namespace Pqsm

structure Crypto where
  /-- SHA-256. -/
  sha256 : Bytes → Bytes
  /-- Identity key generation from randomness: returns `(sk, pk)`. -/
  sigKeyGen : Suite → Bytes → Bytes × Bytes
  /-- `Sign(sk, msg)` of the suite. -/
  sign : Suite → Bytes → Bytes → Bytes
  /-- `Verify(pk, msg, sig)` of the suite. -/
  verify : Suite → Bytes → Bytes → Bytes → Bool
  /-- KEM `GenerateKeyPair` from randomness: returns `(sk, pk)` (pk serialized). -/
  kemKeyGen : Suite → Bytes → Bytes × Bytes
  /-- "`prekey_pk` is a valid public key for the KEM" (spec "Prekey Records"):
      `Npk` bytes long and the ML-KEM encapsulation key passes the check of
      FIPS 203 §7.2; the X25519 component can be any 32-byte string. Kept
      abstract. -/
  validPublicKey : Suite → Bytes → Bool
  /-- HPKE `SetupBaseS(pkR, info)` with randomness: returns `(enc, context)`. -/
  setupBaseS : Suite → Bytes → Bytes → Bytes → Bytes × Bytes
  /-- `context.Seal(aad, pt)` (single use). -/
  ctxSeal : Suite → Bytes → Bytes → Bytes → Bytes
  /-- HPKE `OpenBase(enc, skR, info, aad, ct)`; `none` = decryption failure. -/
  openBase : Suite → Bytes → Bytes → Bytes → Bytes → Bytes → Option Bytes

namespace Crypto

/-- `SealBase = SetupBaseS` followed by one `Seal` (spec "Encryption"). -/
def sealBase (C : Crypto) (s : Suite) (pkR info aad pt rand : Bytes) : Bytes × Bytes :=
  let ec := C.setupBaseS s pkR info rand
  (ec.1, C.ctxSeal s ec.2 aad pt)

/-- Functional correctness only (no security). -/
structure Correct (C : Crypto) : Prop where
  sha256_length : ∀ x, (C.sha256 x).length = 32
  ik_length : ∀ s r, (C.sigKeyGen s r).2.length = Nik s
  sig_length : ∀ s r m, (C.sign s (C.sigKeyGen s r).1 m).length = Nsig s
  verify_sign : ∀ s r m,
    C.verify s (C.sigKeyGen s r).2 m (C.sign s (C.sigKeyGen s r).1 m) = true
  pk_length : ∀ s r, (C.kemKeyGen s r).2.length = Npk s
  pk_valid : ∀ s r, C.validPublicKey s (C.kemKeyGen s r).2 = true
  enc_length : ∀ s pk info r, (C.setupBaseS s pk info r).1.length = Nenc s
  seal_length : ∀ s ctx aad pt, (C.ctxSeal s ctx aad pt).length = pt.length + Nt s
  open_seal : ∀ s r info rand aad pt,
    C.openBase s (C.setupBaseS s (C.kemKeyGen s r).2 info rand).1 (C.kemKeyGen s r).1 info aad
      (C.ctxSeal s (C.setupBaseS s (C.kemKeyGen s r).2 info rand).2 aad pt) = some pt

end Crypto

/-- `NodeID = SHA256("PQSM-v1-node-id" || 0x00 || uint8(Suite) || IK)`. -/
def nodeIdInput (s : Suite) (ik : Bytes) : Bytes :=
  ascii "PQSM-v1-node-id" ++ [0] ++ u8 s.toByte ++ ik

def nodeId (C : Crypto) (s : Suite) (ik : Bytes) : Bytes := C.sha256 (nodeIdInput s ik)

/-- `prekey_signed_data`. -/
def prekeySignedData (s : Suite) (nid : Bytes) (r : PrekeyRecord) : Bytes :=
  ascii "PQSM-v1-prekey" ++ [0] ++ u8 s.toByte ++ nid ++ u8 r.kind ++ u32 r.prekeyId
    ++ u64 r.notAfter ++ r.prekeyPk

/-- `revocation_signed_data = "PQSM-v1-revocation" || 0x00 || uint8(Suite) || NodeID`
    (spec "Revocation"). -/
def revocationSignedData (s : Suite) (nid : Bytes) : Bytes :=
  ascii "PQSM-v1-revocation" ++ [0] ++ u8 s.toByte ++ nid

/-- `rotation_signed_data = "PQSM-v1-rotation" || 0x00 || uint8(Suite) || NodeID
     || uint8(new_suite) || new_node_id || SHA256(successor)` (spec "Rotation").
    `new_suite` is the byte of the body, `new_node_id` the field of the body,
    `succHash` the hash of the complete `successor` field. -/
def rotationSignedData (s : Suite) (nid : Bytes) (newSuite : Nat) (newNid : Bytes)
    (succHash : Bytes) : Bytes :=
  ascii "PQSM-v1-rotation" ++ [0] ++ u8 s.toByte ++ nid ++ u8 newSuite ++ newNid ++ succHash

/-- `retrieve_signed_data = "PQSM-v1-retrieve" || 0x00 || uint8(Suite) || NodeID
    || challenge || relay` (spec "Retrieval Messages"). -/
def retrieveSignedData (s : Suite) (nid challenge : Bytes) (relay : RelayAddress) : Bytes :=
  ascii "PQSM-v1-retrieve" ++ [0] ++ u8 s.toByte ++ nid ++ challenge ++ encodeRelayAddress relay

/-- `successor_signed_data = "PQSM-v1-successor" || 0x00 || uint8(new_suite) ||
     new_node_id || uint8(Suite) || NodeID` (spec "Rotation"). The arguments are in
    the same order as for `rotationSignedData`: retired key first. -/
def successorSignedData (s : Suite) (nid : Bytes) (newSuite : Nat) (newNid : Bytes) : Bytes :=
  ascii "PQSM-v1-successor" ++ [0] ++ u8 newSuite ++ newNid ++ u8 s.toByte ++ nid

/-- The part of `message_signed_data` after `EnvelopeHeader || enc`. -/
def innerSignedPart (m : InnerMessage) : Bytes :=
  u8 m.contentType ++ m.sender ++ m.senderIk ++ u64 m.sequence ++ u32 m.contentLength ++ m.content

/-- `message_signed_data = "PQSM-v1-message" || 0x00 || EnvelopeHeader || enc ||
     uint8(content_type) || sender || sender_ik || uint64(sequence) ||
     uint32(content_length) || content`. -/
def messageSignedData (envelopeHeader enc : Bytes) (m : InnerMessage) : Bytes :=
  ascii "PQSM-v1-message" ++ [0] ++ envelopeHeader ++ enc ++ innerSignedPart m

/-- `info = "PQSM-v1-sealed" || 0x00 || uint8(Suite) || receiver || uint8(prekey_kind)
     || uint32(prekey_id)`. -/
def sealedInfo (s : Suite) (receiver : Bytes) (kind id : Nat) : Bytes :=
  ascii "PQSM-v1-sealed" ++ [0] ++ u8 s.toByte ++ receiver ++ u8 kind ++ u32 id

/-! ## Security hypotheses (used only where stated) -/

/-- Symbolic (strong) unforgeability: a signature verifies under `pk` only on
    data that the honest holder of `pk` signed. `signedBy s pk` is the set of
    data the holder of `pk` signed for suite `s`. -/
def Unforgeable (C : Crypto) (signedBy : Suite → Bytes → Bytes → Prop) : Prop :=
  ∀ s pk m sig, C.verify s pk m sig = true → signedBy s pk m

/-- Collision-resistance stand-in: the NodeID hash is injective on identity keys. -/
def NodeIdInjective (C : Crypto) : Prop :=
  ∀ s ik ik', nodeId C s ik = nodeId C s ik' → ik = ik'

/-- Collision-resistance stand-in for `SHA256(successor)` in
    `rotation_signed_data`: SHA-256 is injective on `successor` fields. -/
def SuccessorHashInjective (C : Crypto) : Prop :=
  ∀ a b : Bytes, C.sha256 a = C.sha256 b → a = b

end Pqsm
