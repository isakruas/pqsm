/-
  Node state, receiving a Sealed Message (spec "Node State",
  "Receiving a Sealed Message"), honest sending ("Encryption",
  "Sending a Sealed Message") and Bundle validation ("Processing a Bundle").
-/
import Pqsm.Crypto

namespace Pqsm

/-- A prekey held by a node, with its private key. -/
structure Prekey where
  kind : Nat
  prekeyId : Nat
  notAfter : Nat
  pk : Bytes
  sk : Bytes
  deriving DecidableEq, Repr, Inhabited

structure PeerRecord where
  ik : Bytes
  lastSequence : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The state a node holds for one suite. (State for distinct suites is fully
    separate in the spec, so a multi-suite node is a family of these, selected
    by the `suite` byte of the Outer Header.) -/
structure State where
  suite : Suite
  ikPk : Bytes
  ikSk : Bytes
  /-- signed prekeys and one-time prekeys not yet deleted, with private keys -/
  prekeys : List Prekey
  /-- sequence counter -/
  sequence : Nat
  /-- peer table: Node Identifier ↦ peer record -/
  peers : Bytes → Option PeerRecord
  /-- Node Identifiers of the Fetches this node sent (for this suite) whose
      answer it has not yet seen ("Processing a Bundle") -/
  pendingFetches : List Bytes
  /-- one-time prekeys this node has encrypted a message to, as
      (suite, recipient Node Identifier, prekey_id, not_after)
      ("Sending a Sealed Message"; `not_after` is kept so that the entry may be
      forgotten after it) -/
  usedOneTime : List (Suite × Bytes × Nat × Nat)

def State.ownId (C : Crypto) (s : State) : Bytes := nodeId C s.suite s.ikPk

structure Delivery where
  sender : Bytes
  contentType : Nat
  content : Bytes
  deriving DecidableEq, Repr

/-- Everything parsed while accepting a message (used to state theorems). -/
structure Accepted where
  header : OuterHeader
  bodyBytes : Bytes
  body : SealedBody
  envelopeHeader : Bytes
  prekey : Prekey
  plaintext : Bytes
  inner : InnerMessage

def Accepted.delivery (a : Accepted) : Delivery :=
  ⟨a.inner.sender, a.inner.contentType, a.inner.content⟩

def check (b : Bool) : Option Unit := if b then some () else none

def findPrekey (l : List Prekey) (kind id : Nat) : Option Prekey :=
  l.find? (fun p => p.kind == kind && p.prekeyId == id)

/-- The size of the fixed fields of `InnerMessage`: content_type(1) +
    sender(32) + sequence(8) + content_length(4) = 45 (spec "Inner Message"). -/
def innerFixed : Nat := 45

/-- Step 7: reject a plaintext shorter than `45 + Nik + Nsig`; parse the Inner
    Message; reject on an unknown content type, a plaintext length other than
    `45 + Nik + content_length + Nsig`, or a content_length constraint violation. -/
def parseInner (s : Suite) (pt : Bytes) : Option InnerMessage := do
  check (innerFixed + Nik s + Nsig s ≤ pt.length)
  let r ← (innerFieldsCodec s).dec pt
  let m := r.1
  check (contentTypeValid m.contentType)
  check (pt.length == innerFixed + Nik s + m.contentLength + Nsig s)
  check (contentLengthOk m.contentType m.contentLength)
  pure m

/-- Step 10: no record, or `sequence` greater than `last_sequence`. -/
def seqFresh (peers : Bytes → Option PeerRecord) (m : InnerMessage) : Bool :=
  match peers m.sender with
  | some r => decide (r.lastSequence < m.sequence)
  | none => true

/-- Step 11: `status` is byte 40 of an Acknowledgment's content
    (after acked_sequence(8) and message_hash(32)). -/
def ackStatusOk (m : InnerMessage) : Bool :=
  m.contentType != 2 || decide ((m.content.getD 40 0).toNat ≤ 2)

/-- Step 12, first bullet. -/
def deleteOneTime (l : List Prekey) (kind id : Nat) : List Prekey :=
  if kind = 2 then l.filter (fun p => !(p.kind == 2 && p.prekeyId == id)) else l

/-- Step 12, second bullet. -/
def updatePeers (peers : Bytes → Option PeerRecord) (sender ik : Bytes) (sq : Nat) :
    Bytes → Option PeerRecord :=
  fun n => if n = sender then
      some (match peers sender with
        | some r => { r with lastSequence := sq }
        | none => ⟨ik, sq⟩)
    else peers n

def acceptState (s : State) (sb : SealedBody) (m : InnerMessage) : State :=
  { s with prekeys := deleteOneTime s.prekeys sb.prekeyKind sb.prekeyId
           peers := updatePeers s.peers m.sender m.senderIk m.sequence }

/-- The node's limit on the rate of creation of new peer records (step 11),
    an implementation choice: `rl s now = true` means the limit is exceeded in
    state `s` at time `now`. -/
abbrev RateLimit := State → Nat → Bool

/-- "Receiving a Sealed Message", steps 1–12 in order, for the Sealed branch of
    step 2 (`type` = 0x01). `none` = reject. The Bundle branch of step 2 is
    `processBundle`; the dispatch is `receiveDetailed`. -/
def receiveSealedDetailed (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Accepted) := do
  -- Step 1: at least 8 bytes and valid Outer Header (version, type, suite
  -- supported, flags, total length = 8 + body_length).
  check (8 ≤ M.length)
  let hb ← (headerCodec (· == s.suite)).dec M
  let h := hb.1
  let body := hb.2
  check (body.length == h.bodyLength)
  -- Step 2 (Sealed branch).
  check (h.type == .sealed)
  -- Step 3: minimum body_length, then parse the Sealed Message.
  check (minSealedBodyLength s.suite ≤ h.bodyLength)
  let sb ← Codec.decodeFull (sealedBodyCodec s.suite h.bodyLength) body
  -- Step 4: receiver is our own Node Identifier.
  check (sb.receiver == s.ownId C)
  -- Step 5: we hold the prekey private key (prekey_kind, prekey_id).
  let pk ← findPrekey s.prekeys sb.prekeyKind sb.prekeyId
  -- Step 6: info, aad = EnvelopeHeader (first 45 bytes), OpenBase.
  let eh := M.take 45
  let pt ← C.openBase s.suite sb.enc pk.sk
      (sealedInfo s.suite sb.receiver sb.prekeyKind sb.prekeyId) eh sb.ciphertext
  -- Step 7: parse the Inner Message and check type / length / constraint.
  let m ← parseInner s.suite pt
  -- Step 8: sender is the hash of sender_ik, not ZERO_ID, not ourselves.
  check (m.sender == nodeId C s.suite m.senderIk && m.sender != zeroId
         && m.sender != s.ownId C)
  -- Step 9: signature over message_signed_data.
  check (C.verify s.suite m.senderIk (messageSignedData eh sb.enc m) m.signature)
  -- Step 10: sequence freshness.
  check (seqFresh s.peers m)
  -- Step 11: Acknowledgment status.
  check (ackStatusOk m)
  -- Step 11 (cont.): rate limit on the creation of new peer records.
  check ((s.peers m.sender).isSome || !rl s now)
  -- Step 12: accept.
  pure (acceptState s sb m, ⟨h, body, sb, eh, pk, pt, m⟩)

/-- The Sealed branch with only the delivery as output. -/
def receiveSealed (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Delivery) :=
  (receiveSealedDetailed C rl now s M).map (fun p => (p.1, p.2.delivery))

/-! ## Honest sender -/

/-- `body_length` as computed by the sender before encrypting ("Encryption"):
    `37 + Nenc + len(InnerMessage) + Nt`, where `len(InnerMessage)` is the size of
    the InnerMessage struct: content_type(1) + sender(32) + sender_ik(Nik) +
    sequence(8) + content_length(4) + content + signature(Nsig). -/
def sealedBodyLengthFor (s : Suite) (cl : Nat) : Nat :=
  37 + Nenc s + (1 + 32 + Nik s + 8 + 4 + cl + Nsig s) + Nt s

/-- The Envelope Header: Outer Header, `receiver`, `prekey_kind`, `prekey_id`. -/
def envelopeHeaderFor (s : Suite) (cl : Nat) (receiver : Bytes) (kind id : Nat) : Bytes :=
  encodeHeader ⟨0x01, .sealed, s, 0x00, sealedBodyLengthFor s cl⟩ ++ receiver ++ u8 kind ++ u32 id

/-- The Inner Message before signing (signature field empty; it is not part of
    `message_signed_data`). The sender increments its counter first. -/
def unsignedInner (C : Crypto) (snd : State) (ctype : Nat) (content : Bytes) : InnerMessage :=
  ⟨ctype, snd.ownId C, snd.ikPk, snd.sequence + 1, content.length, content, []⟩

/-- The signed Inner Message: `signature = Sign(sender_ik_sk, message_signed_data)`. -/
def signedInner (C : Crypto) (snd : State) (eh enc : Bytes) (ctype : Nat) (content : Bytes) :
    InnerMessage :=
  { unsignedInner C snd ctype content with
    signature := C.sign snd.suite snd.ikSk
      (messageSignedData eh enc (unsignedInner C snd ctype content)) }

/-- Build the Sealed Message carrying `content` of type `ctype` to the node with
    Node Identifier `receiver`, encrypted to the prekey `(kind, id, prekeyPk)`.
    Follows "Encryption": body_length computed first, then `SetupBaseS` (gives
    `enc` and the context), then sign `message_signed_data` (covering the
    EnvelopeHeader and `enc`), then `Seal` exactly once with `aad = EnvelopeHeader`.
    Returns the sender state with its incremented counter and the message bytes. -/
def buildSealed (C : Crypto) (snd : State) (receiver : Bytes) (kind id : Nat)
    (prekeyPk : Bytes) (ctype : Nat) (content : Bytes) (rand : Bytes) : State × Bytes :=
  let s := snd.suite
  let eh := envelopeHeaderFor s content.length receiver kind id
  let ec := C.setupBaseS s prekeyPk (sealedInfo s receiver kind id) rand
  let m := signedInner C snd eh ec.1 ctype content
  let ct := C.ctxSeal s ec.2 eh (encodeInner s m)
  ({ snd with sequence := snd.sequence + 1 }, eh ++ ec.1 ++ ct)

/-! ## Bundles -/

/-- 30 days, the bound on a signed prekey's `not_after`. -/
def maxSignedLifetime : Nat := 2592000

/-- A Prekey Record is valid for `ik`/`nid` (spec "Prekey Records"): kind 0x01
    or 0x02, `not_after > now`, `not_after ≤ now + 2592000` for kind 0x01, a
    valid KEM public key, and a verifying signature. -/
def validRecord (C : Crypto) (now : Nat) (s : Suite) (ik nid : Bytes) (r : PrekeyRecord) : Bool :=
  (r.kind == 1 || r.kind == 2) && decide (now < r.notAfter)
    && (r.kind != 1 || decide (r.notAfter ≤ now + maxSignedLifetime))
    && C.validPublicKey s r.prekeyPk
    && C.verify s ik (prekeySignedData s nid r) r.signature

/-- "Processing a Bundle": a Bundle received in answer to a Fetch for `N`, `X`. -/
def validateBundle (C : Crypto) (now : Nat) (N : Bytes) (X : Suite) (M : Bytes) :
    Option BundleBody := do
  let msg ← decodeMessage (· == X) M
  match msg.body with
  | .bundle b =>
    check (msg.header.suite == X && nodeId C X b.ik == N
      && validRecord C now X b.ik N b.signedPrekey && b.signedPrekey.kind == 1
      && (match b.oneTimePrekey with
          | some r => validRecord C now X b.ik N r && r.kind == 2
          | none => true))
    pure b
  | _ => none

/-- "Processing a Bundle" at a node: the Bundle must answer an outstanding
    Fetch. A Bundle carries no Node Identifier, so it is matched to the
    outstanding Fetch for `N = SHA256("PQSM-v1-node-id" || 0x00 || uint8(suite) || ik)`
    (see the spec-issue report). On acceptance that Fetch is answered (one
    occurrence of `N` is removed). Returns the new state, `N` and the Bundle. -/
def processBundle (C : Crypto) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Bytes × BundleBody) := do
  let msg ← decodeMessage (· == s.suite) M
  match msg.body with
  | .bundle b =>
    let N := nodeId C s.suite b.ik
    check (s.pendingFetches.contains N)
    let b' ← validateBundle C now N s.suite M
    pure ({ s with pendingFetches := s.pendingFetches.erase N }, N, b')
  | _ => none

/-- What a node did with an accepted message. -/
inductive Event
  | sealed (a : Accepted)
  | bundle (N : Bytes) (b : BundleBody)

/-- A node receiving a byte string `M` at time `now` ("Receiving a Sealed
    Message", with the step-2 dispatch): steps 1 and 2, then the Bundle branch
    (`processBundle`) for type 0x04, rejection for any other type except 0x01,
    and steps 3–12 (`receiveSealedDetailed`) for type 0x01. `none` = reject. -/
def receiveDetailed (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Event) :=
  -- Step 1
  if M.length < 8 then none else
  match (headerCodec (· == s.suite)).dec M with
  | none => none
  | some (h, body) =>
    if body.length ≠ h.bodyLength then none
    -- Step 2
    else if h.type = .bundle then
      (processBundle C now s M).map fun r => (r.1, .bundle r.2.1 r.2.2)
    else if h.type ≠ .sealed then none
    else (receiveSealedDetailed C rl now s M).map fun p => (p.1, .sealed p.2)

/-- What is delivered to the application (or the accepted Bundle). -/
inductive Outcome
  | delivered (d : Delivery)
  | bundle (N : Bytes) (b : BundleBody)

def Event.outcome : Event → Outcome
  | .sealed a => .delivered a.delivery
  | .bundle N b => .bundle N b

/-- `receive : State → Bytes → Option (State × Outcome)` (`none` = reject). -/
def receive (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Outcome) :=
  (receiveDetailed C rl now s M).map fun p => (p.1, p.2.outcome)

/-- The state after processing `M` (unchanged on rejection). -/
def stepState (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) : State :=
  match receiveDetailed C rl now s M with
  | some (s', _) => s'
  | none => s

/-- Sending a Fetch for node `N`: records it as outstanding. -/
def sendFetch (s : State) (N : Bytes) : State × Bytes :=
  ({ s with pendingFetches := N :: s.pendingFetches },
   encodeMessage ⟨⟨0x01, .fetch, s.suite, 0x00, 32⟩, .fetch ⟨N⟩⟩)

/-- A node MAY consider a Fetch no longer outstanding after a local timeout. -/
def dropFetch (s : State) (N : Bytes) : State :=
  { s with pendingFetches := s.pendingFetches.erase N }

/-- Has the sender already encrypted a message to one-time prekey
    (suite, recipient `N`, `id`)? -/
def State.usedOTP (snd : State) (N : Bytes) (id : Nat) : Bool :=
  snd.usedOneTime.any fun e => e.1 == snd.suite && e.2.1 == N && e.2.2.1 == id

/-- "Sending a Sealed Message", step 2: the one-time prekey of the Bundle if
    there is one and the sender has not already encrypted a message to it, and
    the signed prekey otherwise. -/
def selectPrekey (snd : State) (N : Bytes) (b : BundleBody) : PrekeyRecord :=
  match b.oneTimePrekey with
  | some o => if snd.usedOTP N o.prekeyId then b.signedPrekey else o
  | none => b.signedPrekey

/-- "Sending a Sealed Message": build from a (validated) Bundle of node `N`,
    remembering the one-time prekey used, if any. -/
def sendFromBundle (C : Crypto) (snd : State) (N : Bytes) (b : BundleBody) (ctype : Nat)
    (content rand : Bytes) : State × Bytes :=
  let r := selectPrekey snd N b
  let out := buildSealed C snd N r.kind r.prekeyId r.prekeyPk ctype content rand
  ({ out.1 with usedOneTime :=
      if r.kind = 2 then (snd.suite, N, r.prekeyId, r.notAfter) :: snd.usedOneTime
      else snd.usedOneTime }, out.2)

/-- The sender MAY forget an entry after the prekey's `not_after`. -/
def forgetExpired (snd : State) (now : Nat) : State :=
  { snd with usedOneTime := snd.usedOneTime.filter fun e => decide (now ≤ e.2.2.2) }

/-- Sender-side events. -/
inductive SendEvent
  | send (now : Nat) (N : Bytes) (b : BundleBody) (ctype : Nat) (content rand : Bytes)
  | forget (now : Nat)

def SendEvent.time : SendEvent → Nat
  | .send now .. => now
  | .forget now => now

/-- Run a sender over events; logs, per message, (time, suite, recipient, prekey
    record it was encrypted to). -/
def sendRun (C : Crypto) : State → List SendEvent →
    State × List (Nat × Suite × Bytes × PrekeyRecord)
  | s, [] => (s, [])
  | s, .send now N b ct c rnd :: rest =>
    let r := selectPrekey s N b
    let t := sendRun C (sendFromBundle C s N b ct c rnd).1 rest
    (t.1, (now, s.suite, N, r) :: t.2)
  | s, .forget now :: rest => sendRun C (forgetExpired s now) rest

end Pqsm
