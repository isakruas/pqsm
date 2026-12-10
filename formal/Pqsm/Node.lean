/-
  Node state, receiving a Sealed Message (spec "Node State",
  "Receiving a Sealed Message"), honest sending ("Encryption",
  "Sending a Sealed Message"), Bundle validation ("Processing a Bundle") and
  retirement of identity keys ("Revocation", "Rotation", "Retirement Status",
  "Processing a Retirement Message").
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

/-! ## Retirement status (spec "Retirement Status") -/

/-- The status of a retired Node Identifier. A Node Identifier with no recorded
    status is active, so a retirement table is `Bytes → Option RetStatus`. -/
inductive RetStatus
  /-- One Rotation was accepted. "The status includes the `new_suite`,
      `new_node_id` and `SHA256(successor)` of that Rotation." `new_suite` is
      the byte of the Rotation, which can be any value. -/
  | rotated (newSuite : Nat) (newNodeId : Bytes) (succHash : Bytes)
  /-- A Revocation was accepted, or two Rotations that conflict. -/
  | revoked
  deriving DecidableEq, Repr, Inhabited

/-- What a valid Retirement message declares about its Node Identifier. -/
inductive RetClaim
  /-- a Revocation -/
  | revoke
  /-- a Rotation with these `new_suite`, `new_node_id` and `SHA256(successor)`.
      "Two Rotations for the same `NodeID` agree if they have the same
      `new_suite`, `new_node_id` and `SHA256(successor)`, and conflict
      otherwise": they agree exactly when their claims are equal. -/
  | rotate (newSuite : Nat) (newNodeId : Bytes) (succHash : Bytes)
  deriving DecidableEq, Repr, Inhabited

/-- The table "Changes of Retirement Status": the new status of `N` after a
    valid Retirement message, or `none` when the message does not change the
    status of `N` ("In every other case it does not change the status"). -/
def nextStatus : RetClaim → Option RetStatus → Option RetStatus
  | .revoke, none => some .revoked
  | .revoke, some (.rotated _ _ _) => some .revoked
  | .revoke, some .revoked => none
  | .rotate ns nn h, none => some (.rotated ns nn h)
  | .rotate ns nn h, some (.rotated ns' nn' h') =>
    if ns = ns' ∧ nn = nn' ∧ h = h' then none else some .revoked
  | .rotate _ _ _, some .revoked => none

/-- Is there a Revocation among these Retirement messages? -/
def hasRevocation : List (RetClaim × Bytes) → Bool
  | [] => false
  | (.revoke, _) :: _ => true
  | (.rotate _ _ _, _) :: l => hasRevocation l

/-- The claim of the first Rotation among these Retirement messages. -/
def firstRotation : List (RetClaim × Bytes) → Option (Nat × Bytes × Bytes)
  | [] => none
  | (.rotate ns nn h, _) :: _ => some (ns, nn, h)
  | (.revoke, _) :: l => firstRotation l

/-- The retirement of the node's own identity key (spec "Retiring One's Own
    Identity Key"): what the node has sent for it, and since when the rules of
    that section apply. -/
structure OwnRet where
  /-- the `new_suite`, `new_node_id` and `SHA256(successor)` of the Rotation
      that the node itself signed and sent, if it sent one -/
  successor : Option (Nat × Bytes × Bytes) := none
  /-- the node itself sent a Revocation -/
  sentRevocation : Bool := false
  /-- the node treats the identity private key as exposed: it accepted a
      Retirement message for its own Node Identifier -/
  exposed : Bool := false
  /-- when the node first sent a Retirement message for this key (or accepted
      one for its own Node Identifier) -/
  since : Nat
  /-- the identity private key has been deleted -/
  keyDeleted : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The effect on the node's own retirement of accepting a Retirement message
    for its own Node Identifier ("Processing a Retirement Message": "a
    Retirement message for its own Node Identifier that it accepts under the
    rules above was not sent by the node. A node that accepts such a message
    MUST treat its identity private key as exposed, and stops using the key as
    specified in [Retiring]"; the rules of that section apply "from the moment
    it sends a Retirement message for an identity key to any party, or accepts
    one for it that it did not send", and the deadlines count from that
    moment). -/
def ownExposed (now : Nat) : Option OwnRet → OwnRet
  | none => { since := now, exposed := true }
  | some o => { o with exposed := true }

/-- The state a node holds for one identity key (spec "Node State": "For each
    of its identity keys, a node holds"). A node with several identity keys is
    a family of these; "its own Node Identifier" is, in such a state, the Node
    Identifier of that key (`State.ownId`). -/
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
  /-- the other suites this node supports. A Rotation can name a successor of
      another suite; the node verifies the signature of the successor only if
      it supports that suite. The state for each other suite is a separate
      `State`. -/
  otherSuites : Suite → Bool := fun _ => false
  /-- retirement table: Node Identifier ↦ retirement status (`none` = active) -/
  retired : Bytes → Option RetStatus := fun _ => none
  /-- the Bundles the node holds, with the Node Identifier each one is for: an
      accepted Bundle is held until it is used up, expired or discarded -/
  bundles : List (Bytes × BundleBody) := []
  /-- the retirement of the node's own identity key (`none` = in use) -/
  own : Option OwnRet := none
  /-- a Revocation of the node's own identity key, signed in advance and not
      sent ("A node SHOULD sign a Revocation when it generates an identity key
      pair, and store it apart from the private key") -/
  presigned : Option Bytes := none
  /-- "the Retirement messages for this identity key that it has sent" (spec
      "Node State"): the node keeps a copy of each, here with its claim -/
  sent : List (RetClaim × Bytes) := []
  /-- "and those that it has accepted" (spec "Node State"): the Retirement
      messages for its own Node Identifier that the node accepted, as
      received, each with its claim -/
  accepted : List (RetClaim × Bytes) := []
  /-- the next unused `prekey_id` ("unique among all prekeys ever generated by
      the owner for the identity key") -/
  nextPrekeyId : Nat := 0
  /-- the signed prekeys that have been replaced, as (`prekey_id`, time of the
      replacement): their private keys are deleted 30 days later ("Prekeys") -/
  replaced : List (Nat × Nat) := []
  /-- rule 2 of "Processing a Retirement Message", first case: "the node has
      a peer record for `N` in the peer table of one of its identity keys of
      that suite". The peer tables of the node's other identity keys of the
      suite, as far as rule 2 sees them (`SuiteNode.view`); nothing for a node
      with one identity key. -/
  peersElsewhere : Bytes → Bool := fun _ => false
  /-- "its own Node Identifiers: the Node Identifiers of every identity key of
      that suite that it has or has had" ("Node State"), besides `ownId`
      (`SuiteNode.view` puts all of them here); empty for a node with one
      identity key. -/
  ownIds : List Bytes := []
  /-- The state of a suite that the node supports without any identity key
      of it ("A node that supports a suite without having an identity key of
      it can thus fetch and process the Bundles and Retirement messages of
      that suite"): `ikPk` is then no key of the node, and its Node
      Identifier is not one of the node's own (`SuiteNode.suiteView`). -/
  keyless : Bool := false

def State.ownId (C : Crypto) (s : State) : Bytes := nodeId C s.suite s.ikPk

/-- Has the node accepted a Revocation for its own identity key ("MUST NOT send
    that one after it has sent or accepted a Revocation for the key")? -/
def State.acceptedRevocation (s : State) : Bool := hasRevocation s.accepted

/-- The suites the node supports: the suite of this state and the other ones. -/
def State.supports (s : State) : Suite → Bool := fun x => x == s.suite || s.otherSuites x

/-- Rule 2 of "Processing a Retirement Message", first case: a peer record for
    `N`, a retirement status for `N`, an outstanding Fetch for `N`, or a Bundle
    of `N` that it has not discarded. -/
def State.concerned (s : State) (N : Bytes) : Bool :=
  (s.peers N).isSome || s.peersElsewhere N || (s.retired N).isSome
    || s.pendingFetches.contains N || s.bundles.any (fun x => x.1 == N)

/-- "`N` is one of its own Node Identifiers": the Node Identifier of the key
    whose state is used, or another one of the suite (`State.ownIds`). -/
def State.isOwnId (C : Crypto) (s : State) (N : Bytes) : Bool :=
  (!s.keyless && N == nodeId C s.suite s.ikPk) || s.ownIds.contains N

/-- "The message concerns the node" (rule 2, all three cases): the first case
    (`State.concerned`); or `N` is one of its own Node Identifiers; or the
    message is the content of a Retirement Notice whose `sender` is `N`
    (`via = some sender` for the content of a Retirement Notice, `none` for a
    message of type 0x05 or 0x06). -/
def concernedBy (C : Crypto) (s : State) (via : Option Bytes) (N : Bytes) : Bool :=
  s.concerned N || s.isOwnId C N || via == some N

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
  /-- for a Retirement Notice: the Node Identifier that the carried message
      retires and its new status (step 11); `none` for the other content types -/
  retirement : Option (Bytes × RetStatus)

def Accepted.delivery (a : Accepted) : Delivery :=
  ⟨a.inner.sender, a.inner.contentType, a.inner.content⟩

def check (b : Bool) : Option Unit := if b then some () else none

def findPrekey (l : List Prekey) (kind id : Nat) : Option Prekey :=
  l.find? (fun p => p.kind == kind && p.prekeyId == id)

/-- The size of the fixed fields of `InnerMessage`: content_type(1) +
    sender(32) + sequence(8) + content_length(4) = 45 (spec "Inner Message"). -/
def innerFixed : Nat := 45

/-- Step 7 for a Relay List: "`content_length` MUST be the size of a valid
    RelayList", that is, the content is a valid RelayList. -/
def relayListContentOk (ct : Nat) (c : Bytes) : Bool :=
  ct != 5 || (decodeRelayList c).isSome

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
  check (relayListContentOk m.contentType m.content)
  pure m

/-- Step 10: no record, or `sequence` greater than `last_sequence`. -/
def seqFresh (peers : Bytes → Option PeerRecord) (m : InnerMessage) : Bool :=
  match peers m.sender with
  | some r => decide (r.lastSequence < m.sequence)
  | none => true

/-- The Node Identifier for which `M` is a Revocation or Rotation message, if
    it is one: the Node Identifier of `ik` for the `suite` of the message. The
    message is not checked for validity (rule 1 is checked in step 11). -/
def retirementSubject (C : Crypto) (sup : Suite → Bool) (M : Bytes) : Option Bytes :=
  match decodeMessage sup M with
  | some msg =>
    match msg.body with
    | .revocation b => some (nodeId C msg.header.suite b.ik)
    | .rotation b => some (nodeId C msg.header.suite b.ik)
    | _ => none
  | none => none

/-- The exception of step 10: "unless `content_type` is Retirement Notice and
    `content` is a Retirement message for `sender`". -/
def noticeForSender (C : Crypto) (s : State) (m : InnerMessage) : Bool :=
  m.contentType == 4 && retirementSubject C s.supports m.content == some m.sender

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

/-! ## Retirement messages (spec "Revocation", "Rotation",
    "Processing a Retirement Message") -/

/-- "A Revocation is valid if and only if
    `Verify(ik, revocation_signed_data, signature)` succeeds." -/
def validRevocation (C : Crypto) (X : Suite) (b : RevocationBody) : Bool :=
  C.verify X b.ik (revocationSignedData X (nodeId C X b.ik)) b.signature

/-- Does a receiver with the supported suites `sup` support the suite whose
    byte value is `b`? (False for a value that is not a registered suite.) -/
def supportsByte (sup : Suite → Bool) (b : Nat) : Bool :=
  match Suite.ofByte b with
  | some ns => sup ns
  | none => false

/-- Condition 2 of the validity of a Rotation: "the length of `successor` is
    at most 16384 bytes". -/
def maxSuccessor : Nat := 16384

/-- "A Rotation is valid if and only if": (1) `new_suite` differs from
    `suite`, or `new_node_id` differs from `NodeID`; (2) the length of
    `successor` is at most 16384 bytes; and (3)
    `Verify(ik, rotation_signed_data, signature)` succeeds for `suite`. "None
    of these conditions depends on `new_suite`, which can be any value": the
    definition takes no set of supported suites. -/
def validRotation (C : Crypto) (X : Suite) (b : RotationBody) : Bool :=
  (b.newSuite != X.toByte || b.newNodeId != nodeId C X b.ik)
  && decide (b.successor.length ≤ maxSuccessor)
  && C.verify X b.ik
      (rotationSignedData X (nodeId C X b.ik) b.newSuite b.newNodeId (C.sha256 b.successor))
      b.signature

/-- "The successor of a valid Rotation is verified by a receiver if and only
    if the receiver supports `new_suite`, the length of `successor` is
    `Nik' + Nsig'`, `new_node_id` is the Node Identifier of `new_ik` for
    `new_suite`, and `Verify(new_ik, successor_signed_data, new_signature)`
    succeeds for `new_suite`." `sup` is the set of suites the receiver
    supports. "This check does not affect the validity of the Rotation." -/
def successorVerified (C : Crypto) (sup : Suite → Bool) (X : Suite) (b : RotationBody) : Bool :=
  match Suite.ofByte b.newSuite with
  | some ns =>
    sup ns &&
    match decodeSuccessor ns b.successor with
    | some sc =>
      b.newNodeId == nodeId C ns sc.newIk
      && C.verify ns sc.newIk
          (successorSignedData X (nodeId C X b.ik) b.newSuite b.newNodeId) sc.newSignature
    | none => false
  | none => false

/-- The Node Identifier `N` and the claim of a valid Retirement message body
    of suite `X`; `none` if the body is not a Revocation or Rotation, or is not
    valid. -/
def retClaim (C : Crypto) (X : Suite) : Body → Option (Bytes × RetClaim)
  | .revocation b =>
    if validRevocation C X b then some (nodeId C X b.ik, .revoke) else none
  | .rotation b =>
    if validRotation C X b then
      some (nodeId C X b.ik, .rotate b.newSuite b.newNodeId (C.sha256 b.successor))
    else none
  | _ => none

/-- A complete valid Retirement message of suite `X`, as read by a receiver
    that supports the suites `sup`: the bytes decode as a PQSM message (Outer
    Header, exact length), its `suite` is `X`, and it is a valid Revocation or
    Rotation. Returns `N` and the claim. The receiver's suites are used only
    to decode the Outer Header (`T9_validity_same_for_all`). -/
def parseRetirement (C : Crypto) (sup : Suite → Bool) (X : Suite) (M : Bytes) :
    Option (Bytes × RetClaim) := do
  let msg ← decodeMessage sup M
  check (msg.header.suite == X)
  retClaim C X msg.body

/-- Rules 1–3 of "Processing a Retirement Message", for a message received
    directly (`via = none`) or as the content of a Retirement Notice
    (`via = some sender`): (1) the message is valid, (2) it concerns the node,
    (3) it changes the status of `N`. Returns `N` and its new status. Changes
    no state. -/
def checkRetirement (C : Crypto) (s : State) (via : Option Bytes) (M : Bytes) :
    Option (Bytes × RetStatus) := do
  let r ← parseRetirement C s.supports s.suite M
  check (concernedBy C s via r.1)
  let st ← nextStatus r.2 (s.retired r.1)
  pure (r.1, st)

/-- "When it accepts a Retirement message, a node records the new status of
    `N`, considers every Fetch for `N` no longer outstanding, and discards
    every Bundle and Prekey Record of `N` that it holds". If `N` is the node's
    own Node Identifier, the node treats its identity private key as exposed
    (`ownExposed`). -/
def applyRetirement (C : Crypto) (now : Nat) (s : State) (N : Bytes) (st : RetStatus) : State :=
  { s with retired := fun n => if n = N then some st else s.retired n
           pendingFetches := s.pendingFetches.filter (fun n => n != N)
           bundles := s.bundles.filter (fun x => x.1 != N)
           own := if N = s.ownId C then some (ownExposed now s.own) else s.own }

/-- "informs the application of `N` and of its new status. If the status is
    rotated, this includes `new_suite` and `new_node_id`, and whether the
    successor is verified": is the successor of the Rotation message `M`
    verified by the node `s`? (False if `M` is not a Rotation message of the
    node's suite.) The node reports this for the Retirement message that it
    accepts, received directly or carried in a Retirement Notice. -/
def successorVerifiedIn (C : Crypto) (s : State) (M : Bytes) : Bool :=
  match decodeMessage s.supports M with
  | some msg =>
    match msg.body with
    | .rotation b => msg.header.suite == s.suite && successorVerified C s.supports s.suite b
    | _ => false
  | none => false

/-- "A node that did not support `new_suite` when it accepted a Rotation MAY
    verify the successor later, from any copy of a Rotation that agrees with
    the recorded status; this does not change the status." `M` is such a copy;
    the result is `some N` when `M` is a valid Rotation for `N` that agrees
    with the status recorded for `N` and whose successor the node verifies
    now. The function returns no state: nothing changes. -/
def verifyLater (C : Crypto) (s : State) (M : Bytes) : Option Bytes :=
  match parseRetirement C s.supports s.suite M with
  | some (N, .rotate ns nn h) =>
    if s.retired N = some (.rotated ns nn h) ∧ successorVerifiedIn C s M = true then some N
    else none
  | _ => none

/-- "Processing a Retirement Message" for a message of type 0x05 or 0x06.
    `none` = reject. Returns the new state, `N` and its new status (of which
    the application is informed). -/
def processRetirement (C : Crypto) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Bytes × RetStatus) :=
  (checkRetirement C s none M).map fun r => (applyRetirement C now s r.1 r.2, r.1, r.2)

/-- Step 11 for a Retirement Notice: `content` must be a Revocation or Rotation
    message with the same `suite` that the node accepts in its current state;
    rule 2 also holds when the Node Identifier of the carried message is the
    `sender` of the notice. `none` = reject; `some none` = not a Retirement
    Notice. -/
def noticeCheck (C : Crypto) (s : State) (m : InnerMessage) :
    Option (Option (Bytes × RetStatus)) :=
  if m.contentType = 4 then (checkRetirement C s (some m.sender) m.content).map some
  else some none

/-- Step 12: delete the one-time prekey, create or update the peer record and,
    for a Retirement Notice, apply the carried message as checked in step 11. -/
def acceptState (C : Crypto) (now : Nat) (s : State) (sb : SealedBody) (m : InnerMessage)
    (ret : Option (Bytes × RetStatus)) : State :=
  let s1 := { s with prekeys := deleteOneTime s.prekeys sb.prekeyKind sb.prekeyId
                     peers := updatePeers s.peers m.sender m.senderIk m.sequence }
  match ret with
  | some (N, st) => applyRetirement C now s1 N st
  | none => s1

/-- The node's limit on the rate of creation of new peer records (step 11),
    an implementation choice: `rl s now = true` means the limit is exceeded in
    state `s` at time `now`. -/
abbrev RateLimit := State → Nat → Bool

/-- "Receiving a Sealed Message", steps 1–12 in order, for the Sealed branch of
    step 2 (`type` = 0x01). `none` = reject. The Bundle branch of step 2 is
    `processBundle`, the Retirement branch is `processRetirement`; the dispatch
    is `receiveDetailed`. -/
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
  -- Step 10: the sender is not retired, unless the message is a Retirement
  -- Notice that carries a Retirement message for the sender; sequence
  -- freshness.
  check ((s.retired m.sender).isNone || noticeForSender C s m)
  check (seqFresh s.peers m)
  -- Step 11: Acknowledgment status.
  check (ackStatusOk m)
  -- Step 11 (cont.): the content of a Retirement Notice is a Retirement message
  -- of the same suite that the node accepts in its current state.
  let ret ← noticeCheck C s m
  -- Step 11 (cont.): rate limit on the creation of new peer records.
  check ((s.peers m.sender).isSome || !rl s now)
  -- Step 12: accept.
  pure (acceptState C now s sb m ret, ⟨h, body, sb, eh, pk, pt, m, ret⟩)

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

/-- 30 days, the bound on the `not_after` of a Prekey Record of either kind. -/
def maxSignedLifetime : Nat := 2592000

/-- 30 days, in seconds. -/
def thirtyDays : Nat := 2592000

/-- One day, in seconds. -/
def oneDay : Nat := 86400

/-- Two days, in seconds: how long a node keeps the private key of a
    one-time prekey after its `not_after` ("no later than two days after the
    prekey's `not_after`"). -/
def twoDays : Nat := 172800

/-- A Prekey Record is valid for `ik`/`nid` (spec "Prekey Records"): kind 0x01
    or 0x02, `not_after > now`, `not_after ≤ now + 2592000` (for both kinds),
    a valid KEM public key, and a verifying signature. -/
def validRecord (C : Crypto) (now : Nat) (s : Suite) (ik nid : Bytes) (r : PrekeyRecord) : Bool :=
  (r.kind == 1 || r.kind == 2) && decide (now < r.notAfter)
    && decide (r.notAfter ≤ now + maxSignedLifetime)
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
    Fetch, and `N` must not be retired. A Bundle carries no Node Identifier, so
    it is matched to the outstanding Fetch for
    `N = SHA256("PQSM-v1-node-id" || 0x00 || uint8(suite) || ik)`.
    On acceptance that Fetch is answered (one occurrence of `N` is removed)
    and the node holds the Bundle. Returns the new state, `N` and the Bundle. -/
def processBundle (C : Crypto) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Bytes × BundleBody) := do
  let msg ← decodeMessage (· == s.suite) M
  match msg.body with
  | .bundle b =>
    let N := nodeId C s.suite b.ik
    check (s.pendingFetches.contains N)
    check ((s.retired N).isNone)
    let b' ← validateBundle C now N s.suite M
    pure ({ s with pendingFetches := s.pendingFetches.erase N
                   bundles := s.bundles ++ [(N, b')] }, N, b')
  | _ => none

/-- What a node did with an accepted message. -/
inductive Event
  | sealed (a : Accepted)
  | bundle (N : Bytes) (b : BundleBody)
  /-- an accepted Revocation or Rotation message: `N` and its new status -/
  | retirement (N : Bytes) (st : RetStatus)

/-- A node receiving a byte string `M` at time `now` ("Receiving a Sealed
    Message", with the step-2 dispatch): steps 1 and 2, then the Bundle branch
    (`processBundle`) for type 0x04, the Retirement branch (`processRetirement`)
    for types 0x05 and 0x06, rejection for any other type except 0x01, and
    steps 3–12 (`receiveSealedDetailed`) for type 0x01. `none` = reject. -/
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
    else if h.type = .revocation ∨ h.type = .rotation then
      (processRetirement C now s M).map fun r => (r.1, .retirement r.2.1 r.2.2)
    else if h.type ≠ .sealed then none
    else (receiveSealedDetailed C rl now s M).map fun p => (p.1, .sealed p.2)

/-- What is delivered to the application (or the accepted Bundle, or the
    Node Identifier and new status of an accepted Retirement message). For a
    Retirement Notice the content delivered is the carried message; the status
    it produced is `Accepted.retirement`. -/
inductive Outcome
  | delivered (d : Delivery)
  | bundle (N : Bytes) (b : BundleBody)
  | retirement (N : Bytes) (st : RetStatus)

def Event.outcome : Event → Outcome
  | .sealed a => .delivered a.delivery
  | .bundle N b => .bundle N b
  | .retirement N st => .retirement N st

/-- `receive : State → Bytes → Option (State × Outcome)` (`none` = reject). -/
def receive (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) :
    Option (State × Outcome) :=
  (receiveDetailed C rl now s M).map fun p => (p.1, p.2.outcome)

/-- The state after processing `M` (unchanged on rejection). -/
def stepState (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes) : State :=
  match receiveDetailed C rl now s M with
  | some (s', _) => s'
  | none => s

/-- Sending a Fetch for node `N`: records it as outstanding. (The rule "A node
    MUST NOT send a Fetch for a revoked Node Identifier" is applied by
    `nodeOp`.) -/
def sendFetch (s : State) (N : Bytes) : State × Bytes :=
  ({ s with pendingFetches := N :: s.pendingFetches },
   encodeMessage ⟨⟨0x01, .fetch, s.suite, 0x00, 32⟩, .fetch ⟨N⟩⟩)

/-- "a node SHOULD consider a Fetch no longer outstanding after a local
    timeout". -/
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

/-- "A sender MUST NOT send a Sealed Message to a Node Identifier that is
    retired": `sendFromBundle`, refused (`none`) when `N` is retired. -/
def sendChecked (C : Crypto) (snd : State) (N : Bytes) (b : BundleBody) (ctype : Nat)
    (content rand : Bytes) : Option (State × Bytes) :=
  if (snd.retired N).isSome then none
  else some (sendFromBundle C snd N b ctype content rand)

/-! ## Honest Retirement messages (spec "Revocation", "Rotation") -/

/-- The Revocation message of suite `X` with body `b`; `body_length = Nik + Nsig`. -/
def revocationMessage (X : Suite) (b : RevocationBody) : Bytes :=
  encodeMessage ⟨⟨0x01, .revocation, X, 0x00, Nik X + Nsig X⟩, .revocation b⟩

/-- The Rotation message of suite `X` with body `b`;
    `body_length = Nik + 33 + Nsig + len(successor)`. -/
def rotationMessage (X : Suite) (b : RotationBody) : Bytes :=
  encodeMessage ⟨⟨0x01, .rotation, X, 0x00,
    Nik X + 33 + Nsig X + b.successor.length⟩, .rotation b⟩

/-- An honest Revocation of the identity key `(ikSk, ikPk)` of suite `X`:
    `signature = Sign(IK_sk, revocation_signed_data)`. -/
def buildRevocation (C : Crypto) (X : Suite) (ikSk ikPk : Bytes) : Bytes :=
  revocationMessage X ⟨ikPk, C.sign X ikSk (revocationSignedData X (nodeId C X ikPk))⟩

/-- The signature of the successor key `newSk` of suite `X'`, whose Node
    Identifier is `newNid`, by which it agrees to be the successor of the
    Node Identifier `nid` of suite `X`:
    `new_signature = Sign(NewIK_sk, successor_signed_data)`. -/
def signSuccessor (C : Crypto) (X : Suite) (nid : Bytes) (X' : Suite) (newSk newNid : Bytes) :
    Bytes :=
  C.sign X' newSk (successorSignedData X nid X'.toByte newNid)

/-- An honest Rotation of the identity key `(ikSk, ikPk)` of suite `X` to the
    successor of suite `X'` with identity public key `newPk`, given the
    signature `newSig` of the successor key (`signSuccessor`):
    `signature = Sign(IK_sk, rotation_signed_data)`,
    `successor = new_ik || new_signature`. "The holder of the successor key
    signs first; the retired key then signs data that includes the hash of the
    complete `successor` field." -/
def buildRotationWith (C : Crypto) (X : Suite) (ikSk ikPk : Bytes) (X' : Suite)
    (newPk newSig : Bytes) : Bytes :=
  rotationMessage X ⟨ikPk, X'.toByte, nodeId C X' newPk,
    C.sign X ikSk (rotationSignedData X (nodeId C X ikPk) X'.toByte (nodeId C X' newPk)
      (C.sha256 (newPk ++ newSig))),
    newPk ++ newSig⟩

/-- The `successor` field of an honest Rotation: `new_ik || new_signature`. -/
def honestSuccessor (C : Crypto) (X : Suite) (ikPk : Bytes) (X' : Suite) (newSk newPk : Bytes) :
    Bytes :=
  newPk ++ signSuccessor C X (nodeId C X ikPk) X' newSk (nodeId C X' newPk)

/-- An honest Rotation of the identity key `(ikSk, ikPk)` of suite `X` to the
    successor `(newSk, newPk)` of suite `X'`. -/
def buildRotation (C : Crypto) (X : Suite) (ikSk ikPk : Bytes) (X' : Suite)
    (newSk newPk : Bytes) : Bytes :=
  buildRotationWith C X ikSk ikPk X' newPk
    (signSuccessor C X (nodeId C X ikPk) X' newSk (nodeId C X' newPk))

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
