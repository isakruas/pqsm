/-
  The honest node as an actor (spec "Prekeys", "Sequence Numbers", "Sending a
  Sealed Message", "Retiring One's Own Identity Key", "Message Exchanges").

  `Pqsm/Node.lean` models what a node does with a received byte string. This
  file models everything else an honest node does: it generates prekeys,
  publishes them, sends Fetches, holds Bundles, sends Sealed Messages from the
  Bundles it holds, signs and sends Retirement messages, deletes keys, and
  answers accepted messages. `nodeStep` is one operation at a given time;
  `nodeRun` is a sequence of them. Each operation is refused (nothing is sent,
  nothing changes beyond the deletions that are due) when a MUST of the spec
  forbids it.
-/
import Pqsm.Receive

namespace Pqsm


/-- 29 days, in seconds: "MUST NOT give it a `not_after` more than 29 days in
    the future". -/
def twentyNineDays : Nat := 2505600

/-- Does the node still hold its identity private key? -/
def State.hasKey (s : State) : Bool :=
  match s.own with
  | some o => !o.keyDeleted
  | none => true

/-- Is `content` a complete Retirement message for the node's own Node
    Identifier ("a Retirement Notice that carries a Retirement message for that
    key")? -/
def ownNotice (C : Crypto) (s : State) (content : Bytes) : Bool :=
  match parseRetirement C (fun _ => true) s.suite content with
  | some (N, _) => N == s.ownId C
  | none => false

/-- May the node sign a Rotation? `believesExposed` is the node's own
    knowledge: "A node MUST NOT sign a Rotation for an identity key when it
    has reason to believe that the private key has been exposed". "From the
    moment it sends a Retirement message for an identity key to any party, or
    accepts one for it that it did not send, a node MUST NOT sign with that
    key … any Rotation". So the node signs a Rotation only while `own` is
    `none`. -/
def mayRotate (s : State) (believesExposed : Bool) : Bool :=
  !believesExposed && s.own.isNone

/-- `R` as a Retirement message for the node's own Node Identifier, with its
    claim, if it is one. -/
def ownMessageIn (C : Crypto) (s : State) (R : Bytes) : Option (RetClaim × Bytes) :=
  match parseRetirement C (fun _ => true) s.suite R with
  | some (N, c) => if N = s.ownId C then some (c, R) else none
  | none => none

/-- The Retirement message for the node's own Node Identifier that the node
    accepted with this event: the message itself, or the one carried in the
    Retirement Notice. The node did not send it
    (`T10_own_retirement_accepted`); it keeps it ("Node State": "and those
    that it has accepted"). -/
def acceptedOwn (C : Crypto) (s : State) (M : Bytes) : Event → Option (RetClaim × Bytes)
  | .retirement N _ => if N = s.ownId C then ownMessageIn C s M else none
  | .sealed a =>
    match a.retirement with
    | some (N, _) => if N = s.ownId C then ownMessageIn C s a.inner.content else none
    | none => none
  | .bundle _ _ => none

/-- Did the accepted message carry (directly, or in a Retirement Notice) a
    Revocation for the node's own Node Identifier? -/
def foreignRevocation (C : Crypto) (s : State) (M : Bytes) (e : Event) : Bool :=
  match acceptedOwn C s M e with
  | some (.revoke, _) => true
  | _ => false

/-- May the node send again the Rotation with claim (`ns`, `nn`, `h`) of which
    it kept a copy? "MUST NOT send a Rotation for that key other than the
    first Rotation that it sent for it, and MUST NOT send that one after it
    has sent or accepted a Revocation for the key". A node that accepted a
    Rotation for its own Node Identifier that it did not send may still do so
    ("it SHOULD send the copy that it kept again"). -/
def mayResendRotation (s : State) (ns : Nat) (nn h : Bytes) : Bool :=
  match s.own with
  | some o =>
    !o.sentRevocation && !s.acceptedRevocation && decide (o.successor = some (ns, nn, h))
  | none => false

/-- May the node send, in a Retirement Notice, the Retirement message `M` for
    its own Node Identifier, with claim `c`? A copy of a message that it has
    already sent, and so applied to its own state: a Revocation that it sent,
    or its first Rotation, under `mayResendRotation`. Or a Revocation that it
    accepted ("If the message is a Revocation, … the node MAY forward the
    Revocation"). Not a Rotation that it accepted. -/
def mayCopy (s : State) (c : RetClaim) (M : Bytes) : Bool :=
  match c, s.own with
  | .revoke, some o =>
    (decide ((RetClaim.revoke, M) ∈ s.sent) && o.sentRevocation)
      || decide ((RetClaim.revoke, M) ∈ s.accepted)
  | .rotate ns nn h, some _ =>
    decide ((RetClaim.rotate ns nn h, M) ∈ s.sent) && mayResendRotation s ns nn h
  | _, none => false

/-- May the node sign an Inner Message with this content? Before it retires
    its key: any, except a Retirement Notice that carries a Retirement message
    for its own key (the node sends such a message itself first, with
    `revoke` or `rotate`, which applies it to its own state). After: "MUST NOT
    sign with that key … any Inner Message other than a Retirement Notice
    that carries a Retirement message for that key", and that message is one
    that the node may send (`mayCopy`); in particular not a Rotation for its
    own key that it accepted ("The node does not send the Rotation that it
    accepted"). -/
def mayInner (C : Crypto) (s : State) (ctype : Nat) (content : Bytes) : Bool :=
  match parseRetirement C (fun _ => true) s.suite content with
  | some (N, c) => if ctype = 4 ∧ N = s.ownId C then mayCopy s c content else s.own.isNone
  | none => s.own.isNone

/-- "Before a node sends a Retirement message for its own identity key to any
    party, it applies the message to its own state: if the message changes the
    status of its own Node Identifier, the node records the new status,
    considers every Fetch for its own Node Identifier no longer outstanding,
    and discards every Bundle of its own that it holds. It does so for each
    Retirement message that it sends". `c` is the claim of the message that the
    node sends. (The node does not treat its key as exposed: that is for a
    message that it did not send.) -/
def recordOwn (C : Crypto) (s : State) (c : RetClaim) : State :=
  match nextStatus c (s.retired (s.ownId C)) with
  | some st =>
    { s with retired := fun n => if n = s.ownId C then some st else s.retired n
             pendingFetches := s.pendingFetches.filter (fun n => n != s.ownId C)
             bundles := s.bundles.filter (fun x => x.1 != s.ownId C) }
  | none => s

/-- A Bundle without its one-time prekey. -/
def stripOtp (b : BundleBody) : BundleBody := { b with hasOneTimePrekey := 0, oneTimePrekey := none }

/-- A held Bundle at time `now`: it is dropped when its signed prekey is no
    longer a valid signed prekey record (kind 0x01, `not_after` greater than
    now), and loses its one-time prekey when that one has expired. -/
def liveOtp (now : Nat) (b : BundleBody) : BundleBody :=
  match b.oneTimePrekey with
  | some o => if now < o.notAfter then b else stripOtp b
  | none => b

def pruneBundle (now : Nat) (x : Bytes × BundleBody) : Option (Bytes × BundleBody) :=
  if x.2.signedPrekey.kind = 1 ∧ now < x.2.signedPrekey.notAfter then some (x.1, liveOtp now x.2)
  else none

/-- The node's current signed prekey: the last one generated that has not been
    replaced. -/
def currentSigned (s : State) : Option Prekey :=
  (s.prekeys.filter fun p => p.kind == 1 && !(s.replaced.any fun r => r.1 == p.prekeyId)).getLast?

/-- Is the deletion of every prekey private key of a retired identity due?
    "MUST delete every prekey private key of that identity no later than 30
    days after it first sent a Retirement message for that key". -/
def State.prekeysDue (now : Nat) (s : State) : Bool :=
  match s.own with
  | some o => decide (o.since + thirtyDays ≤ now)
  | none => false

/-- The deletions that are due at time `now` (each is a MUST of the spec; the
    model deletes at the last moment that the spec allows):

    * the private key of a one-time prekey "no later than two days after the
      prekey's `not_after`";
    * the private key of a signed prekey "no later than 30 days after it
      replaced the prekey, and no later than 30 days after the prekey's
      `not_after`, whichever comes first";
    * every prekey private key of a retired identity "no later than 30 days
      after it first sent a Retirement message for that key";
    * the identity private key "no later than 30 days after it first sent a
      Retirement message for that key";
    * held Bundles that have expired. -/
def housekeep (now : Nat) (s : State) : State :=
  { s with
    prekeys :=
      if s.prekeysDue now then []
      else s.prekeys.filter fun p =>
        if p.kind = 1 then
          !(s.replaced.any fun r => r.1 == p.prekeyId && decide (r.2 + thirtyDays ≤ now))
            && decide (now < p.notAfter + thirtyDays)
        else decide (now < p.notAfter + twoDays)
    bundles := s.bundles.filterMap (pruneBundle now)
    own := s.own.map fun o =>
      if o.since + thirtyDays ≤ now then { o with keyDeleted := true } else o }

/-- The Prekey Record of a prekey, signed with the identity key. -/
def signRecord (C : Crypto) (s : State) (p : Prekey) : PrekeyRecord :=
  { kind := p.kind, prekeyId := p.prekeyId, notAfter := p.notAfter, prekeyPk := p.pk,
    signature := C.sign s.suite s.ikSk
      (prekeySignedData s.suite (s.ownId C) ⟨p.kind, p.prekeyId, p.notAfter, p.pk, []⟩) }

/-- `body_length` of a Publish with `count` one-time prekeys. -/
def publishBodyLength (X : Suite) (count : Nat) : Nat :=
  Nik X + 2 + (count + 1) * (13 + Npk X + Nsig X)

/-- The Publish message of suite `X` with body `p`. -/
def publishMessage (X : Suite) (p : PublishBody) : Bytes :=
  encodeMessage ⟨⟨0x01, .publish, X, 0x00, publishBodyLength X p.count⟩, .publish p⟩

/-- After a send that used the one-time prekey `r` of a Bundle, the Bundle no
    longer has it. -/
def stripUsed (r : PrekeyRecord) (b : BundleBody) : BundleBody :=
  if b.oneTimePrekey = some r then stripOtp b else b

/-- What an honest node can do. -/
inductive NodeOp
  /-- receive a byte string -/
  | recv (M : Bytes)
  /-- send a Fetch for `N` -/
  | fetch (N : Bytes)
  /-- "a node SHOULD consider a Fetch no longer outstanding after a local
      timeout" -/
  | dropFetch (N : Bytes)
  /-- discard the Bundles held for `N` -/
  | discard (N : Bytes)
  /-- forget the one-time prekeys encrypted to, after their `not_after` (MAY) -/
  | forgetUsed
  /-- generate a new signed prekey, which replaces the current one -/
  | genSigned (rand : Bytes) (notAfter : Nat)
  /-- generate a one-time prekey -/
  | genOneTime (rand : Bytes) (notAfter : Nat)
  /-- sign the Prekey Records of the current signed prekey and of the one-time
      prekeys with these ids, and send them in a Publish -/
  | publish (ids : List Nat)
  /-- send `content` of type `ctype` to `N`, from a Bundle held for `N` -/
  | send (N : Bytes) (ctype : Nat) (content rand : Bytes)
  /-- sign a Revocation and store it without sending it -/
  | presign
  /-- sign and send a Revocation (the one signed in advance if there is one) -/
  | revoke
  /-- sign and send a Rotation to the successor key pair of suite `ns` -/
  | rotate (ns : Suite) (newSk newPk : Bytes) (believesExposed : Bool)
  /-- send again the `i`-th Retirement message that the node sent, from the
      copy that it kept -/
  | resend (i : Nat)
  /-- sign, with this identity key, the `successor_signed_data` that makes this
      identity the successor of the identity (`X`, `nid`) -/
  | signSuccessor (X : Suite) (nid : Bytes)
  /-- delete the identity private key (SHOULD, once the notices are sent) -/
  | deleteKey
  /-- "After a Revocation, the node SHOULD delete every private key of that
      identity, including its prekey private keys" -/
  | wipe

/-- What an operation produces. -/
inductive NodeOut
  /-- an accepted message -/
  | event (e : Event)
  | fetch (M : Bytes)
  | forgot
  /-- a prekey was generated, with this kind and `prekey_id` -/
  | prekey (kind id : Nat)
  /-- a Publish, with the Prekey Records signed for it -/
  | publish (M : Bytes)
  /-- a Sealed Message for `N`, built from the held Bundle `b`, encrypted to
      the prekey of the record `r`, with this `sequence` -/
  | sealed (N : Bytes) (ctype : Nat) (content : Bytes) (b : BundleBody) (r : PrekeyRecord)
      (seq : Nat) (M : Bytes)
  | revocation (M : Bytes)
  /-- a Rotation with `new_suite` `ns` (the byte), `new_node_id` `nn` and
      `SHA256(successor)` `h` -/
  | rotation (ns : Nat) (nn h : Bytes) (M : Bytes)
  /-- a signature of this identity key over `successor_signed_data` -/
  | successorSig (X : Suite) (nid : Bytes) (sig : Bytes)

/-- The claim of the Retirement message for the node's own Node Identifier
    that an output sends: a Revocation, a Rotation, or a Sealed Message that
    carries one of them in a Retirement Notice. -/
def NodeOut.ownClaim (C : Crypto) (s : State) : NodeOut → Option RetClaim
  | .revocation _ => some .revoke
  | .rotation ns nn h _ => some (.rotate ns nn h)
  | .sealed _ ct c _ _ _ _ =>
    if ct = 4 then
      match parseRetirement C (fun _ => true) s.suite c with
      | some (N, cl) => if N = s.ownId C then some cl else none
      | none => none
    else none
  | _ => none

/-- One operation of an honest node at time `now`, in a state in which the
    deletions that are due have been done. A refused operation produces
    nothing and changes nothing. -/
def nodeOp (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    State × Option NodeOut :=
  match op with
  | .recv M =>
    -- the node keeps the Retirement messages that it accepts for its own
    -- identity key
    match receiveDetailed C rl now s M with
    | some (s', e) =>
      ({ s' with accepted := s.accepted ++ (acceptedOwn C s M e).toList }, some (.event e))
    | none => (s, none)
  | .fetch N =>
    -- "A node MUST NOT send a Fetch for a revoked Node Identifier"
    if s.retired N = some .revoked then (s, none)
    else ((sendFetch s N).1, some (.fetch (sendFetch s N).2))
  | .dropFetch N => (dropFetch s N, none)
  | .discard N => ({ s with bundles := s.bundles.filter fun x => x.1 != N }, none)
  | .forgetUsed => (forgetExpired s now, some .forgot)
  | .genSigned rand na =>
    -- "MUST NOT sign … any Prekey Record" after retiring: no new prekey either;
    -- `prekey_id` is a `uint32`, unique among all prekeys ever generated
    if s.own.isNone && decide (s.nextPrekeyId < 4294967296) && decide (now < na)
        && decide (na ≤ now + twentyNineDays) then
      ({ s with
          prekeys := s.prekeys ++
            [⟨1, s.nextPrekeyId, na, (C.kemKeyGen s.suite rand).2, (C.kemKeyGen s.suite rand).1⟩]
          replaced := ((s.prekeys.filter fun p => p.kind == 1).map fun p => (p.prekeyId, now))
            ++ s.replaced
          nextPrekeyId := s.nextPrekeyId + 1 }, some (.prekey 1 s.nextPrekeyId))
    else (s, none)
  | .genOneTime rand na =>
    -- "MUST NOT give one a `not_after` more than 29 days in the future"
    if s.own.isNone && decide (s.nextPrekeyId < 4294967296) && decide (now < na)
        && decide (na ≤ now + twentyNineDays) then
      ({ s with
          prekeys := s.prekeys ++
            [⟨2, s.nextPrekeyId, na, (C.kemKeyGen s.suite rand).2, (C.kemKeyGen s.suite rand).1⟩]
          nextPrekeyId := s.nextPrekeyId + 1 }, some (.prekey 2 s.nextPrekeyId))
    else (s, none)
  | .publish ids =>
    -- "MUST NOT sign … any Prekey Record", "MUST NOT publish prekeys of that
    -- identity"; `body_length` at most 65535 (SHOULD)
    match s.own, currentSigned s with
    | none, some sp =>
      let otps := s.prekeys.filter fun p => p.kind == 2 && ids.contains p.prekeyId
      if publishBodyLength s.suite otps.length ≤ 65535 then
        (s, some (.publish (publishMessage s.suite
          ⟨s.ikPk, signRecord C s sp, otps.length, otps.map (signRecord C s)⟩)))
      else (s, none)
    | _, _ => (s, none)
  | .send N ct content rand =>
    match s.bundles.find? fun x => x.1 == N with
    | some x =>
      -- the key is held; the content may be signed; "MUST NOT send a Sealed
      -- Message to a Node Identifier that is retired"; "MUST NOT send a
      -- `sequence` greater than 2^64 - 1"
      if s.hasKey && mayInner C s ct content && (s.retired N).isNone
          && decide (s.sequence + 1 < 18446744073709551616) then
        let r := selectPrekey s N x.2
        let out := sendFromBundle C s N x.2 ct content rand
        ({ out.1 with bundles :=
            if r.kind = 2 then s.bundles.map fun y => if y.1 == N then (y.1, stripUsed r y.2) else y
            else s.bundles },
         some (.sealed N ct content x.2 r (s.sequence + 1) out.2))
      else (s, none)
    | none => (s, none)
  | .presign =>
    if s.hasKey then
      ({ s with presigned := some (buildRevocation C s.suite s.ikSk s.ikPk) }, none)
    else (s, none)
  | .revoke =>
    match (match s.presigned with
           | some M => some M
           | none => if s.hasKey then some (buildRevocation C s.suite s.ikSk s.ikPk) else none) with
    | some M =>
      let t := recordOwn C s .revoke
      ({ t with own := some (match s.own with
                             | some o => { o with sentRevocation := true }
                             | none => { since := now, sentRevocation := true })
                sent := s.sent ++ [(.revoke, M)] },
       some (.revocation M))
    | none => (s, none)
  | .rotate ns newSk newPk believesExposed =>
    -- a Rotation to the retired identity itself is not valid (condition 1),
    -- so an honest node does not send one
    if mayRotate s believesExposed
        && (ns.toByte != s.suite.toByte || nodeId C ns newPk != s.ownId C) then
      let sig := signSuccessor C s.suite (s.ownId C) ns newSk (nodeId C ns newPk)
      let c : RetClaim := .rotate ns.toByte (nodeId C ns newPk) (C.sha256 (newPk ++ sig))
      let M := buildRotation C s.suite s.ikSk s.ikPk ns newSk newPk
      let t := recordOwn C s c
      ({ t with own := some { since := now,
                              successor := some (ns.toByte, nodeId C ns newPk,
                                                 C.sha256 (newPk ++ sig)) }
                sent := s.sent ++ [(c, M)] },
       some (.rotation ns.toByte (nodeId C ns newPk) (C.sha256 (newPk ++ sig)) M))
    else (s, none)
  | .resend i =>
    -- "To send its Rotation again, the node sends the copy that it kept"; the
    -- copy is applied to the node's own state again before it is sent
    match s.sent[i]? with
    | some (.revoke, M) =>
      let t := recordOwn C s .revoke
      ({ t with own := some (match s.own with
                             | some o => { o with sentRevocation := true }
                             | none => { since := now, sentRevocation := true }) },
       some (.revocation M))
    | some (.rotate ns nn h, M) =>
      if mayResendRotation s ns nn h then
        (recordOwn C s (.rotate ns nn h), some (.rotation ns nn h M))
      else (s, none)
    | none => (s, none)
  | .signSuccessor X nid =>
    -- "MUST NOT sign with that key … any `successor_signed_data`"
    if s.own.isNone then
      (s, some (.successorSig X nid (signSuccessor C X nid s.suite s.ikSk (s.ownId C))))
    else (s, none)
  | .deleteKey => ({ s with own := s.own.map fun o => { o with keyDeleted := true } }, none)
  | .wipe =>
    match s.own with
    | some o =>
      if o.sentRevocation || o.exposed then
        ({ s with prekeys := [], own := some { o with keyDeleted := true } }, none)
      else (s, none)
    | none => (s, none)

/-- One operation of an honest node at time `now`: the deletions that are due
    are done first (`housekeep`), then the operation (`nodeOp`). -/
def nodeStep (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    State × Option NodeOut :=
  nodeOp C rl now (housekeep now s) op

/-- A sequence of operations, each at a given time; returns the final state
    and everything produced, with the time. -/
def nodeRun (C : Crypto) (rl : RateLimit) : State → List (Nat × NodeOp) →
    State × List (Nat × NodeOut)
  | s, [] => (s, [])
  | s, (now, op) :: rest =>
    let r := nodeStep C rl now s op
    let t := nodeRun C rl r.1 rest
    (t.1, (r.2.map fun o => (now, o)).toList ++ t.2)

/-! ## Message exchanges (spec "Message Exchanges") -/

/-- The application, as far as answers are concerned. -/
structure App where
  /-- the payload stored for a `data_id`, if any -/
  lookup : Bytes → Option Bytes
  /-- whether the node acknowledges an accepted Data message with this
      content ("MAY"), and with which result: `some true` = Success,
      `some false` = Processing Error -/
  ack : Bytes → Option Bool

/-- The content of an Acknowledgment. -/
def ackContent (ackedSequence : Nat) (messageHash : Bytes) (status : Nat) : Bytes :=
  u64 ackedSequence ++ messageHash ++ u8 status

/-- The answer of a node to a received byte string `M`, given what it did with
    it (`none` = rejected): the recipient, the content type and the content of
    the Sealed Message to send, or `none` for no answer.

    * A Data Request is answered with a Data message whose `data_id` is the
      requested identifier, or with an Acknowledgment with status Not Found.
    * An accepted Data message may be answered with an Acknowledgment.
    * Nothing else is answered: not an Acknowledgment, not a Retirement
      Notice, not a Bundle or a Retirement message, not a rejected message.

    The answer goes to the `sender` of the accepted Inner Message; it is sent
    with `NodeOp.send`, from a Bundle of that sender (obtained with
    `NodeOp.fetch`), and is subject to the rules of `nodeStep`. -/
def respond (C : Crypto) (app : App) (M : Bytes) : Option Event → Option (Bytes × Nat × Bytes)
  | some (.sealed a) =>
    if a.inner.contentType = 3 then
      match app.lookup a.inner.content with
      | some payload => some (a.inner.sender, 1, a.inner.content ++ payload)
      | none => some (a.inner.sender, 2, ackContent a.inner.sequence (C.sha256 M) 2)
    else if a.inner.contentType = 1 then
      match app.ack a.inner.content with
      | some ok =>
        some (a.inner.sender, 2, ackContent a.inner.sequence (C.sha256 M) (if ok then 0 else 1))
      | none => none
    else none
  | _ => none

/-! ## Following successors (spec "Processing a Retirement Message", last paragraph) -/

/-- "An implementation that follows successors automatically MUST limit the
    number of Rotations it follows for one message, since a faulty node can
    sign Rotations that form a cycle." `table` gives the retirement table of
    each suite, and `ver` what the application was told: whether the successor
    of a rotated (suite, Node Identifier) is verified. Starting from (suite,
    Node Identifier) `x`, follow the recorded successors, at most `limit` of
    them; returns where it stopped and the number of Rotations followed. It
    stops at a successor that is not verified ("An application MUST NOT treat
    `new_node_id` as the successor of `N` unless the successor is verified"),
    and at one whose `new_suite` is not a suite. -/
def followSuccessors (table : Suite → Bytes → Option RetStatus) (ver : Suite → Bytes → Bool) :
    Nat → Suite × Bytes → (Suite × Bytes) × Nat
  | 0, x => (x, 0)
  | limit + 1, x =>
    match table x.1 x.2 with
    | some (.rotated ns nn _) =>
      match Suite.ofByte ns with
      | some S =>
        if ver x.1 x.2 then
          ((followSuccessors table ver limit (S, nn)).1,
           (followSuccessors table ver limit (S, nn)).2 + 1)
        else (x, 0)
      | none => (x, 0)
    | _ => (x, 0)

end Pqsm
