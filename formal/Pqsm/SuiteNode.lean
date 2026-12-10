/-
  The Node State split by suite (spec "Node State"):

  * for each suite in which the node has or has had an identity key: its own
    Node Identifiers, one retirement table, its outstanding Fetches and held
    Bundles, and the one-time prekeys that it has encrypted a message to
    (`SuiteNode`);
  * for each identity key: the key pair, prekeys, sequence counter, peer
    table, and the Retirement messages for that key that it has sent and
    accepted, with the time of the first (`KeyState`).

  "The node processes a Sealed Message with the state of the identity key
  that the message is addressed to (step 4), and any other message with the
  state of the suite of the message. It rejects a Bundle or a Retirement
  message of a suite in which it has never had an identity key."

  The processing rules themselves are those of `Node.lean` and `Owner.lean`,
  applied to the `State` that joins the state of one identity key with the
  state of its suite (`SuiteNode.view`). A node with one identity key is the
  special case of a `SuiteNode` with one key, whose view is an ordinary
  `State` (`peersElsewhere` and `ownIds` then add nothing).
-/
import Pqsm.Owner

namespace Pqsm

/-- The state of one identity key ("For each of its identity keys, a node
    holds"). After the per-key state of a retired key has been deleted, only
    its public key (standing for its Node Identifier, which the suite state
    keeps), its own retirement and the Retirement messages sent and accepted
    remain (`KeyState.remnant`). -/
structure KeyState where
  ikPk : Bytes
  ikSk : Bytes
  prekeys : List Prekey := []
  sequence : Nat := 0
  peers : Bytes → Option PeerRecord := fun _ => none
  own : Option OwnRet := none
  presigned : Option Bytes := none
  sent : List (RetClaim × Bytes) := []
  accepted : List (RetClaim × Bytes) := []
  nextPrekeyId : Nat := 0
  replaced : List (Nat × Nat) := []

/-- The state of one suite ("For each suite in which it has or has had an
    identity key, a node holds"). Every identity key that the node has or has
    had in the suite has an entry in `keys` (a deleted one as a remnant), so
    "its own Node Identifiers" are those of `keys` (`SuiteNode.ownIds`). -/
structure SuiteNode where
  suite : Suite
  /-- the other suites the node supports (used only for the successor check) -/
  otherSuites : Suite → Bool := fun _ => false
  /-- the retirement table, shared by all identity keys of the suite -/
  retired : Bytes → Option RetStatus := fun _ => none
  /-- outstanding Fetches -/
  pendingFetches : List Bytes := []
  /-- the Bundles that the node holds -/
  bundles : List (Bytes × BundleBody) := []
  /-- the one-time prekeys that it has encrypted a message to -/
  usedOneTime : List (Suite × Bytes × Nat × Nat) := []
  /-- the identity keys of the suite that the node has or has had -/
  keys : List KeyState := []

def KeyState.nid (C : Crypto) (X : Suite) (k : KeyState) : Bytes := nodeId C X k.ikPk

/-- "its own Node Identifiers: the Node Identifiers of every identity key of
    that suite that it has or has had". -/
def SuiteNode.ownIds (C : Crypto) (n : SuiteNode) : List Bytes :=
  n.keys.map (KeyState.nid C n.suite)

/-- Rule 2, first case: a peer record for `N` in the peer table of one of its
    identity keys of that suite. -/
def SuiteNode.peersAny (n : SuiteNode) (N : Bytes) : Bool :=
  n.keys.any fun k => (k.peers N).isSome

/-- The state of the identity key `k` together with the state of its suite:
    the `State` with which a message is processed. -/
def SuiteNode.view (C : Crypto) (n : SuiteNode) (k : KeyState) : State :=
  { suite := n.suite, ikPk := k.ikPk, ikSk := k.ikSk, prekeys := k.prekeys,
    sequence := k.sequence, peers := k.peers, pendingFetches := n.pendingFetches,
    usedOneTime := n.usedOneTime, otherSuites := n.otherSuites, retired := n.retired,
    bundles := n.bundles, own := k.own, presigned := k.presigned, sent := k.sent,
    accepted := k.accepted, nextPrekeyId := k.nextPrekeyId, replaced := k.replaced,
    peersElsewhere := n.peersAny, ownIds := n.ownIds C }

/-- The state of the suite alone, for a suite that the node supports without
    any identity key of it: no key (`ikPk` empty and `keyless`, so its Node
    Identifier is not one of the node's own), the shared fields of the suite. -/
def SuiteNode.suiteView (C : Crypto) (n : SuiteNode) : State :=
  { n.view C { ikPk := [], ikSk := [] } with keyless := true }

/-- The per-key part of a `State`. -/
def State.keyPart (s : State) : KeyState :=
  { ikPk := s.ikPk, ikSk := s.ikSk, prekeys := s.prekeys, sequence := s.sequence,
    peers := s.peers, own := s.own, presigned := s.presigned, sent := s.sent,
    accepted := s.accepted, nextPrekeyId := s.nextPrekeyId, replaced := s.replaced }

/-- Write back a processed view of the `i`-th key: its per-key part to that
    key, its per-suite part to the suite. -/
def SuiteNode.put (n : SuiteNode) (i : Nat) (s : State) : SuiteNode :=
  { n with retired := s.retired, pendingFetches := s.pendingFetches, bundles := s.bundles,
           usedOneTime := s.usedOneTime, keys := n.keys.set i s.keyPart }

/-- The `receiver` field of a Sealed Message: the 32 bytes after the Outer
    Header. -/
def sealedReceiver (M : Bytes) : Bytes := (M.drop 8).take 32

/-- The index of the identity key whose Node Identifier is `N`. -/
def SuiteNode.keyIndex (C : Crypto) (n : SuiteNode) (N : Bytes) : Option Nat :=
  n.keys.findIdx? fun k => k.nid C n.suite == N

/-- The state with which `M` is processed: for a Sealed Message (`type`
    0x01), that of the identity key that it is addressed to (step 4: none if
    `receiver` is not one of the node's own Node Identifiers); for any other
    message, that of the suite, which the view of any key gives (the first
    one, or `suiteView` if the node has no identity key in the suite). `none`
    also when the Outer Header is not valid (step 1). -/
def SuiteNode.stateFor (C : Crypto) (n : SuiteNode) (M : Bytes) : Option Nat :=
  match (headerCodec (· == n.suite)).dec M with
  | some (h, _) =>
    if h.type = .sealed then n.keyIndex C (sealedReceiver M)
    else some 0
  | none => none

/-- The Retirement message that an accepted message carries, with its Node
    Identifier: the message itself (type 0x05 or 0x06), or the content of a
    Retirement Notice. -/
def retirementOf (M : Bytes) : Event → Option (Bytes × Bytes)
  | .retirement N _ => some (N, M)
  | .sealed a => a.retirement.map fun r => (r.1, a.inner.content)
  | .bundle _ _ => none

/-- A Retirement message with its claim, as the node keeps it. -/
def withClaim (C : Crypto) (X : Suite) (R : Bytes) : Option (RetClaim × Bytes) :=
  (parseRetirement C (fun _ => true) X R).map fun r => (r.2, R)

/-- "A node that accepts such a message [a Retirement message for one of its
    own Node Identifiers] MUST treat the private key of that identity key as
    exposed, and stops using that key …, even if it has already deleted the
    key or the rest of its state", and keeps it among the Retirement messages
    that it accepted for that key. Only the key whose Node Identifier is `N`
    is touched. -/
def SuiteNode.noteAccepted (C : Crypto) (now : Nat) (n : SuiteNode) :
    Option (Bytes × Bytes) → SuiteNode
  | some (N, R) =>
    { n with keys := n.keys.map fun k =>
        if k.nid C n.suite = N then
          { k with own := some (ownExposed now k.own),
                   accepted := k.accepted ++ (withClaim C n.suite R).toList }
        else k }
  | none => n

/-- Receiving `M` with the state of the suite `n` ("Receiving a Sealed
    Message", step 2 and step 4, and "Node State"). The view's own handling
    of `own` is replaced by `noteAccepted`, which applies to whichever own key
    the accepted Retirement message is for. -/
def SuiteNode.recv (C : Crypto) (rl : RateLimit) (now : Nat) (n : SuiteNode) (M : Bytes) :
    Option (SuiteNode × Event) :=
  match n.stateFor C M with
  | none => none
  | some i =>
    match n.keys[i]? with
    | some k =>
      match receiveDetailed C rl now (n.view C k) M with
      | some (s', e) =>
        some ((n.put i { s' with own := k.own }).noteAccepted C now (retirementOf M e), e)
      | none => none
    | none =>
      -- "A node that supports a suite without having an identity key of it
      -- can thus fetch and process the Bundles and Retirement messages of
      -- that suite": only the shared fields change
      if n.keys = [] then
        match receiveDetailed C rl now (n.suiteView C) M with
        | some (s', e) => some (n.put 0 s', e)
        | none => none
      else none

/-- The deletions that are due at time `now`, for every identity key of the
    suite and for the held Bundles. -/
def SuiteNode.housekeep (C : Crypto) (now : Nat) (n : SuiteNode) : SuiteNode :=
  { n with bundles := n.bundles.filterMap (pruneBundle now),
           keys := n.keys.map fun k => (Pqsm.housekeep now (n.view C k)).keyPart }

/-- A Retirement Notice for a key "can be sent … with any other identity key
    of the same suite": the message that it carries is then under the rules of
    the key that it retires (`mayCopy` of that key). -/
def SuiteNode.othersAllow (C : Crypto) (n : SuiteNode) (k : KeyState) : NodeOp → Bool
  | .send _ ct content _ =>
    match parseRetirement C (fun _ => true) n.suite content with
    | some (N, c) =>
      n.keys.all fun kj =>
        !(ct = 4 ∧ N = kj.nid C n.suite ∧ N ≠ k.nid C n.suite) || mayCopy (n.view C kj) c content
    | none => true
  | _ => true

/-- Does the key still hold its identity private key? -/
def KeyState.hasKey (k : KeyState) : Bool :=
  match k.own with
  | some o => !o.keyDeleted
  | none => true

/-- What remains of the state of an identity key after the node deletes it:
    "the node MAY then delete the state of that identity key, except the
    Retirement messages listed above". -/
def KeyState.remnant (k : KeyState) : KeyState :=
  { ikPk := k.ikPk, ikSk := [], own := k.own, sent := k.sent, accepted := k.accepted }

/-- "The only exception is a retired identity key whose private keys have all
    been deleted". -/
def SuiteNode.mayForget (C : Crypto) (n : SuiteNode) (k : KeyState) : Bool :=
  (n.retired (k.nid C n.suite)).isSome && k.prekeys.isEmpty && !k.hasKey

def NodeOp.isRecv : NodeOp → Bool
  | .recv _ => true
  | _ => false

/-- What a node does with the state of one suite. -/
inductive SuiteOp
  /-- receive a byte string of this suite -/
  | recv (M : Bytes)
  /-- an operation with the `i`-th identity key (not a receive) -/
  | key (i : Nat) (op : NodeOp)
  /-- start to use a new identity key of the suite -/
  | addKey (ikSk ikPk : Bytes)
  /-- delete the state of the `i`-th identity key (MAY, when it is retired and
      its private keys are all deleted) -/
  | forgetKey (i : Nat)
  /-- send a Fetch for `N` with the state of the suite, with or without an
      identity key of it ("can thus fetch"); a Fetch carries no signature.
      "A node MUST NOT send a Fetch for a revoked Node Identifier". -/
  | fetch (N : Bytes)

/-- One step of the state of a suite at time `now`: the deletions that are
    due, then the operation. -/
def SuiteNode.step (C : Crypto) (rl : RateLimit) (now : Nat) (n : SuiteNode) :
    SuiteOp → SuiteNode × Option NodeOut
  | .recv M =>
    match (n.housekeep C now).recv C rl now M with
    | some (n', e) => (n', some (.event e))
    | none => (n.housekeep C now, none)
  | .key i op =>
    match (n.housekeep C now).keys[i]? with
    | some k =>
      if !op.isRecv && (n.housekeep C now).othersAllow C k op then
        ((n.housekeep C now).put i (nodeOp C rl now ((n.housekeep C now).view C k) op).1,
         (nodeOp C rl now ((n.housekeep C now).view C k) op).2)
      else (n.housekeep C now, none)
    | none => (n.housekeep C now, none)
  | .addKey sk pk =>
    if ((n.housekeep C now).ownIds C).contains (nodeId C n.suite pk) || nodeId C n.suite pk == zeroId
    then (n.housekeep C now, none)
    else ({ n.housekeep C now with keys := (n.housekeep C now).keys ++ [{ ikPk := pk, ikSk := sk }] },
          none)
  | .forgetKey i =>
    match (n.housekeep C now).keys[i]? with
    | some k =>
      if (n.housekeep C now).mayForget C k then
        ({ n.housekeep C now with keys := (n.housekeep C now).keys.set i k.remnant }, none)
      else (n.housekeep C now, none)
    | none => (n.housekeep C now, none)
  | .fetch N =>
    if (n.housekeep C now).retired N = some .revoked then (n.housekeep C now, none)
    else ({ n.housekeep C now with pendingFetches := N :: (n.housekeep C now).pendingFetches },
          some (.fetch (sendFetch ((n.housekeep C now).suiteView C) N).2))

/-- A sequence of steps, each at a given time. -/
def SuiteNode.run (C : Crypto) (rl : RateLimit) : SuiteNode → List (Nat × SuiteOp) →
    SuiteNode × List (Nat × NodeOut)
  | n, [] => (n, [])
  | n, (now, op) :: rest =>
    (((n.step C rl now op).1.run C rl rest).1,
     ((n.step C rl now op).2.map fun o => (now, o)).toList
       ++ ((n.step C rl now op).1.run C rl rest).2)

/-- A node with all its suites: "For each suite that it supports, a node
    holds" a `SuiteNode` (with no identity key, `keys = []`, for a suite in
    which it has none); `none` for a suite that it does not support. -/
structure PNode where
  suites : Suite → Option SuiteNode

/-- Receiving at the node: the message goes to the state of its `suite`;
    "It rejects a message of a suite that it does not support" (and a Sealed
    Message of a suite without identity key fails step 4). -/
def PNode.recv (C : Crypto) (rl : RateLimit) (now : Nat) (n : PNode) (M : Bytes) :
    Option (PNode × Event) :=
  match Suite.ofByte (M.getD 2 0).toNat with
  | some X =>
    match n.suites X with
    | some sn =>
      (sn.recv C rl now M).map fun r =>
        (⟨fun Y => if Y = X then some r.1 else n.suites Y⟩, r.2)
    | none => none
  | none => none

end Pqsm
