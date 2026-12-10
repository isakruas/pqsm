/-
  Relays of a node, Contacts, the relay table and retrieval (spec "Relay
  Addresses and Contacts", "Contacts", "Retrieval Messages", "Relays of a
  Node", "Relay Behavior", "Retrieving Stored Messages").

  * `RNode`: the state of one suite of a node (`SuiteNode`) with its relay
    table ("a relay table, mapping the Node Identifier of a peer to the relay
    list that the node knows for it") and the relays that answered with the
    Bundles that it holds. It is a layer over `SuiteNode`: the relay table is
    updated from what the suite accepts (step 12 for a Relay List content)
    and from Contacts, and it decides where the node sends its Fetches and
    Sealed Messages.
  * `KeyRelays`: the relay list of one identity key and the time at which it
    last published prekeys at each relay, current or removed.
  * `Conn`, `connStep`: the relay side of retrieval, per stream connection.
  * `retrieveMessage`, `nodeBatch`: the node side of retrieval.
-/
import Pqsm.SuiteNode
import Pqsm.Relay

namespace Pqsm

/-! ## Relay table and sending rule -/

/-- A relay table: for a Node Identifier, the relay list the node knows and
    the `sequence` of the Relay List content that it came from, if any ("a
    relay table, mapping the Node Identifier of a peer to the relay list that
    the node knows for it and to the `sequence` of the Relay List content
    that it came from, if any"). -/
abbrev RelayTable := Bytes → Option (List RelayAddress × Option Nat)

def RelayTable.set (t : RelayTable) (N : Bytes) (e : List RelayAddress × Option Nat) :
    RelayTable :=
  fun n => if n = N then some e else t n

/-- The `sequence` of the Relay List content recorded for `N`, if any. -/
def RelayTable.seq (t : RelayTable) (N : Bytes) : Option Nat := (t N).bind (·.2)

/-- The relay list recorded for `N`, if any. -/
def RelayTable.list (t : RelayTable) (N : Bytes) : Option (List RelayAddress) := (t N).map (·.1)

/-- Is a Relay List content from `N` with sequence `q` recorded: "if no Relay
    List content from `N` is recorded, or if its `sequence` is greater than
    that of the one recorded". -/
def RelayTable.newer (t : RelayTable) (N : Bytes) (q : Nat) : Bool :=
  match t.seq N with
  | some q0 => decide (q0 < q)
  | none => true

/-- The relay list of a Relay List content that a suite accepted (step 12),
    as (sender, relay list, sequence); `none` for every other event. Step 7
    checked that the content is a valid RelayList. -/
def relayListOf : Event → Option (Bytes × List RelayAddress × Nat)
  | .sealed a =>
    if a.inner.contentType = 5 then
      (decodeRelayList a.inner.content).map fun l => (a.inner.sender, l, a.inner.sequence)
    else none
  | _ => none

/-- An accepted Rotation in the event `e` of the received byte string `M`,
    received directly or carried in a Retirement Notice: (`N`, `new_node_id`,
    the Rotation message), when its `new_suite` is the suite `X` of the node
    state (the relay table of this model is kept per suite). -/
def rotationOf (X : Suite) (M : Bytes) : Event → Option (Bytes × Bytes × Bytes)
  | .retirement N (.rotated ns nn _) => if ns = X.toByte then some (N, nn, M) else none
  | .sealed a =>
    match a.retirement with
    | some (N, .rotated ns nn _) =>
      if a.inner.contentType = ctNotice ∧ ns = X.toByte then some (N, nn, a.inner.content)
      else none
    | _ => none
  | _ => none

/-- The relay table after an accepted event `e` of the byte string `M`:

    * a Relay List content from `S` with sequence `q` is recorded only if it
      is newer than the one recorded;
    * "when it accepts a Rotation for `N` whose successor is verified and has
      no relay list for the successor, the relay list of `N`, as the relay
      list of the successor, without a `sequence`". -/
def RelayTable.onEvent (C : Crypto) (v : State) (M : Bytes) (t : RelayTable) (e : Event) :
    RelayTable :=
  match relayListOf e with
  | some (S, l, q) => if t.newer S q then t.set S (l, some q) else t
  | none =>
    match rotationOf v.suite M e with
    | some (N, S', X) =>
      if successorVerifiedIn C v X = true ∧ t S' = none then
        match t N with
        | some (l, _) => t.set S' (l, none)
        | none => t
      else t
    | none => t

/-- Do two Bundles agree on what a sender uses of them: identity key, signed
    prekey, and the one-time prekey if the second one has one. -/
def sameBundle (b0 b : BundleBody) : Bool :=
  b0.ik == b.ik && b0.signedPrekey == b.signedPrekey &&
    (b.oneTimePrekey.isNone || b0.oneTimePrekey == b.oneTimePrekey)

/-- The relay that answered with a Bundle for `N` that agrees with `b`. -/
def findSource (src : List (Bytes × BundleBody × RelayAddress)) (N : Bytes) (b : BundleBody) :
    Option RelayAddress :=
  (src.find? fun x => x.1 == N && sameBundle x.2.1 b).map fun x => x.2.2

/-- The state of one suite of a node, with its relay table and the relays
    that answered with Bundles. -/
structure RNode where
  n : SuiteNode
  table : RelayTable := fun _ => none
  /-- (N, Bundle, relay that answered with it), for every accepted Bundle -/
  sources : List (Bytes × BundleBody × RelayAddress) := []

/-- What a node does, for one suite. -/
inductive ROp
  /-- the application gives a Contact -/
  | contact (c : Contact)
  /-- a byte string received from the relay at `src` (an answer to a Fetch,
      or a Sealed Message retrieved there) -/
  | recv (src : RelayAddress) (M : Bytes)
  /-- send a Fetch for `N` to the relay at `dst` -/
  | fetch (N : Bytes) (dst : RelayAddress)
  /-- any other operation of the suite (sending a Sealed Message with
      `.key i (.send ..)` included) -/
  | op (o : SuiteOp)
  /-- verify later the successor of a Rotation, from the copy `M` ("A node
      that did not support `new_suite` when it accepted a Rotation MAY verify
      the successor later") -/
  | verifyLater (M : Bytes)

/-- Where a node sends something: to a relay (`dst`), or no network
    destination in this model (an event to the application, Publish and
    Retirement messages, whose destinations are the relays of the key). -/
inductive RRes
  | toRelay (dst : RelayAddress) (o : NodeOut)
  | other (o : NodeOut)

def SuiteOp.routed : SuiteOp → Bool
  | .recv _ => true
  | .fetch _ => true
  | _ => false

/-- One step of the node at time `now`.

    * A Contact of this suite sets the relay list of its `node_id` ("the
      relay list of a Contact for `N` that the application gives it"); the
      recorded `sequence` stays (a Contact says nothing about it).
    * A received byte string is processed by the suite; an accepted Bundle is
      recorded with the relay it came from; the relay table changes by
      `RelayTable.onEvent` (a newer Relay List content, or the relay list of
      `N` for the verified successor of an accepted Rotation for `N`).
    * "To send to `N`, a node sends its Fetch for `N` to one or more relays of
      the relay list of `N` in its relay table": a Fetch only goes to a relay
      of that list; "A node that has no relay list for `N` cannot send to
      `N`".
    * "sends each Sealed Message to the relay that answered with the Bundle
      that it uses for that message": a Sealed Message goes to the relay that
      answered with that Bundle; without one, nothing is sent.
    * Verifying a successor later "changes no state other than the relay
      table": if the successor `S` of the Rotation recorded for `N` (of the
      suite of the node) is verified and the node has no relay list for
      `S`, it records that of `N` for it, without a sequence. -/
def RNode.step (C : Crypto) (rl : RateLimit) (now : Nat) (r : RNode) : ROp → RNode × Option RRes
  | .contact c =>
    if c.suite = r.n.suite then
      ({ r with table := r.table.set c.nodeId (c.relays, r.table.seq c.nodeId) }, none)
    else (r, none)
  | .recv src M =>
    match r.n.step C rl now (.recv M) with
    | (n', some (.event e)) =>
      let src' := match e with
        | .bundle N b => (N, b, src) :: r.sources
        | _ => r.sources
      ({ n := n', table := r.table.onEvent C (r.n.suiteView C) M e, sources := src' },
       some (.other (.event e)))
    | (n', _) => ({ r with n := n' }, none)
  | .fetch N dst =>
    match r.table N with
    | some (l, _) =>
      if l.contains dst then
        match r.n.step C rl now (.fetch N) with
        | (n', some o) => ({ r with n := n' }, some (.toRelay dst o))
        | (n', none) => ({ r with n := n' }, none)
      else (r, none)
    | none => (r, none)
  | .op o =>
    if o.routed then (r, none) else
    match r.n.step C rl now o with
    | (n', some (.sealed N ct c b pr q M)) =>
      match findSource r.sources N b with
      | some dst => ({ r with n := n' }, some (.toRelay dst (.sealed N ct c b pr q M)))
      | none => (r, none)
    | (n', some out) => ({ r with n := n' }, some (.other out))
    | (n', none) => ({ r with n := n' }, none)
  | .verifyLater M =>
    match verifyLater C (r.n.suiteView C) M with
    | some N =>
      match r.n.retired N with
      | some (.rotated ns nn _) =>
        if ns = r.n.suite.toByte ∧ r.table nn = none then
          match r.table N with
          | some (l, _) => ({ r with table := r.table.set nn (l, none) }, none)
          | none => (r, none)
        else (r, none)
      | _ => (r, none)
    | none => (r, none)

def RNode.run (C : Crypto) (rl : RateLimit) : RNode → List (Nat × ROp) → RNode × List (Nat × RRes)
  | r, [] => (r, [])
  | r, (now, op) :: rest =>
    (((r.step C rl now op).1.run C rl rest).1,
     ((r.step C rl now op).2.map fun o => (now, o)).toList ++ ((r.step C rl now op).1.run C rl rest).2)

/-! ## The relays of one identity key -/

/-- The relay list of one identity key, and for each relay at which it
    published prekeys the time at which it last did. -/
structure KeyRelays where
  list : List RelayAddress
  lastPub : RelayAddress → Option Nat := fun _ => none
  /-- the time of the last retrieval at each relay -/
  lastRet : RelayAddress → Option Nat := fun _ => none

inductive KeyRelayOp
  /-- publish prekeys at the relay `a` -/
  | publish (a : RelayAddress)
  /-- add `a` to the relay list ("publishes prekeys at a relay before it adds
      the relay to a relay list"): refused if it has not published there -/
  | add (a : RelayAddress)
  /-- remove `a` from the relay list -/
  | remove (a : RelayAddress)
  /-- retrieve the messages stored at `a` -/
  | retrieve (a : RelayAddress)

def KeyRelays.step (now : Nat) (k : KeyRelays) : KeyRelayOp → KeyRelays
  | .publish a =>
    { k with lastPub := fun x => if x = a then some (match k.lastPub a with
                                                     | some t => max t now
                                                     | none => now) else k.lastPub x }
  | .add a => if (k.lastPub a).isSome && !k.list.contains a then { k with list := k.list ++ [a] } else k
  | .remove a => { k with list := k.list.filter (· != a) }
  | .retrieve a =>
    { k with lastRet := fun x => if x = a then some (match k.lastRet a with
                                                     | some t => max t now
                                                     | none => now) else k.lastRet x }

def KeyRelays.run : KeyRelays → List (Nat × KeyRelayOp) → KeyRelays
  | k, [] => k
  | k, (now, op) :: rest => (k.step now op).run rest

/-- The relays at which the node must retrieve at time `now`: those of its
    relay list, and every relay that it removed, "until 30 days after it last
    published prekeys there, and at least once after that moment": while
    `now` is less than 30 days after its last Publish there, or no retrieval
    there happened at or after that moment. -/
def KeyRelays.mustRetrieve (now : Nat) (k : KeyRelays) (a : RelayAddress) : Bool :=
  k.list.contains a ||
    match k.lastPub a with
    | some t =>
      decide (now < t + thirtyDays) ||
        !(match k.lastRet a with
          | some u => decide (t + thirtyDays ≤ u)
          | none => false)
    | none => false

/-! ## Retrieval, relay side -/

/-- One stream connection at a relay. -/
structure Conn where
  /-- the last Challenge sent on this connection, not used by a Retrieve:
      suite and Node Identifier of the Retrieve Request, challenge, time -/
  chal : Option (Suite × Bytes × Bytes × Nat) := none
  /-- the Node Identifier whose messages the connection retrieves -/
  session : Option (Suite × Bytes) := none
  /-- the batches sent and not yet acknowledged: (batch number, messages) -/
  pending : List (Nat × List Bytes) := []
  /-- the Sealed Messages sent on this connection -/
  sent : List Bytes := []
  /-- the number of the next batch -/
  next : Nat := 0
  closed : Bool := false

inductive ConnOut
  | challenge (c : Bytes)
  /-- Sealed Messages, then a Retrieval End with `batch` and `count` -/
  | batch (msgs : List Bytes) (batch count : Nat)
  | close

/-- 60 seconds. -/
def challengeWindow : Nat := 60

/-- Step 4 of "Retrieving Stored Messages": the checks of a Retrieve `b` of
    suite `s`, on a connection whose last unused Challenge is `ch`, at a relay
    whose own addresses are `own`. -/
def retrieveOk (C : Crypto) (own : List RelayAddress) (now : Nat) (R : Relay) (s : Suite)
    (b : RetrieveBody) : Option (Suite × Bytes × Bytes × Nat) → Bool
  | some (s', N, ch, t) =>
    s' == s && decide (now < t + challengeWindow) && nodeId C s b.ik == N && own.contains b.relay
      && (R.store s N).retStatus != some .revoked
      && C.verify s b.ik (retrieveSignedData s N ch b.relay) b.signature
  | none => false

/-- The relay deletes the messages of an acknowledged batch. -/
def deleteBatch (R : Relay) (s : Suite) (N : Bytes) (batch : List Bytes) : Relay :=
  R.update s N { R.store s N with mail := (R.store s N).mail.filter (fun m => !batch.contains m) }

/-- One message `M` received at time `now` on the connection `c`, over the
    transport `via`, at a relay whose own addresses are `own`; `rand` is the
    32 random bytes of a new challenge.

    * A Retrieve Request or a Retrieve over a datagram transport that does
      not verify source addresses is rejected (spec "Transport").
    * A Retrieve Request is answered with a Challenge, new for each one.
    * A Retrieve that passes the checks of step 4 is answered with the stored
      Sealed Messages and a Retrieval End with `batch` 0; the challenge is
      used. Otherwise the relay closes the connection.
    * "A connection is used for one retrieval: a relay ignores a Retrieve
      Request on a connection on which a Retrieve has been accepted" (a
      Retrieve then has no Challenge to answer, and is rejected by step 4).
    * A Retrieval Ack deletes the messages of the batch of the connection
      with that number; one that names no batch of the connection, or one
      already deleted, is ignored. -/
def connStep (C : Crypto) (own : List RelayAddress) (via : Transport) (now : Nat) (rand : Bytes)
    (R : Relay) (c : Conn) (M : Bytes) : Relay × Conn × Option ConnOut :=
  if c.closed then (R, c, none) else
  match decodeMessage R.supported M with
  | some ⟨h, .retrieveRequest N⟩ =>
    if via.unverified || c.session.isSome then (R, c, none)
    else (R, { c with chal := some (h.suite, N, rand, now) }, some (.challenge rand))
  | some ⟨h, .retrieve b⟩ =>
    if via.unverified then (R, c, none)
    else if retrieveOk C own now R h.suite b c.chal then
      let N := nodeId C h.suite b.ik
      let batch := (R.store h.suite N).mail
      (R, { c with chal := none, session := some (h.suite, N), pending := [(0, batch)],
                   sent := batch, next := 1 },
       some (.batch batch 0 batch.length))
    else (R, { c with chal := none, closed := true }, some .close)
  | some ⟨_, .retrievalAck k⟩ =>
    match c.session with
    | some (s, N) =>
      match c.pending.find? (fun x => x.1 == k) with
      | some (_, b) =>
        (deleteBatch R s N b, { c with pending := c.pending.filter (fun x => x.1 != k) }, none)
      | none => (R, c, none)
    | none => (R, c, none)
  | _ => (R, c, none)

/-- "On the same connection, the relay MAY then send Sealed Messages that
    arrive later, as further batches, numbered 1, 2 and so on, each followed
    by its Retrieval End. A batch contains only messages that the relay has
    not yet sent on this connection, and the relay sends a batch only after
    it has received the Retrieval Ack of the previous one." -/
def connPush (R : Relay) (c : Conn) : Conn × Option ConnOut :=
  match c.session with
  | some (s, N) =>
    if c.closed || !c.pending.isEmpty then (c, none) else
    let batch := (R.store s N).mail.filter fun m => !c.sent.contains m
    ({ c with pending := c.pending ++ [(c.next, batch)], sent := c.sent ++ batch,
              next := c.next + 1 },
     some (.batch batch c.next batch.length))
  | none => (c, none)

/-- The node closes the connection ("A node that does not send the Retrieval
    Ack of a batch … closes the connection"). -/
def connClose (c : Conn) : Conn := { c with closed := true }

/-! ## Retrieval, node side -/

/-- The Retrieve that the node sends with the identity key `(sk, pk)` of suite
    `s`, over the challenge `ch` of the relay that it reached at `addr`. -/
def retrieveBody (C : Crypto) (s : Suite) (sk pk : Bytes) (addr : RelayAddress) (ch : Bytes) :
    RetrieveBody :=
  ⟨pk, addr, C.sign s sk (retrieveSignedData s (nodeId C s pk) ch addr)⟩

def retrieveMessage (C : Crypto) (s : Suite) (sk pk : Bytes) (addr : RelayAddress) (ch : Bytes) :
    Bytes :=
  let b := retrieveBody C s sk pk addr ch
  encodeMessage ⟨⟨0x01, .retrieve, s, 0x00, ((retrieveCodec s).enc b).length⟩, .retrieve b⟩

def retrievalAckMessage (s : Suite) (batch : Nat) : Bytes :=
  encodeMessage ⟨⟨0x01, .retrievalAck, s, 0x00, 4⟩, .retrievalAck batch⟩

def retrieveRequestMessage (s : Suite) (N : Bytes) : Bytes :=
  encodeMessage ⟨⟨0x01, .retrieveRequest, s, 0x00, 32⟩, .retrieveRequest N⟩

/-- No limit on the creation of new peer records. -/
def noLimit : RateLimit := fun _ _ => false

/-- The node rejects the byte string `M` from `src` "only because its limit
    on the creation of new peer records was exceeded" (step 11): it rejects
    it, and accepts it without that limit. -/
def RNode.rateOnly (C : Crypto) (rl : RateLimit) (now : Nat) (r : RNode) (src : RelayAddress)
    (M : Bytes) : Bool :=
  (r.step C rl now (.recv src M)).2.isNone && (r.step C noLimit now (.recv src M)).2.isSome

/-- The node processes the messages of a batch in order; the flag says
    whether it rejected one of them only because of its rate limit. -/
def RNode.runBatch (C : Crypto) (rl : RateLimit) (now : Nat) (src : RelayAddress) :
    RNode → List Bytes → RNode × List (Nat × RRes) × Bool
  | r, [] => (r, [], false)
  | r, M :: rest =>
    let x := r.step C rl now (.recv src M)
    let y := x.1.runBatch C rl now src rest
    (y.1, (x.2.map fun o => (now, o)).toList ++ y.2.1, r.rateOnly C rl now src M || y.2.2)

/-- The node receives a batch from the relay at `src` and its Retrieval End
    with `batch` = `num` and `count`: "After it has processed them, the node
    sends a Retrieval Ack whose `batch` is that of the Retrieval End"; the
    result is the `batch` of that Ack, if it sends one. It processes every message of the batch, in
    order, then acknowledges; if the count is not the number of messages
    received, it sends no Retrieval Ack. "A node SHOULD NOT send the
    Retrieval Ack of a batch in which it rejected a message only because its
    limit on the creation of new peer records was exceeded": then it sends
    none either, and retrieves the batch again later. -/
def nodeBatch (C : Crypto) (rl : RateLimit) (now : Nat) (src : RelayAddress) (r : RNode)
    (batch : List Bytes) (num count : Nat) : RNode × List (Nat × RRes) × Option Nat :=
  let x := r.runBatch C rl now src batch
  (x.1, x.2.1, if batch.length = count ∧ x.2.2 = false then some num else none)

end Pqsm
