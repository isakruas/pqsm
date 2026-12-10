/-
  T5 for relays, relay lists and retrieval ("Relays and Prekey
  Distribution"), and delivery scenarios across relays, rate limits,
  successors, withheld batches and one-time prekeys in transit: closed
  theorems on the toy instance (`Toy.crypto`, which satisfies
  `Crypto.Correct`), proved by `decide` (evaluation by the kernel, no
  compiled code).
-/
import Pqsm.Theorems.ToySuite
import Pqsm.Theorems.Retrieval

namespace Pqsm
namespace Toy

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def a1 : RelayAddress := ⟨1, 443, [104]⟩
def a2 : RelayAddress := ⟨2, 5000, [105]⟩

/-- A Relay List content from `sender` (sequence `q + 1`) to key `k`,
    encrypted to its prekey `p`. -/
def relayListTo (q : Nat) (k : KeyState) (p : Prekey) (l : List RelayAddress) : Bytes :=
  (buildSealed crypto { sender with sequence := q } (nodeId crypto .s01 k.ikPk) p.kind p.prekeyId
    p.pk 5 (encodeRelayList l) []).2

/-- A Relay List content that is not a valid RelayList (count 0). -/
def badRelayList : Bytes :=
  (buildSealed crypto sender (nodeId crypto .s01 key1.ikPk) preSigned.kind preSigned.prekeyId
    preSigned.pk 5 [0, 0, 0, 0, 0, 0] []).2

def r0 : RNode := { n := twoKeys }
def S : Bytes := sender.ownId crypto

def isToRelay (a : RelayAddress) : Option RRes → Bool
  | some (.toRelay d _) => d == a
  | _ => false

/-- A Relay List accepted by key 1 sets the relay table; the node then sends
    a Fetch for the sender to a relay of the list and to no other relay; an
    invalid Relay List is rejected. -/
def relayListCheck : Option (List RelayAddress) × Bool × Bool × Bool :=
  let r1 := (r0.step crypto rl0 0 (.recv a2 (relayListTo 0 key1 preSigned [a1]))).1
  (r1.table.list S,
   isToRelay a1 (r1.step crypto rl0 1 (.fetch S a1)).2,
   (r1.step crypto rl0 1 (.fetch S a2)).2.isSome,
   (r0.step crypto rl0 0 (.recv a2 badRelayList)).2.isSome)

/-- T5 (relay lists, step 7, the sending rule of "Relays of a Node"). -/
theorem T5_relay_list_nonvacuous : relayListCheck = (some [a1], true, false, false) := by decide

/-- A relay at which key 1 published at time 0, holding nothing yet. -/
def N1 : Bytes := nodeId crypto .s01 key1.ikPk
def N2 : Bytes := nodeId crypto .s01 key2.ikPk
def relay0 : Relay :=
  ⟨fun s => s == .s01, fun s N =>
    if s = .s01 ∧ N = N1 then { RelayEntry.empty with lastPublish := some 0 } else RelayEntry.empty⟩

def m1 : Bytes := dataTo 0 key1 preSigned
def m2 : Bytes := dataTo 1 key1 preSigned
def chal : Bytes := List.replicate 32 9

def mailOf (R : Relay) (N : Bytes) : List Bytes := (R.store .s01 N).mail

def isBatch : Option ConnOut → Option Nat
  | some (.batch msgs _ k) => if msgs.length = k then some k else none
  | _ => none

def batchNo : Option ConnOut → Option Nat
  | some (.batch _ j _) => some j
  | _ => none

def isChallenge : Option ConnOut → Bool
  | some (.challenge _) => true
  | _ => false

def isClose : Option ConnOut → Bool
  | some .close => true
  | _ => false

/-- The relay stores `m1` (key 1 published there) and rejects a Sealed
    Message for key 2 (which never published there); key 1 retrieves:
    Retrieve Request, Challenge, Retrieve, batch of one message, Retrieval
    Ack, and the relay deletes it. The same Retrieve again on that connection
    is rejected (its Challenge was used) and closes it; a Retrieve naming another address is rejected; a
    Retrieve Request in a datagram that does not verify addresses gets no
    answer; the node accepts the retrieved message. -/
def retrievalCheck : List Bool :=
  let R1 := (relayStep crypto 1 relay0 m1).1
  let R1' := (relayStep crypto 1 R1 (dataTo 0 key2 pre2)).1
  let c0 : Conn := {}
  let x1 := connStep crypto [a1] .stream 2 chal R1' c0 (retrieveRequestMessage .s01 N1)
  let ret := retrieveMessage crypto .s01 key1.ikSk key1.ikPk a1 chal
  let x2 := connStep crypto [a1] .stream 3 chal x1.1 x1.2.1 ret
  let x3 := connStep crypto [a1] .stream 4 chal x2.1 x2.2.1 (retrievalAckMessage .s01 0)
  let x4 := connStep crypto [a1] .stream 4 chal x2.1 x2.2.1 ret
  let bad := retrieveMessage crypto .s01 key1.ikSk key1.ikPk a2 chal
  let x5 := connStep crypto [a1] .stream 3 chal x1.1 x1.2.1 bad
  let x6 := connStep crypto [a1] (.datagram false) 2 chal R1' c0 (retrieveRequestMessage .s01 N1)
  let nb := nodeBatch crypto rl0 5 a1 r0 [m1] 0 1
  [mailOf R1' N1 == [m1], mailOf R1' N2 == [], isChallenge x1.2.2, isBatch x2.2.2 == some 1,
   (mailOf x3.1 N1).length == 0, isClose x4.2.2, isClose x5.2.2, x6.2.2.isNone,
   nb.2.1.length == 1 && nb.2.2 == some 0 && batchNo x2.2.2 == some 0]

/-- T5 (storage rule, retrieval, Retrieval Ack, single use, relay address,
    transport rule, node side). -/
theorem T5_retrieval_nonvacuous :
    retrievalCheck = [true, true, true, true, true, true, true, true, true] := by decide

/-! ## Relay tables, relays in parallel, rate limits, successors -/

/-- The sender `S` sends its new relay list `[a2]` with sequence 2 to
    key 1, and its old one `[a1]`, with sequence 1, to key 2; the second
    arrives later. Both are accepted (each key has its own peer record for
    `S`), and the relay table keeps the newer list with its sequence. -/
def staleCheck : Option (List RelayAddress × Option Nat) × Bool × Bool :=
  let x1 := r0.step crypto rl0 0 (.recv a1 (relayListTo 1 key1 preSigned [a2]))
  let x2 := x1.1.step crypto rl0 0 (.recv a1 (relayListTo 0 key2 pre2 [a1]))
  (x2.1.table S, x1.2.isSome, x2.2.isSome)

/-- T5 ("Relays of a Node"): the relay table ends with the relay
    list of sequence 2, although the Relay List of sequence 1 is accepted
    after it, by the other identity key. -/
theorem T5_relay_table_keeps_newest : staleCheck = (some ([a2], some 2), true, true) := by decide

/-- Two relays of key 1 each hold one message of the same sender: `m1`
    (sequence 1) at relay A, `m2` (sequence 2) at relay B, as a sender does
    that uses another relay for its second message. The node retrieves at B
    first, then at A, and acknowledges both batches after processing them,
    as required: `m2` is accepted, `m1` is rejected (step 10), and both
    relays delete their message. The same two messages through one relay,
    in one batch in the order stored, are both accepted. -/
def reorderCheck : Nat × Nat × Option Nat × Option Nat × Nat :=
  let b := nodeBatch crypto rl0 0 a2 r0 [m2] 0 1
  let a := nodeBatch crypto rl0 0 a1 b.1 [m1] 0 1
  let one := nodeBatch crypto rl0 0 a1 r0 [m1, m2] 0 2
  (b.2.1.length, a.2.1.length, b.2.2, a.2.2, one.2.1.length)

/-- Limit ("Relays of a Node": "A node SHOULD send all its messages to `N`
    through the same relay, and use another relay of the list only when
    that relay does not answer: messages to one recipient through two
    relays can be retrieved in another order than they were sent, and the
    earlier one is then rejected"). Switching relays loses `m1`; through
    one relay both are accepted (`T14_one_relay_in_order`). -/
theorem Limit_relays_reorder_loss : reorderCheck = (1, 0, some 0, some 0, 2) := by decide

/-- A rate limit exceeded before time 3 and not after. -/
def rlEarly : RateLimit := fun _ t => decide (t < 3)

/-- A message from a new sender, rejected at time 2 only because the
    limit on new peer records is exceeded: the node sends no Retrieval Ack,
    so the relay keeps it. Retrieved again at time 3, it is accepted and the
    batch acknowledged; the same batch once more, at time 4, is rejected as
    a replay and acknowledged. -/
def rateCheck : List Bool :=
  let x := nodeBatch crypto rlEarly 2 a1 r0 [m1] 0 1
  let y := nodeBatch crypto rlEarly 3 a1 x.1 [m1] 0 1
  let z := nodeBatch crypto rlEarly 4 a1 y.1 [m1] 0 1
  [x.2.1.length == 0, x.2.2 == none, y.2.1.length == 1, y.2.2 == some 0,
   z.2.1.length == 0, z.2.2 == some 0]

/-- T5 (step 11 and "Retrieving Stored Messages"): a message rejected
    only because of the rate limit is retrieved again and accepted. -/
theorem T5_rate_limited_retrieved_again :
    rateCheck = [true, true, true, true, true, true] := by decide

/-- A Rotation of the sender to the successor of key `[8]`, of suite 0x01. -/
def succPk : Bytes := (crypto.sigKeyGen .s01 [8]).2
def senderRot : Bytes := buildRotation crypto .s01 [1] ikS .s01 [8] succPk
def succId : Bytes := nodeId crypto .s01 succPk

/-- The node has the Contact of `S` with `[a1]` and a peer record for
    `S` (key 1 accepted `m1`); it accepts the Rotation of `S`, whose
    successor is verified: the successor gets `[a1]` without a sequence, and
    a Fetch for it goes to `a1`. -/
def succCheck : Option (List RelayAddress × Option Nat) × Bool × Bool :=
  let r1 := (r0.step crypto rl0 0 (.contact ⟨.s01, S, [a1]⟩)).1
  let r2 := (r1.step crypto rl0 0 (.recv a1 m1)).1
  let x := r2.step crypto rl0 0 (.recv a1 senderRot)
  (x.1.table succId, x.2.isSome, isToRelay a1 (x.1.step crypto rl0 1 (.fetch succId a1)).2)

/-- T5 ("Relays of a Node", successor of a rotated peer): the verified
    successor inherits the relay list and a Fetch for it goes there. -/
theorem T5_successor_fetchable : succCheck = (some ([a1], none), true, true) := by decide

/-! ## Withheld batches and one-time prekeys in transit -/

/-- A second sender, unknown to the node. -/
def other : State := { sender with ikPk := pad 32 [1, 3], ikSk := [12] }

/-- A Data message from `other` (sequence 1) to key 1. -/
def m3 : Bytes :=
  (buildSealed crypto other N1 preSigned.kind preSigned.prekeyId preSigned.pk 1 (contentFor 1) []).2

/-- Key 1 retrieves at time 2 and gets
    batch 0, `[m1]`; it rejects `m1` only because of the limit and sends no
    Retrieval Ack. `m3` from another sender arrives; the relay pushes
    nothing while batch 0 waits; a Retrieval Ack naming batch 1 (no batch of
    the connection) is ignored. At time 3 the node retrieves on a new
    connection, gets `[m1, m3]` as batch 0 and accepts both. -/
def withheldCheck : List Bool :=
  let R1 := (relayStep crypto 1 relay0 m1).1
  let ret := retrieveMessage crypto .s01 key1.ikSk key1.ikPk a1 chal
  let x1 := connStep crypto [a1] .stream 2 chal R1 {} (retrieveRequestMessage .s01 N1)
  let x2 := connStep crypto [a1] .stream 2 chal x1.1 x1.2.1 ret
  let nb1 := nodeBatch crypto rlEarly 2 a1 r0 [m1] 0 1
  let R2 := (relayStep crypto 3 x2.1 m3).1
  let p := connPush R2 x2.2.1
  let x3 := connStep crypto [a1] .stream 3 chal R2 x2.2.1 (retrievalAckMessage .s01 1)
  let y1 := connStep crypto [a1] .stream 3 chal x3.1 {} (retrieveRequestMessage .s01 N1)
  let y2 := connStep crypto [a1] .stream 3 chal y1.1 y1.2.1 ret
  let nb3 := nodeBatch crypto rlEarly 3 a1 nb1.1 [m1, m3] 0 2
  [batchNo x2.2.2 == some 0, nb1.2.2 == none, p.2.isNone, mailOf x3.1 N1 == [m1, m3],
   x3.2.2.isNone, batchNo y2.2.2 == some 0, isBatch y2.2.2 == some 2, nb3.2.1.length == 2,
   nb3.2.2 == some 0]

/-- T5 ("Retrieving Stored Messages"): a batch without Retrieval Ack is
    kept and retrieved again. -/
theorem T5_withheld_ack_keeps_batch :
    withheldCheck = [true, true, true, true, true, true, true, true, true] := by decide

/-- A message to the one-time prekey
    of key 1 (`not_after` `T`), selected by the sender at `T - 1`, is
    accepted at `T` and at `T + 2 days - 1`, and rejected from `T + 2 days`
    on. -/
def otpGraceCheck : List Bool :=
  let T := 2000000000
  let otp : PrekeyRecord := ⟨2, 8, T, preOneTime.pk, []⟩
  let sp : PrekeyRecord := ⟨1, 7, T, preSigned.pk, []⟩
  let b : BundleBody := ⟨ikR, sp, 1, some otp⟩
  let r := selectPrekey sender N1 b
  let m := (buildSealed crypto sender N1 r.kind r.prekeyId r.prekeyPk 1 (contentFor 1) []).2
  [pruneBundle (T - 1) (N1, b) == some (N1, b), r == otp,
   (r0.step crypto rl0 T (.recv a1 m)).2.isSome,
   (r0.step crypto rl0 (T + twoDays - 1) (.recv a1 m)).2.isSome,
   (r0.step crypto rl0 (T + twoDays) (.recv a1 m)).2.isNone]

/-- T5 ("Prekeys": the private key is kept two days after `not_after`). -/
theorem T5_one_time_grace : otpGraceCheck = [true, true, true, true, true] := by decide

/-! ## A withheld batch and a new connection -/

/-- Batch 0 `[m1]` (sequence 1 of a new
    sender) is rejected at time 2 only because of the limit; the node sends
    no Retrieval Ack and closes the connection. `m2` (sequence 2, same
    sender) arrives; while batch 0 waits, the relay pushes nothing on the
    open connection, and nothing once it is closed. At time 3 the node
    retrieves on a new connection: batch 0 is `[m1, m2]`, in that order; it
    accepts both and acknowledges batch 0, and the relay deletes both. -/
def closeCheck : List Bool :=
  let R1 := (relayStep crypto 1 relay0 m1).1
  let ret := retrieveMessage crypto .s01 key1.ikSk key1.ikPk a1 chal
  let x1 := connStep crypto [a1] .stream 2 chal R1 {} (retrieveRequestMessage .s01 N1)
  let x2 := connStep crypto [a1] .stream 2 chal x1.1 x1.2.1 ret
  let nb1 := nodeBatch crypto rlEarly 2 a1 r0 [m1] 0 1
  let R2 := (relayStep crypto 3 x2.1 m2).1
  let pOpen := connPush R2 x2.2.1
  let pClosed := connPush R2 (connClose x2.2.1)
  let y1 := connStep crypto [a1] .stream 3 chal R2 {} (retrieveRequestMessage .s01 N1)
  let y2 := connStep crypto [a1] .stream 3 chal y1.1 y1.2.1 ret
  let nb2 := nodeBatch crypto rlEarly 3 a1 nb1.1 [m1, m2] 0 2
  let y3 := connStep crypto [a1] .stream 3 chal y2.1 y2.2.1 (retrievalAckMessage .s01 0)
  let again := connStep crypto [a1] .stream 3 chal y3.1 y3.2.1 (retrieveRequestMessage .s01 N1)
  [nb1.2.2 == none, pOpen.2.isNone, pClosed.2.isNone, mailOf R2 N1 == [m1, m2],
   (match y2.2.2 with | some (.batch msgs 0 2) => msgs == [m1, m2] | _ => false),
   nb2.2.1.length == 2, nb2.2.2 == some 0, mailOf y3.1 N1 == [], again.2.2.isNone]

/-- T5 ("Retrieving Stored Messages"): no push while a batch waits or
    after the connection is closed; the next connection gets every stored
    message in order. The last component: a Retrieve Request on a
    connection that retrieved is ignored. -/
theorem T5_withheld_then_new_connection :
    closeCheck = [true, true, true, true, true, true, true, true, true] := by decide

end Toy

end Pqsm
