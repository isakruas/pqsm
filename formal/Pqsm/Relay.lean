/-
  Relay model (spec "Relay Behavior", "Retirement Messages at a Relay").
-/
import Pqsm.Node

namespace Pqsm

/-- What a relay stores for one (suite, Node Identifier). -/
structure RelayEntry where
  ik : Bytes
  signedPrekey : Option PrekeyRecord
  oneTime : List PrekeyRecord
  /-- every one-time `prekey_id` stored for this node that the relay still
      remembers ("whose prekey_id it has never stored for that node before"),
      with the `not_after` of the record it was stored with (a relay "MAY
      forget the `prekey_id` of a one-time prekey after its `not_after`") -/
  everStored : List (Nat × Nat)
  /-- retirement status of this Node Identifier (`none` = active) -/
  retStatus : Option RetStatus := none
  /-- the Retirement messages that justify the status, as received: one
      Revocation, one Rotation, or the two Rotations that conflict; they are
      the relay's answer to a Fetch for this Node Identifier -/
  retMsgs : List Bytes := []
  /-- the Sealed Messages addressed to this Node Identifier that the relay
      stores until the node retrieves them -/
  mail : List Bytes := []
  /-- the time of the last Publish with a valid signed prekey for this Node
      Identifier that the relay accepted (the latest of them: a relay that
      receives Publish messages out of time order keeps the latest time) -/
  lastPublish : Option Nat := none
  deriving Inhabited

def RelayEntry.empty : RelayEntry := ⟨[], none, [], [], none, [], [], none⟩

/-- "a Node Identifier for which it has, in the last 30 days, accepted a
    Publish with a valid signed prekey" -/
def RelayEntry.publishedRecently (now : Nat) (e : RelayEntry) : Bool :=
  match e.lastPublish with
  | some t => decide (now < t + thirtyDays)
  | none => false

structure Relay where
  supported : Suite → Bool
  store : Suite → Bytes → RelayEntry

def Relay.update (R : Relay) (s : Suite) (n : Bytes) (e : RelayEntry) : Relay :=
  { R with store := fun s' n' => if s' = s ∧ n' = n then e else R.store s' n' }

/-- Store the valid one-time prekeys whose id was never stored, in order.
    (Records are processed one at a time, so a duplicate id inside the same
    Publish is stored only once — see the spec-issue report.) -/
def addOneTime (valid : PrekeyRecord → Bool) :
    List PrekeyRecord → List PrekeyRecord × List (Nat × Nat) →
      List PrekeyRecord × List (Nat × Nat)
  | [], acc => acc
  | r :: rs, (otps, ever) =>
    if valid r && !((ever.map (·.1)).contains r.prekeyId) then
      addOneTime valid rs (otps ++ [r], (r.prekeyId, r.notAfter) :: ever)
    else addOneTime valid rs (otps, ever)

/-- The signed-prekey rule: store the valid one if its `not_after` is later than
    that of the stored one (or none is stored). -/
def newSignedPrekey (valid : Bool) (old : Option PrekeyRecord) (new : PrekeyRecord) :
    Option PrekeyRecord :=
  if valid then
    match old with
    | some o => if o.notAfter < new.notAfter then some new else some o
    | none => some new
  else old

/-- A Publish. The relay rejects it (no change) when the Node Identifier is
    retired. -/
def relayPublish (C : Crypto) (now : Nat) (R : Relay) (s : Suite) (p : PublishBody) : Relay :=
  let nid := nodeId C s p.ik
  let e := R.store s nid
  if e.retStatus.isSome then R else
  let valid := validRecord C now s p.ik nid
  let sp := newSignedPrekey (valid p.signedPrekey) e.signedPrekey p.signedPrekey
  let r := addOneTime valid p.oneTimePrekeys (e.oneTime, e.everStored)
  R.update s nid { e with ik := p.ik, signedPrekey := sp, oneTime := r.1, everStored := r.2,
                          lastPublish := if valid p.signedPrekey then
                                           some (match e.lastPublish with
                                                 | some t => max t now
                                                 | none => now)
                                         else e.lastPublish }

/-- The Retirement messages a relay stores for `N` after it accepted the
    message `M` with claim `c`, when it stored `old` before: both Rotations
    when `N` is revoked by two Rotations that conflict, and the accepted
    message alone otherwise (the relay uses its permission to delete the
    Rotations of an `N` revoked by a Revocation). What it stores is then also
    its answer to a Fetch for `N`: "the Revocation, if it stores one for it,
    and otherwise the Rotation or the two Rotations that it stores for it". -/
def newRetMsgs (c : RetClaim) (status : Option RetStatus) (old : List Bytes) (M : Bytes) :
    List Bytes :=
  match c, status with
  | .rotate _ _ _, some (.rotated _ _ _) => old ++ [M]
  | _, _ => [M]

/-- A Revocation or Rotation message `M` of suite `s` with body `body`
    ("Retirement Messages at a Relay"). The relay rejects it (no change) if it
    is not valid or does not change the status of `N`. "A relay does not check
    whether the successor of a Rotation is verified": the relay's supported
    suites are not used here. Otherwise it records
    the new status, stores the message and deletes every Prekey Record of `N`.
    A conforming relay also deletes the Sealed Messages it stores for an `N`
    that becomes revoked (a SHOULD of the spec). -/
def relayRetire (C : Crypto) (R : Relay) (s : Suite) (body : Body) (M : Bytes) : Relay :=
  match retClaim C s body with
  | none => R
  | some (N, c) =>
    let e := R.store s N
    match nextStatus c e.retStatus with
    | none => R
    | some st =>
      R.update s N { e with signedPrekey := none, oneTime := [], retStatus := some st,
                            retMsgs := newRetMsgs c e.retStatus e.retMsgs M,
                            mail := if st = .revoked then [] else e.mail }

/-- The Bundle message bytes for the given body. -/
def bundleMessage (s : Suite) (b : BundleBody) : Bytes :=
  encodeMessage ⟨⟨0x01, .bundle, s, 0x00, ((bundleCodec s).enc b).length⟩, .bundle b⟩

/-- Fetch at time `now` for a Node Identifier that is not retired
    (`relayAnswer` is the complete rule). Expired one-time prekeys are deleted (SHOULD); their
    ids stay remembered (forgetting them is only a MAY). If the stored signed
    prekey is expired it is deleted and there is no answer ("stores no unexpired
    signed prekey"). Otherwise the answer contains ik, the signed prekey and,
    if any unexpired one is stored, one one-time prekey, which is removed. -/
def relayFetch (now : Nat) (R : Relay) (s : Suite) (n : Bytes) : Relay × Option BundleBody :=
  let e := R.store s n
  let fresh := e.oneTime.filter (fun r => decide (now < r.notAfter))
  match e.signedPrekey with
  | some sp =>
    if now < sp.notAfter then
      match fresh with
      | [] => (R.update s n { e with oneTime := [] }, some ⟨e.ik, sp, 0, none⟩)
      | o :: rest => (R.update s n { e with oneTime := rest }, some ⟨e.ik, sp, 1, some o⟩)
    else (R.update s n { e with signedPrekey := none, oneTime := fresh }, none)
  | none => (R.update s n { e with oneTime := fresh }, none)

/-- What a relay sends: the answer to a Fetch (a Bundle, or the Retirement
    messages stored for a retired Node Identifier), or a Sealed Message that it
    forwards towards its `receiver`. -/
inductive RelayOutput
  | bundle (b : BundleBody)
  | retirement (msgs : List Bytes)
  | forward (M : Bytes)

/-- A Fetch at time `now`: for a retired Node Identifier the answer is the
    stored Retirement messages, never a Bundle, and nothing changes; otherwise
    `relayFetch`. -/
def relayAnswer (now : Nat) (R : Relay) (s : Suite) (n : Bytes) : Relay × Option RelayOutput :=
  if (R.store s n).retStatus.isSome then (R, some (.retirement (R.store s n).retMsgs))
  else
    let r := relayFetch now R s n
    (r.1, r.2.map .bundle)

/-- Forwarding a Sealed Message, without regard to retirement: a relay rejects
    any message that does not decode (outer header, lengths, and in particular
    a Sealed Message whose `body_length` is less than
    `37 + Nenc + Nt + 45 + Nik + Nsig`), and forwards a Sealed Message
    unmodified towards its `receiver`. Returns (receiver, M). -/
def relayForward (R : Relay) (M : Bytes) : Option (Bytes × Bytes) :=
  match decodeMessage R.supported M with
  | some ⟨_, .sealed sb⟩ => some (sb.receiver, M)
  | _ => none

/-- A Sealed Message of suite `s` for `receiver` at a relay at time `now`.
    "A relay MUST reject a Sealed Message … whose `receiver` is not a Node
    Identifier for which it has accepted a Publish in the last 30 days". A
    conforming relay neither stores nor hands out a Sealed Message addressed
    to a revoked Node Identifier (a SHOULD NOT of the spec). Otherwise it
    stores the message unmodified for retrieval; the output `.forward M`
    records that it holds `M` for its `receiver` (it reaches the node only
    through retrieval, `Pqsm/Retrieval.lean`; a relay does not forward
    messages to other relays). -/
def relaySealed (now : Nat) (R : Relay) (s : Suite) (receiver M : Bytes) :
    Relay × Option RelayOutput :=
  let e := R.store s receiver
  if e.retStatus = some .revoked ∨ e.publishedRecently now = false then (R, none)
  else (R.update s receiver { e with mail := e.mail ++ [M] }, some (.forward M))

/-- One message received by a relay at time `now` over a stream transport, or
    over a datagram transport that verifies source addresses (see `relayRecv`
    for the general case). Returns the new relay state
    and what it sends, as (time, suite, node id, output): the answer to a
    Fetch, or a forwarded Sealed Message. Invalid messages (outer header,
    lengths, Publish kind rules, …)
    are rejected. -/
def relayStep (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) :
    Relay × Option (Nat × Suite × Bytes × RelayOutput) :=
  match decodeMessage R.supported M with
  | some ⟨h, .publish p⟩ => (relayPublish C now R h.suite p, none)
  | some ⟨h, .fetch f⟩ =>
    let r := relayAnswer now R h.suite f.nodeId
    (r.1, r.2.map fun b => (now, h.suite, f.nodeId, b))
  | some ⟨h, .revocation b⟩ => (relayRetire C R h.suite (.revocation b) M, none)
  | some ⟨h, .rotation b⟩ => (relayRetire C R h.suite (.rotation b) M, none)
  | some ⟨h, .sealed sb⟩ =>
    let r := relaySealed now R h.suite sb.receiver M
    (r.1, r.2.map fun b => (now, h.suite, sb.receiver, b))
  | _ => (R, none)

/-- How a message reached a relay (spec "Transport"): over a stream transport
    such as TCP, or in a datagram, over a transport that verifies source
    addresses (`verified = true`) or does not, such as UDP. -/
inductive Transport
  | stream
  | datagram (verified : Bool)

/-- "a datagram transport that does not verify source addresses" -/
def Transport.unverified : Transport → Bool
  | .datagram false => true
  | _ => false

/-- Does `M` decode as a Fetch at this relay? -/
def isFetch (sup : Suite → Bool) (M : Bytes) : Bool :=
  match decodeMessage sup M with
  | some ⟨_, .fetch _⟩ => true
  | _ => false

/-- One message received by a relay at time `now` over the transport `via`.
    "A relay MUST reject a Fetch that it receives over a datagram transport
    that does not verify source addresses": such a Fetch changes nothing and
    is not answered. Every other message is processed by `relayStep`. -/
def relayRecv (C : Crypto) (via : Transport) (now : Nat) (R : Relay) (M : Bytes) :
    Relay × Option (Nat × Suite × Bytes × RelayOutput) :=
  if via.unverified && isFetch R.supported M then (R, none) else relayStep C now R M

/-- "It MAY forget the `prekey_id` of a one-time prekey after its `not_after`":
    at time `now` the relay forgets, among the remembered ids whose `not_after`
    is before `now`, those that `sel` selects. -/
def relayForget (now : Nat) (sel : Suite → Bytes → Nat → Bool) (R : Relay) : Relay :=
  { R with store := fun s n =>
      let e := R.store s n
      { e with everStored := e.everStored.filter (fun x => !(sel s n x.1 && decide (x.2 < now))) } }

/-- Something that happens at a relay: a received message, or the relay
    forgetting one-time prekey ids. -/
inductive RelayEvent
  | msg (via : Transport) (now : Nat) (M : Bytes)
  | forget (now : Nat) (sel : Suite → Bytes → Nat → Bool)

def RelayEvent.time : RelayEvent → Nat
  | .msg _ now _ => now
  | .forget now _ => now

/-- Run a relay over a sequence of events; returns the final state and
    everything it sent (with the time), in order. -/
def relayRunE (C : Crypto) : Relay → List RelayEvent →
    Relay × List (Nat × Suite × Bytes × RelayOutput)
  | R, [] => (R, [])
  | R, .msg via now M :: rest =>
    let r := relayRecv C via now R M
    let t := relayRunE C r.1 rest
    (t.1, r.2.toList ++ t.2)
  | R, .forget now sel :: rest => relayRunE C (relayForget now sel R) rest

/-- Run a relay that never forgets over a trace of (time, message) pairs;
    returns the final state and everything it sent, in order. -/
def relayRunAll (C : Crypto) : Relay → List (Nat × Bytes) →
    Relay × List (Nat × Suite × Bytes × RelayOutput)
  | R, [] => (R, [])
  | R, (now, M) :: rest =>
    let r := relayStep C now R M
    let t := relayRunAll C r.1 rest
    (t.1, r.2.toList ++ t.2)

/-- The Bundle of an output, if it is one. -/
def bundleOut : Nat × Suite × Bytes × RelayOutput → Option (Nat × Suite × Bytes × BundleBody)
  | (now, s, n, .bundle b) => some (now, s, n, b)
  | _ => none

/-- Run a relay over a trace of (time, message) pairs; returns the final state
    and all Bundles sent (with the time they were sent), in order. -/
def relayRun (C : Crypto) (R : Relay) (tr : List (Nat × Bytes)) :
    Relay × List (Nat × Suite × Bytes × BundleBody) :=
  ((relayRunAll C R tr).1, (relayRunAll C R tr).2.filterMap bundleOut)

theorem relayRun_nil (C : Crypto) (R : Relay) : relayRun C R [] = (R, []) := rfl

theorem relayRun_cons (C : Crypto) (R : Relay) (now : Nat) (M : Bytes) (rest : List (Nat × Bytes)) :
    relayRun C R ((now, M) :: rest) =
      ((relayRun C (relayStep C now R M).1 rest).1,
       ((relayStep C now R M).2.bind bundleOut).toList
         ++ (relayRun C (relayStep C now R M).1 rest).2) := by
  simp only [relayRun, relayRunAll, List.filterMap_append]
  cases (relayStep C now R M).2 with
  | none => simp
  | some x => cases hx : bundleOut x <;> simp [hx]

theorem relayRecv_stream (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) :
    relayRecv C .stream now R M = relayStep C now R M := rfl

theorem relayRecv_verified (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) :
    relayRecv C (.datagram true) now R M = relayStep C now R M := rfl

/-- A run without forgetting, over a stream transport, is a run of message
    events. -/
theorem relayRunAll_eq_runE (C : Crypto) : ∀ (R : Relay) (tr : List (Nat × Bytes)),
    relayRunAll C R tr = relayRunE C R (tr.map fun x => .msg .stream x.1 x.2)
  | _, [] => rfl
  | R, (now, M) :: rest => by
    simp only [relayRunAll, List.map_cons, relayRunE, relayRecv_stream,
      relayRunAll_eq_runE C _ rest]

end Pqsm
