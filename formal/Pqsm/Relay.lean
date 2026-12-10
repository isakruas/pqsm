/-
  Relay model (spec "Relay Behavior").
-/
import Pqsm.Node

namespace Pqsm

/-- What a relay stores for one (suite, Node Identifier). -/
structure RelayEntry where
  ik : Bytes
  signedPrekey : Option PrekeyRecord
  oneTime : List PrekeyRecord
  /-- every one-time `prekey_id` ever stored for this node ("whose prekey_id it
      has never stored for that node before") -/
  everStored : List Nat
  deriving Inhabited

def RelayEntry.empty : RelayEntry := ⟨[], none, [], []⟩

structure Relay where
  supported : Suite → Bool
  store : Suite → Bytes → RelayEntry

def Relay.update (R : Relay) (s : Suite) (n : Bytes) (e : RelayEntry) : Relay :=
  { R with store := fun s' n' => if s' = s ∧ n' = n then e else R.store s' n' }

/-- Store the valid one-time prekeys whose id was never stored, in order.
    (Records are processed one at a time, so a duplicate id inside the same
    Publish is stored only once — see the spec-issue report.) -/
def addOneTime (valid : PrekeyRecord → Bool) :
    List PrekeyRecord → List PrekeyRecord × List Nat → List PrekeyRecord × List Nat
  | [], acc => acc
  | r :: rs, (otps, ever) =>
    if valid r && !(ever.contains r.prekeyId) then
      addOneTime valid rs (otps ++ [r], r.prekeyId :: ever)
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

def relayPublish (C : Crypto) (now : Nat) (R : Relay) (s : Suite) (p : PublishBody) : Relay :=
  let nid := nodeId C s p.ik
  let e := R.store s nid
  let valid := validRecord C now s p.ik nid
  let sp := newSignedPrekey (valid p.signedPrekey) e.signedPrekey p.signedPrekey
  let r := addOneTime valid p.oneTimePrekeys (e.oneTime, e.everStored)
  R.update s nid ⟨p.ik, sp, r.1, r.2⟩

/-- The Bundle message bytes for the given body. -/
def bundleMessage (s : Suite) (b : BundleBody) : Bytes :=
  encodeMessage ⟨⟨0x01, .bundle, s, 0x00, ((bundleCodec s).enc b).length⟩, .bundle b⟩

/-- Fetch at time `now`. Expired one-time prekeys are deleted (SHOULD); their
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

/-- Forwarding a Sealed Message: a relay rejects any message that does not decode
    (outer header, lengths, and in particular a Sealed Message whose
    `body_length` is less than `37 + Nenc + Nt + 45 + Nik + Nsig`), and forwards
    a Sealed Message unmodified towards its `receiver`. Returns (receiver, M). -/
def relayForward (R : Relay) (M : Bytes) : Option (Bytes × Bytes) :=
  match decodeMessage R.supported M with
  | some ⟨_, .sealed sb⟩ => some (sb.receiver, M)
  | _ => none

/-- One message received by a relay at time `now`. Returns the new relay state
    and, for an answered Fetch, the (time, suite, node id, Bundle) sent back.
    Invalid messages (outer header, lengths, Publish kind rules, …) are
    rejected. Sealed Messages are forwarded unchanged (not modelled: they do
    not touch relay storage). -/
def relayStep (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) :
    Relay × Option (Nat × Suite × Bytes × BundleBody) :=
  match decodeMessage R.supported M with
  | some ⟨h, .publish p⟩ => (relayPublish C now R h.suite p, none)
  | some ⟨h, .fetch f⟩ =>
    let r := relayFetch now R h.suite f.nodeId
    (r.1, r.2.map fun b => (now, h.suite, f.nodeId, b))
  | _ => (R, none)

/-- Run a relay over a trace of (time, message) pairs; returns the final state
    and all Bundles sent (with the time they were sent), in order. -/
def relayRun (C : Crypto) : Relay → List (Nat × Bytes) →
    Relay × List (Nat × Suite × Bytes × BundleBody)
  | R, [] => (R, [])
  | R, (now, M) :: rest =>
    let r := relayStep C now R M
    let t := relayRun C r.1 rest
    (t.1, r.2.toList ++ t.2)

end Pqsm
