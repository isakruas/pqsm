/-
  Documented limitations: consequences of the rules that the spec states and
  keeps by design. Each `Limit_…` theorem shows that the behaviour follows
  from the rules as modelled in `Node.lean`, `Relay.lean` and `Owner.lean`.
  None of them is a defect: the spec text says so in each case (see the
  README, "Documented limitations").
-/
import Pqsm.Theorems.Exchange
import Pqsm.Theorems.Transport

namespace Pqsm

variable {C : Crypto} {rl : RateLimit}

/-! ## A Retirement Notice carries a message of the suite of the Sealed Message -/

/-- Spec "Inner Message": "The `suite` of the carried message MUST be the
    `suite` of the Sealed Message". Every accepted Retirement Notice carries a
    Retirement message whose `suite` is the suite of the Sealed Message, which
    is the suite of the receiving state. -/
theorem Limit_notice_has_suite_of_sealed_message {now : Nat} {s s' : State} {M : Bytes}
    {a : Accepted} (h : receiveDetailed C rl now s M = some (s', .sealed a))
    (h4 : a.inner.contentType = 4) :
    a.header.suite = s.suite ∧
    ∃ m, decodeMessage s.supports a.inner.content = some m ∧ m.header.suite = s.suite := by
  obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  obtain ⟨w, -⟩ := (headerCodec (· == s.suite)).sound _ _ _ hA.hdr
  rw [headerCodec_wf] at w
  obtain ⟨N, st, -, hc⟩ := T9_notice_checked h h4
  obtain ⟨c, hp, -, -⟩ := checkRetirement_some.mp hc
  obtain ⟨m, hd, hX, -⟩ := parseRetirement_some.mp hp
  exact ⟨by simpa using w.2.2.1, m, hd, hX⟩

/-- Documented in "Retiring One's Own Identity Key": "A successor that uses
    another suite cannot send it, since a Sealed Message has a single suite."
    Let `R` be a valid Retirement message of suite `X`, for example the
    Rotation of `N` to a successor of another suite. No Sealed Message of a
    suite other than `X` that carries `R` in a Retirement Notice is ever
    accepted. -/
theorem Limit_cross_suite_successor_cannot_notify {sup : Suite → Bool} {X : Suite}
    {R N : Bytes} {c : RetClaim} (hR : parseRetirement C sup X R = some (N, c))
    {now : Nat} {s s' : State} {M : Bytes} {a : Accepted} (hs : s.suite ≠ X)
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (h4 : a.inner.contentType = 4) :
    a.inner.content ≠ R := by
  intro he
  obtain ⟨-, m, hd, hm⟩ := Limit_notice_has_suite_of_sealed_message h h4
  obtain ⟨msg, hd', hX, -⟩ := parseRetirement_some.mp hR
  rw [he] at hd
  have e1 := ((decodeMessage_iff _ R m).mp hd).1
  have e2 := ((decodeMessage_iff _ R msg).mp hd').1
  rw [e1] at e2
  cases e2
  exact hs (hm.symm.trans hX)

-- `Limit_retired_sender_cannot_announce` is gone: step 10 now accepts a
-- Retirement Notice from a retired sender that carries a Retirement message
-- for that sender. What holds now is `T9_retired_sender_announces` and
-- `T9_retired_sender_announces_only` (`Theorems/SuiteNode.lean`).

/-! ## A retired identity cannot acknowledge -/

/-- Documented in "Retiring One's Own Identity Key": "It cannot acknowledge
    them, since the retired key signs no Acknowledgment." A node that has
    retired its identity key sends no Sealed Message other than a Retirement
    Notice: an Acknowledgment, a Data message or a Data Request is refused. -/
theorem Limit_retired_cannot_acknowledge (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (N : Bytes) (ct : Nat) (content rand : Bytes) (h : s.own ≠ none) (hct : ct ≠ 4) :
    (nodeStep C rl now s (.send N ct content rand)).2 = none := by
  have ho : (housekeep now s).own ≠ none := (housekeep_own now s).ne_none h
  simp only [nodeStep, nodeOp]
  split
  · split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact absurd (mayInner_spec hc.1.1.2 ho).1 hct
    · rfl
  · rfl

/-! ## Messages that arrive in another order -/

/-- Documented in "Transport" ("the message that arrives late is then
    rejected") and in "Security Considerations". If two Sealed Messages of one
    sender are accepted one after the other, the second has the greater
    `sequence`. So when the message that was sent first arrives second, it is
    rejected at step 10: PQSM has no reordering window. -/
theorem Limit_reordered_message_rejected {now now' : Nat} {s s1 s2 : State} {M M' : Bytes}
    {a a' : Accepted} (h : receiveDetailed C rl now s M = some (s1, .sealed a))
    (h' : receiveDetailed C rl now' s1 M' = some (s2, .sealed a'))
    (hs : a'.inner.sender = a.inner.sender) : a.inner.sequence < a'.inner.sequence := by
  obtain ⟨-, rfl⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h')
  have hf := hA.fresh
  simp only [seqFresh, acceptState_peers, updatePeers, hs, ↓reduceIte] at hf
  cases hp : s.peers a.inner.sender <;> simp [hp] at hf <;> exact hf

/-! ## A Fetch for a rotated Node Identifier -/

/-- Documented in "Processing a Bundle" ("a rejected message does not change
    this … a node SHOULD consider a Fetch no longer outstanding after a local
    timeout"). A node may send a Fetch for a rotated `N`. If the relay answers
    with the Rotation that the node already accepted, or with one that agrees
    with it, the answer is rejected (it does not change the status of `N`) and
    the Fetch stays outstanding until the local timeout. (The node MAY still
    verify the successor from that copy: `verifyLater`.) An outstanding Fetch for a retired `N` has no
    effect on what the node accepts: `N` concerns the node anyway, and every
    Bundle for `N` is rejected (`T9_no_bundle_once_retired`). -/
theorem Limit_fetch_for_rotated_ends_by_timeout {now : Nat} {s : State} {M N : Bytes} {ns : Nat}
    {nn hh : Bytes} (hst : s.retired N = some (.rotated ns nn hh))
    (hM : parseRetirement C s.supports s.suite M = some (N, .rotate ns nn hh)) :
    receive C rl now s M = none ∧ stepState C rl now s M = s ∧
    ∀ via, concernedBy C s via N = true := by
  have h := T9_same_rotation_rejected (rl := rl) (now := now) hst hM
  refine ⟨h, ?_, fun via => concernedBy_of_status via (by rw [hst]; simp)⟩
  unfold receive at h
  unfold stepState
  cases hx : receiveDetailed C rl now s M with
  | none => rfl
  | some p => rw [hx] at h; cases h

/-! ## An exposed prekey is used until it expires -/

/-- Documented in "Security Considerations", "Recovery from compromise":
    "confidentiality is therefore restored without any action, once the
    exposed prekeys have expired: until then, a sender can still be given an
    exposed prekey and encrypt to it", and in "Retiring One's Own Identity
    Key": "PQSM has no message to withdraw individual prekeys". Replacing a
    signed prekey does not withdraw the one it replaces: a relay that stores a
    signed prekey keeps it, and keeps handing it out, when the replacement
    does not have a later `not_after`. After the `not_after` of a prekey no
    honest node encrypts to it (`T10_sends_only_to_unexpired`). -/
theorem Limit_exposed_prekey_served_until_expiry (old new : PrekeyRecord)
    (h : new.notAfter ≤ old.notAfter) : newSignedPrekey true (some old) new = some old := by
  simp [newSignedPrekey, Nat.not_lt.mpr h]

/-! ## What sending its own Rotation again does at the other parties -/

/-- T10 (spec "The two Rotations conflict, so every party that received the
    other one then records the identity as revoked"). `R1` is the Rotation
    that the node sent first and sends again (`T10_first_rotation_resent`);
    (`ns2`, `nn2`, `h2`) is the claim of the Rotation that another party
    signed. A relay, and a node, whose recorded status of `N` is "rotated" by
    that other Rotation records `N` as revoked when it receives `R1`. (For
    both Rotations in any order and among any other messages:
    `T9_relay_conflict_always_revokes`, `T9_node_conflict_always_revokes`.) -/
theorem T10_resent_rotation_revokes_holders {C : Crypto} {rl : RateLimit} {X : Suite}
    {N R1 : Bytes} {ns1 ns2 : Nat} {nn1 nn2 h1 h2 : Bytes}
    (hne : ¬ (ns1 = ns2 ∧ nn1 = nn2 ∧ h1 = h2)) :
    (∀ (R : Relay) (t : Nat),
      parseRetirement C R.supported X R1 = some (N, .rotate ns1 nn1 h1) →
      (R.store X N).retStatus = some (.rotated ns2 nn2 h2) →
      ((relayStep C t R R1).1.store X N).retStatus = some .revoked) ∧
    (∀ (A : State) (t : Nat),
      parseRetirement C A.supports A.suite R1 = some (N, .rotate ns1 nn1 h1) →
      A.retired N = some (.rotated ns2 nn2 h2) →
      receive C rl t A R1 = some (applyRetirement C t A N .revoked, .retirement N .revoked) ∧
      (applyRetirement C t A N .revoked).retired N = some .revoked) := by
  refine ⟨fun R t p1 hst => ?_, fun A t p1 hst => ?_⟩
  · exact (relayStep_retire C t R R1 p1 (by rw [hst]; exact nextStatus_rotate_other hne)).1
  · exact T9_equivocation_revokes hst p1 hne

/-- T10 (spec "The node does not send the Rotation that it accepted: this
    would deliver the succession that it wants to cancel to parties that do
    not have it"; what the copy sent alone delivers to those parties). A
    relay, and a node that the identity concerns, with no status for `N`
    records `N` as rotated to the successor that the node itself named when it
    receives `R1`: these parties are left at the succession of the node, not
    at "revoked", and not at the succession that the other party signed. -/
theorem T10_resent_rotation_alone_gives_own_succession {C : Crypto} {rl : RateLimit} {X : Suite}
    {N R1 : Bytes} {ns1 : Nat} {nn1 h1 : Bytes} :
    (∀ (R : Relay) (t : Nat),
      parseRetirement C R.supported X R1 = some (N, .rotate ns1 nn1 h1) →
      (R.store X N).retStatus = none →
      ((relayStep C t R R1).1.store X N).retStatus = some (.rotated ns1 nn1 h1)) ∧
    (∀ (A : State) (t : Nat),
      parseRetirement C A.supports A.suite R1 = some (N, .rotate ns1 nn1 h1) →
      concernedBy C A none N = true → A.retired N = none →
      receive C rl t A R1 = some (applyRetirement C t A N (.rotated ns1 nn1 h1),
        .retirement N (.rotated ns1 nn1 h1))) := by
  refine ⟨fun R t p1 hst => ?_, fun A t p1 hc hst => ?_⟩
  · exact (relayStep_retire C t R R1 p1 (by rw [hst]; rfl)).1
  · exact T9_rules_complete (checkRetirement_some.mpr ⟨_, p1, hc, by rw [hst]; rfl⟩)

/-! ## A node that cannot cancel a succession that another party signed -/

/-- The case that "Processing a Retirement Message" states as "A node that can
    do neither has no means to cancel that succession": the node treats its
    identity private key as exposed, it can no longer sign a Revocation (the
    key is deleted), it holds no Revocation signed in advance and has sent
    none, and it has sent no Rotation of its own. -/
def OwnerWithoutMeans (s : State) : Prop :=
  (∃ o, s.own = some o ∧ o.exposed = true ∧ o.keyDeleted = true ∧ o.successor = none) ∧
    s.presigned = none ∧ ∀ M, (RetClaim.revoke, M) ∉ s.sent

/-- The Retirement messages and Sealed Messages among what a node produces. -/
def NodeOut.retiresOrSeals : NodeOut → Bool
  | .revocation _ => true
  | .rotation .. => true
  | .sealed .. => true
  | _ => false

theorem recv_presigned {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {e : Event} (h : receiveDetailed C rl now s M = some (s', e)) :
    s'.presigned = s.presigned := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N, b, rfl, hb⟩ | ⟨N, st, rfl, hr⟩
  · obtain ⟨-, rfl⟩ := receive_iff.mp hs
    unfold acceptState
    cases a.retirement with
    | none => rfl
    | some p => rfl
  · obtain ⟨rfl, -⟩ := processBundle_some hb
    rfl
  · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    rfl

theorem nodeOp_without_means_frame (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (op : NodeOp) (h : OwnerWithoutMeans s) :
    (nodeOp C rl now s op).1.presigned = none ∧
    ∀ M, (RetClaim.revoke, M) ∉ (nodeOp C rl now s op).1.sent := by
  obtain ⟨⟨o, ho, hx, hkd, hsucc⟩, hp, hs⟩ := h
  have hk : s.hasKey = false := by simp [State.hasKey, ho, hkd]
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e h
      have e1 := recv_presigned h
      have e2 := recv_sent h
      exact ⟨e1.trans hp, fun M hm => hs M (by rw [← e2]; exact hm)⟩
    · exact ⟨hp, hs⟩
  | fetch N => simp only [nodeOp]; split <;> exact ⟨hp, hs⟩
  | dropFetch N => exact ⟨hp, hs⟩
  | discard N => exact ⟨hp, hs⟩
  | forgetUsed => exact ⟨hp, hs⟩
  | genSigned rand na => simp only [nodeOp]; split <;> exact ⟨hp, hs⟩
  | genOneTime rand na => simp only [nodeOp]; split <;> exact ⟨hp, hs⟩
  | publish ids => simp only [nodeOp, ho]; exact ⟨hp, hs⟩
  | send N ct content rand =>
    simp only [nodeOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨hp, hs⟩
  | presign => simp only [nodeOp, hk, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp, hs⟩
  | revoke =>
    have hn : (nodeOp C rl now s .revoke) = (s, none) := by
      simp only [nodeOp, hp, hk, Bool.false_eq_true, ↓reduceIte]
    rw [hn]
    exact ⟨hp, hs⟩
  | rotate ns newSk newPk b =>
    have hm : mayRotate s b = false := by simp [mayRotate, ho]
    simp only [nodeOp, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hp, hs⟩
  | resend i =>
    simp only [nodeOp]
    split
    · rename_i M heq
      exact absurd (List.mem_of_getElem? heq) (hs M)
    · rename_i ns nn hh M heq
      have hm : mayResendRotation s ns nn hh = false := by
        simp [mayResendRotation, ho, hsucc]
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp, hs⟩
    · exact ⟨hp, hs⟩
  | signSuccessor X nid => simp only [nodeOp]; split <;> exact ⟨hp, hs⟩
  | deleteKey => exact ⟨hp, hs⟩
  | wipe =>
    simp only [nodeOp, ho]
    split <;> exact ⟨hp, hs⟩

theorem ownerWithoutMeans_step (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (op : NodeOp) (h : OwnerWithoutMeans s) :
    OwnerWithoutMeans (nodeStep C rl now s op).1 ∧
    ∀ out, (nodeStep C rl now s op).2 = some out → out.retiresOrSeals = false := by
  obtain ⟨⟨o, ho, hx, hkd, hsucc⟩, hp, hs⟩ := h
  obtain ⟨o1, ho1, -, hs1, hd1, hx1, -⟩ := housekeep_own now s o ho
  have hH : OwnerWithoutMeans (housekeep now s) :=
    ⟨⟨o1, ho1, hx1 hx, hd1 hkd, hs1.trans hsucc⟩, hp, hs⟩
  obtain ⟨o2, ho2, -, hs2, hd2, hx2, -⟩ := nodeStep_own C rl now s op o ho
  refine ⟨⟨⟨o2, ho2, hx2 hx, hd2 hkd, hs2.trans hsucc⟩,
    nodeOp_without_means_frame C rl now _ op hH⟩, ?_⟩
  intro out hout
  have hk : (housekeep now s).hasKey = false := by simp [State.hasKey, ho1, hd1 hkd]
  have h1 := T10_no_key_no_signature C rl now s op hk out hout
  have h2 := nodeStep_retired_out C rl now s op o ho out hout
  cases out with
  | sealed N ct c b r q M => exact h1.elim
  | revocation M =>
    rcases h1 with h1 | h1
    · rw [hp] at h1; cases h1
    · exact absurd h1 (hs M)
  | rotation ns nn hh M => exact absurd hsucc h2.2
  | _ => rfl

/-- Documented in "Processing a Retirement Message": "A node that can do
    neither has no means to cancel that succession, which is why a node signs
    a Revocation in advance". A node that treats its identity private key as
    exposed, has deleted it, holds no Revocation signed in advance, has sent
    none, and has sent no Rotation of its own (`OwnerWithoutMeans`) sends, in
    any sequence of operations, no Retirement message for its key and no
    Sealed Message. This is exactly the residual case: with the key it can
    send a Revocation (`T10_keyholder_revocation_sent`), with a Revocation
    signed in advance too (`T10_presigned_revocation_sent`), and with a
    Rotation of its own that it sent, it sends its copy again
    (`T10_exposed_owner_resends_own_rotation`). -/
theorem Limit_exposed_owner_without_means (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × NodeOp)) (s : State), OwnerWithoutMeans s →
    ∀ y ∈ (nodeRun C rl s ops).2, y.2.retiresOrSeals = false
  | [], _, _, y, hy => by simp [nodeRun] at hy
  | (now, op) :: rest, s, hS, y, hy => by
    rw [nodeRun_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    obtain ⟨h1, h2⟩ := ownerWithoutMeans_step C rl now s op hS
    rcases hy with ⟨out, hout, rfl⟩ | hy
    · exact h2 out hout
    · exact Limit_exposed_owner_without_means C rl rest _ h1 y hy

/-- The case of `Limit_exposed_owner_without_means` arises: a node that had
    not retired its key, holds no Revocation signed in advance and has sent
    none, accepts a Retirement message for its own Node Identifier (the state
    is then `applyRetirement …`), and then deletes its identity private key
    without having sent a Revocation. -/
theorem Limit_exposed_owner_without_means_reachable (C : Crypto) (rl : RateLimit) (now t : Nat)
    (s : State) (st : RetStatus) (hown : s.own = none) (hp : s.presigned = none)
    (hs : ∀ M, (RetClaim.revoke, M) ∉ s.sent) :
    OwnerWithoutMeans
      (nodeStep C rl t (applyRetirement C now s (s.ownId C) st) .deleteKey).1 := by
  refine ⟨?_, hp, hs⟩
  simp only [nodeStep, nodeOp, housekeep, applyRetirement, hown, ↓reduceIte, ownExposed,
    Option.map_some]
  split <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## The successor of a peer does not concern the node -/

/-- Documented in "Processing a Retirement Message": "A node records no status
    for a successor that it has not dealt with (rule 2), so the Retirement
    messages of the successor itself do not reach it in this way." A node has
    `N` rotated to the successor `N'` of its own suite, but no peer record,
    status, outstanding Fetch or Bundle for `N'`. A valid Retirement message
    for `N'`, received as a message of type 0x05 or 0x06, does not concern
    the node: it is rejected and nothing is recorded. With a Fetch for `N'`
    the node learns it (`T9_fetch_for_successor_learns`). -/
theorem Limit_successor_not_dealt_with {C : Crypto} {rl : RateLimit} {now : Nat} {s : State}
    {M N N' hh : Bytes} {c : RetClaim}
    (_hst : s.retired N = some (.rotated s.suite.toByte N' hh))
    (hn : s.concerned N' = false) (hown : N' ≠ s.ownId C) (hoi : N' ∉ s.ownIds)
    (hM : parseRetirement C s.supports s.suite M = some (N', c)) :
    receive C rl now s M = none ∧ stepState C rl now s M = s ∧ s.retired N' = none := by
  have hc : checkRetirement C s none M = none := by
    cases h : checkRetirement C s none M with
    | none => rfl
    | some r =>
      obtain ⟨N0, st⟩ := r
      obtain ⟨c0, hp, hcon, -⟩ := checkRetirement_some.mp h
      rw [hM] at hp
      cases hp
      rcases concernedBy_iff.mp hcon with h1 | h1 | h1
      · rw [hn] at h1; cases h1
      · rcases h1 with h1 | h1
        · exact absurd h1.2 hown
        · exact absurd h1 hoi
      · cases h1
  have hr : receive C rl now s M = none := by
    unfold receive
    rw [receiveDetailed_of_retirement hM]
    simp only [processRetirement, hc]
    rfl
  refine ⟨hr, ?_, ?_⟩
  · unfold receive at hr
    unfold stepState
    cases hx : receiveDetailed C rl now s M with
    | none => rfl
    | some p => rw [hx] at hr; cases hr
  · cases hret : s.retired N' with
    | none => rfl
    | some st => simp [State.concerned, hret] at hn

end Pqsm
