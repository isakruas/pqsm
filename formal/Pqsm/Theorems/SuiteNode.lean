/-
  What the node remembers about its own retirement (former defects X and Z),
  and the Node State split by suite (`Pqsm/SuiteNode.lean`): one retirement
  table, one set of outstanding Fetches and held Bundles, and one record of
  the one-time prekeys used, for all the identity keys of a suite (former
  findings A1, A2, B1, B2; see the README).
-/
import Pqsm.Theorems.Limits
import Pqsm.SuiteNode

namespace Pqsm

variable {C : Crypto} {rl : RateLimit}

/-! ## T10.12 (former X): the rule on the node's Rotation is decided by its Node State -/

-- `T10_resend_decided_by_node_state` (in `Theorems/Owner.lean`) is the
-- general statement: in every reachable state, what `resend` sends is a
-- function of the messages sent and accepted. Below is the scenario of the
-- former defect X.

/-- The two runs that a node could not tell apart before "Node State" listed
    the accepted messages. A node has sent its Rotation `R1`. If it then
    accepts a conflicting Rotation `M2`, it may send `R1` again (and the SHOULD
    of "Processing a Retirement Message" applies); if it accepts a Revocation
    `M3` instead, it records `M3` among the accepted messages and may not. -/
theorem T10_resend_after_conflict_or_revocation {now t : Nat} {s : State}
    {M2 M3 R1 : Bytes} {o : OwnRet} {i ns ns' : Nat} {nn nn' h h' : Bytes}
    (ho : s.own = some o) (hs : o.successor = some (ns, nn, h)) (hr : o.sentRevocation = false)
    (ha : s.acceptedRevocation = false)
    (hst : s.retired (s.ownId C) = some (.rotated ns nn h))
    (hi : s.sent[i]? = some (.rotate ns nn h, R1))
    (hM2 : parseRetirement C s.supports s.suite M2 = some (s.ownId C, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h))
    (hM3 : parseRetirement C s.supports s.suite M3 = some (s.ownId C, .revoke)) :
    (nodeStep C rl now s (.recv M2)).1.accepted = s.accepted ++ [(.rotate ns' nn' h', M2)] ∧
    (nodeStep C rl now s (.recv M3)).1.accepted = s.accepted ++ [(.revoke, M3)] ∧
    (nodeStep C rl t (nodeStep C rl now s (.recv M2)).1 (.resend i)).2
      = some (.rotation ns nn h R1) ∧
    (nodeStep C rl t (nodeStep C rl now s (.recv M3)).1 (.resend i)).2 = none := by
  have h2 := nodeStep_recv_conflicting_rotation (rl := rl) (now := now) hst hM2 hne
  have h3 := (nodeStep_recv_own_revocation (rl := rl) (now := now) hM3 (by rw [hst]; simp)
    (Or.inr (by rw [hst]; rfl))).1
  refine ⟨by rw [h2], by rw [h3], ?_, ?_⟩
  · exact (T10_exposed_owner_resends_own_rotation (rl := rl) (now := now) (t := t)
      ho hs hr ha hst hi hM2 hne).2.1
  · rw [h3]
    have hacc : (housekeep t { applyRetirement C now (housekeep now s) ((housekeep now s).ownId C)
        .revoked with accepted := s.accepted ++ [(.revoke, M3)] }).acceptedRevocation = true := by
      show hasRevocation (s.accepted ++ [(.revoke, M3)]) = true
      rw [hasRevocation_append]; simp [hasRevocation]
    have hm := mayResendRotation_accepted hacc ns nn h
    have hi3 : (housekeep t { applyRetirement C now (housekeep now s) ((housekeep now s).ownId C)
        .revoked with accepted := s.accepted ++ [(.revoke, M3)] }).sent[i]?
        = some (.rotate ns nn h, R1) := hi
    simp only [nodeStep, nodeOp, hi3, hm, Bool.false_eq_true, ↓reduceIte]

/-! ## Helpers -/

/-- A status to which the claim `c` has been joined is not changed by `c`. -/
theorem nextStatus_after_join (st : Option RetStatus) (c : RetClaim) :
    nextStatus c (joinStatus st c) = none := by
  rw [nextStatus_none_iff, joinStatus_idem]

/-- A Retirement message whose claim the state has already recorded for `N`
    is rejected, whoever carries it (rule 3). -/
theorem checkRetirement_recorded {b : State} {via : Option Bytes} {M N : Bytes} {c : RetClaim}
    (hn : nextStatus c (b.retired N) = none)
    (hp : parseRetirement C b.supports b.suite M = some (N, c)) :
    checkRetirement C b via M = none := by
  cases h : checkRetirement C b via M with
  | none => rfl
  | some r =>
    obtain ⟨N', st⟩ := r
    obtain ⟨c', hp', -, hn'⟩ := checkRetirement_some.mp h
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    rw [hn] at hn'
    cases hn'

/-! ## T10.14 (former Z): which Rotations a node signs, and which it sends -/

/-- "A node MUST NOT sign a Rotation for an identity key when it has reason to
    believe that the private key has been exposed", and an exposed node
    "SHOULD send the copy that it kept again": a node that treats its key as
    exposed sends a Rotation for that key only as a copy of one that it sent
    before it was exposed, and signs none. Here: the Rotation that a conforming
    exposed node sends is `R1`, the copy it kept. -/
theorem T10_exposed_node_sends_only_its_copy {now t : Nat} {s : State} {M R1 : Bytes}
    {o : OwnRet} {i ns ns' : Nat} {nn nn' h h' : Bytes} (ho : s.own = some o)
    (hs : o.successor = some (ns, nn, h)) (hr : o.sentRevocation = false)
    (ha : s.acceptedRevocation = false)
    (hst : s.retired (s.ownId C) = some (.rotated ns nn h))
    (hi : s.sent[i]? = some (.rotate ns nn h, R1))
    (hM : parseRetirement C s.supports s.suite M = some (s.ownId C, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    (∃ o', (nodeStep C rl now s (.recv M)).1.own = some o' ∧ o'.exposed = true) ∧
    (nodeStep C rl t (nodeStep C rl now s (.recv M)).1 (.resend i)).2
      = some (.rotation ns nn h R1) ∧
    (RetClaim.rotate ns nn h, R1) ∈ s.sent :=
  ⟨(T10_exposed_owner_resends_own_rotation (rl := rl) (now := now) (t := t)
      ho hs hr ha hst hi hM hne).1,
   (T10_exposed_owner_resends_own_rotation (rl := rl) (now := now) (t := t)
      ho hs hr ha hst hi hM hne).2.1,
   List.mem_of_getElem? hi⟩

/-! ## The state of a suite: basic facts -/

/-- The suites that the node supports, as the view of any key has them. -/
def SuiteNode.supports (n : SuiteNode) : Suite → Bool :=
  fun x => x == n.suite || n.otherSuites x

section
variable (C : Crypto) (n : SuiteNode) (k : KeyState)

@[simp] theorem view_retired : (n.view C k).retired = n.retired := rfl
@[simp] theorem view_suite : (n.view C k).suite = n.suite := rfl
@[simp] theorem view_supports : (n.view C k).supports = n.supports := rfl
@[simp] theorem view_pendingFetches : (n.view C k).pendingFetches = n.pendingFetches := rfl
@[simp] theorem view_bundles : (n.view C k).bundles = n.bundles := rfl
@[simp] theorem view_usedOneTime : (n.view C k).usedOneTime = n.usedOneTime := rfl
@[simp] theorem view_sent : (n.view C k).sent = k.sent := rfl
@[simp] theorem view_own : (n.view C k).own = k.own := rfl
@[simp] theorem view_ownIds : (n.view C k).ownIds = n.ownIds C := rfl
@[simp] theorem view_ownId : (n.view C k).ownId C = k.nid C n.suite := rfl
@[simp] theorem housekeep_retired' (now : Nat) : (n.housekeep C now).retired = n.retired := rfl
@[simp] theorem housekeep_suite' (now : Nat) : (n.housekeep C now).suite = n.suite := rfl
@[simp] theorem housekeep_supports' (now : Nat) : (n.housekeep C now).supports = n.supports := rfl
@[simp] theorem housekeep_keys_length (now : Nat) :
    (n.housekeep C now).keys.length = n.keys.length := by simp [SuiteNode.housekeep]

end

theorem noteAccepted_shared {C : Crypto} {now : Nat} {n : SuiteNode} {x : Option (Bytes × Bytes)} :
    (n.noteAccepted C now x).retired = n.retired ∧ (n.noteAccepted C now x).suite = n.suite ∧
    (n.noteAccepted C now x).otherSuites = n.otherSuites ∧
    (n.noteAccepted C now x).pendingFetches = n.pendingFetches ∧
    (n.noteAccepted C now x).bundles = n.bundles ∧
    (n.noteAccepted C now x).usedOneTime = n.usedOneTime := by
  cases x with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p => obtain ⟨N, R⟩ := p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What `noteAccepted` does to the keys: the key whose Node Identifier is `N`
    is marked exposed and keeps the message among those accepted; every other
    key is unchanged. -/
theorem noteAccepted_keys {C : Crypto} {now : Nat} {n : SuiteNode} {N R : Bytes} :
    (n.noteAccepted C now (some (N, R))).keys = n.keys.map fun k =>
      if k.nid C n.suite = N then
        { k with own := some (ownExposed now k.own),
                 accepted := k.accepted ++ (withClaim C n.suite R).toList }
      else k := rfl

/-- An accepted message, at the level of the suite: the state of key `i`
    processed it. -/
theorem SuiteNode.recv_some {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M : Bytes} {e : Event} (h : n.recv C rl now M = some (n', e)) :
    (∃ i k s', n.stateFor C M = some i ∧ n.keys[i]? = some k ∧
      receiveDetailed C rl now (n.view C k) M = some (s', e) ∧
      n' = (n.put i { s' with own := k.own }).noteAccepted C now (retirementOf M e)) ∨
    (n.keys = [] ∧ ∃ s', receiveDetailed C rl now (n.suiteView C) M = some (s', e) ∧
      n' = n.put 0 s') := by
  unfold SuiteNode.recv at h
  split at h
  · cases h
  · rename_i i hi
    split at h
    · rename_i k hk
      split at h
      · rename_i s' e' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨i, k, s', hi, hk, hr, rfl⟩
      · cases h
    · split at h
      · rename_i hkeys
        split at h
        · rename_i s' e' hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ⟨hkeys, s', hr, rfl⟩
        · cases h
      · cases h

theorem SuiteNode.recv_retired_eq {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M : Bytes} {e : Event} (h : n.recv C rl now M = some (n', e)) :
    ∃ v s', receiveDetailed C rl now v M = some (s', e) ∧ n'.retired = s'.retired ∧
      n'.suite = n.suite ∧ n'.otherSuites = n.otherSuites ∧
      v.retired = n.retired ∧ v.suite = n.suite ∧ v.supports = n.supports ∧
      v.pendingFetches = n.pendingFetches := by
  rcases SuiteNode.recv_some h with ⟨i, k, s', -, -, hr, rfl⟩ | ⟨-, s', hr, rfl⟩
  · obtain ⟨h1, h2, h3, -⟩ := noteAccepted_shared (C := C) (now := now)
      (n := n.put i { s' with own := k.own }) (x := retirementOf M e)
    exact ⟨_, s', hr, h1, h2, h3, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, s', hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## T9 (same messages, same status, per node) -/

/-- What an accepted message does to the retirement table: nothing, or the
    carried Retirement message `R` for `N` (the message itself or the content
    of a Retirement Notice) records the new status of `N`. -/
theorem receiveDetailed_retirementOf {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M : Bytes} {e : Event} (h : receiveDetailed C rl now s M = some (s', e)) :
    (retirementOf M e = none ∧ s'.retired = s.retired) ∨
    ∃ N R c st, retirementOf M e = some (N, R) ∧
      parseRetirement C s.supports s.suite R = some (N, c) ∧
      nextStatus c (s.retired N) = some st ∧
      s'.retired = fun x => if x = N then some st else s.retired x := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
  · obtain ⟨hA, rfl⟩ := receive_iff.mp hs
    rw [acceptState_retired]
    rcases noticeCheck_some.mp hA.notice with ⟨-, hret⟩ | ⟨-, N, st, hret, hc⟩
    · left
      simp only [retirementOf, hret, Option.map_none]
      refine ⟨?_, ?_⟩ <;> first | trivial | rfl
    · right
      obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp hc
      refine ⟨N, a.inner.content, c, st, ?_, hp, hn, ?_⟩
      · simp only [retirementOf, hret, Option.map_some]
      · simp only [hret]
  · left
    obtain ⟨rfl, -⟩ := processBundle_some hb
    exact ⟨rfl, rfl⟩
  · right
    obtain ⟨hc, rfl⟩ := processRetirement_some.mp hr
    obtain ⟨c, hp, -, hn⟩ := checkRetirement_some.mp hc
    exact ⟨N', M, c, st, rfl, hp, hn, rfl⟩

/-- The same at the level of the suite: the shared table changes by the join
    of the claim of the carried Retirement message, whichever identity key
    processed the message. -/
theorem SuiteNode.recv_join {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M : Bytes} {e : Event} (h : n.recv C rl now M = some (n', e)) :
    n'.suite = n.suite ∧ n'.supports = n.supports ∧
    ((retirementOf M e = none ∧ n'.retired = n.retired) ∨
     ∃ N R c, retirementOf M e = some (N, R) ∧
      parseRetirement C (fun _ => true) n.suite R = some (N, c) ∧
      n'.retired = fun x => if x = N then joinStatus (n.retired N) c else n.retired x) := by
  obtain ⟨v, s', hr, h1, h2, h3, hv1, hv2, -⟩ := SuiteNode.recv_retired_eq h
  refine ⟨h2, by unfold SuiteNode.supports; rw [h2, h3], ?_⟩
  rcases receiveDetailed_retirementOf hr with ⟨he, hs⟩ | ⟨N, R, c, st, he, hp, hn, hs⟩
  · exact Or.inl ⟨he, by rw [h1, hs, hv1]⟩
  · refine Or.inr ⟨N, R, c, he, hv2 ▸ parseRetirement_of_sup rfl hp, ?_⟩
    rw [hv1] at hn hs
    rw [h1, hs]
    funext x
    by_cases hx : x = N
    · subst hx; simp [joinStatus, hn]
    · simp [hx]

/-- Receiving a sequence of byte strings with the state of a suite (each
    step: the deletions that are due, then `recv`, as in `SuiteNode.step`).
    Returns the final state and the Retirement messages accepted, each with
    its Node Identifier, received directly or in a Retirement Notice through
    any identity key. -/
def SuiteNode.recvRun (C : Crypto) (rl : RateLimit) :
    SuiteNode → List (Nat × Bytes) → SuiteNode × List (Bytes × Bytes)
  | n, [] => (n, [])
  | n, (now, M) :: Ms =>
    match (n.housekeep C now).recv C rl now M with
    | some (n', e) => ((n'.recvRun C rl Ms).1, (retirementOf M e).toList ++ (n'.recvRun C rl Ms).2)
    | none => (n.housekeep C now).recvRun C rl Ms

/-- `recvRun` is `SuiteNode.run` over receive operations. -/
theorem SuiteNode.recvRun_eq_run (C : Crypto) (rl : RateLimit) :
    ∀ (Ms : List (Nat × Bytes)) (n : SuiteNode),
      (n.recvRun C rl Ms).1 = (n.run C rl (Ms.map fun x => (x.1, SuiteOp.recv x.2))).1
  | [], _ => rfl
  | (now, M) :: Ms, n => by
    simp only [SuiteNode.recvRun, List.map_cons, SuiteNode.run, SuiteNode.step]
    cases hr : (n.housekeep C now).recv C rl now M with
    | some p => exact SuiteNode.recvRun_eq_run C rl Ms p.1
    | none => exact SuiteNode.recvRun_eq_run C rl Ms _

/-- T9 (spec "Node State": "All the identity keys of one suite thus share one
    retirement table: a status that the node records applies to all of them";
    "Retirement Status": "The status that results from a set of valid
    Retirement messages for `N` does not depend on the order in which they are
    processed"). For a node with any number of identity keys of one suite,
    after any sequence of received byte strings, the status of `N` in the
    shared table is the join, from the status at the start, of the claims of
    the valid Retirement messages for `N` that the node accepted — received
    directly or carried in a Retirement Notice, and whichever of its identity
    keys the notice was addressed to. -/
theorem T9_suite_status_is_join (C : Crypto) (rl : RateLimit) (N : Bytes) :
    ∀ (Ms : List (Nat × Bytes)) (n : SuiteNode),
      (n.recvRun C rl Ms).1.retired N =
        foldStatus (n.retired N) (claimsFor C n.suite N ((n.recvRun C rl Ms).2.map Prod.snd))
  | [], _ => rfl
  | (now, M) :: Ms, n => by
    simp only [SuiteNode.recvRun]
    split
    · rename_i n' e hr
      obtain ⟨hsu, -, hj⟩ := SuiteNode.recv_join hr
      have ih := T9_suite_status_is_join C rl N Ms n'
      rw [ih, hsu, List.map_append]
      rcases hj with ⟨he, hret⟩ | ⟨N0, R, c, he, hp, hret⟩
      · rw [he, hret]; rfl
      · rw [he]
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append]
        have hp' : parseRetirement C (fun _ => true) n.suite R = some (N0, c) := hp
        by_cases e0 : N0 = N
        · subst e0
          rw [claimsFor_cons_valid _ hp', foldStatus_cons, hret]
          simp
        · rw [claimsFor_cons_other _ hp' e0, hret]
          simp [Ne.symm e0]
    · exact T9_suite_status_is_join C rl N Ms _

/-! ## Steps of the state of a suite -/

theorem nodeOp_event {C : Crypto} {rl : RateLimit} {now : Nat} {s : State} {op : NodeOp}
    {e : Event} (h : (nodeOp C rl now s op).2 = some (.event e)) : op.isRecv = true := by
  cases op <;> first
    | rfl
    | (simp only [nodeOp] at h
       repeat' split at h
       all_goals simp_all)

/-- What a step that produces something did. -/
theorem SuiteNode.step_some {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} {o : NodeOut} (h : (n.step C rl now op).2 = some o) :
    (∃ M e, op = .recv M ∧ o = .event e ∧
      (n.housekeep C now).recv C rl now M = some ((n.step C rl now op).1, e)) ∨
    (∃ i op' k, op = .key i op' ∧ (n.housekeep C now).keys[i]? = some k ∧
      op'.isRecv = false ∧
      (nodeOp C rl now ((n.housekeep C now).view C k) op').2 = some o ∧
      (n.step C rl now op).1 =
        (n.housekeep C now).put i (nodeOp C rl now ((n.housekeep C now).view C k) op').1) ∨
    (∃ N, op = .fetch N ∧ o = .fetch (sendFetch ((n.housekeep C now).suiteView C) N).2 ∧
      (n.housekeep C now).retired N ≠ some .revoked ∧
      (n.step C rl now op).1 =
        { n.housekeep C now with pendingFetches := N :: (n.housekeep C now).pendingFetches }) := by
  cases op with
  | fetch N =>
    right; right
    simp only [SuiteNode.step] at h ⊢
    split at h
    · cases h
    · rename_i hr
      simp only [Option.some.injEq] at h
      simp only [hr, ↓reduceIte]
      exact ⟨N, rfl, h.symm, hr, rfl⟩
  | recv M =>
    left
    simp only [SuiteNode.step] at h ⊢
    split at h
    · rename_i n' e hr
      simp only [Option.some.injEq] at h
      exact ⟨M, e, rfl, h.symm, by rw [hr]⟩
    · cases h
  | key i op' =>
    right; left
    simp only [SuiteNode.step] at h ⊢
    split at h
    · rename_i k hk
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [hc.1, Bool.not_false, hc.2, Bool.and_self, ↓reduceIte]
        exact ⟨i, op', k, rfl, hk, hc.1, h, rfl⟩
      · cases h
    · cases h
  | addKey sk pk =>
    simp only [SuiteNode.step] at h
    split at h <;> cases h
  | forgetKey i =>
    simp only [SuiteNode.step] at h
    split at h
    · split at h <;> cases h
    · cases h

theorem SuiteNode.put_shared (n : SuiteNode) (i : Nat) (s : State) :
    (n.put i s).retired = s.retired ∧ (n.put i s).suite = n.suite ∧
    (n.put i s).supports = n.supports ∧ (n.put i s).pendingFetches = s.pendingFetches ∧
    (n.put i s).bundles = s.bundles ∧ (n.put i s).usedOneTime = s.usedOneTime :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The suite and the supported suites never change. -/
theorem SuiteNode.step_supports (C : Crypto) (rl : RateLimit) (now : Nat) (n : SuiteNode)
    (op : SuiteOp) :
    (n.step C rl now op).1.suite = n.suite ∧ (n.step C rl now op).1.supports = n.supports := by
  cases op with
  | recv M =>
    simp only [SuiteNode.step]
    split
    · rename_i n' e hr
      obtain ⟨h1, h2, -⟩ := SuiteNode.recv_join hr
      exact ⟨h1, h2⟩
    · exact ⟨rfl, rfl⟩
  | key i op' =>
    simp only [SuiteNode.step]
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | addKey sk pk =>
    simp only [SuiteNode.step]
    split <;> exact ⟨rfl, rfl⟩
  | forgetKey i =>
    simp only [SuiteNode.step]
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | fetch N =>
    simp only [SuiteNode.step]
    split <;> exact ⟨rfl, rfl⟩

/-- A retired Node Identifier stays retired, whatever the node does with any
    of its identity keys. -/
theorem SuiteNode.step_retired (C : Crypto) (rl : RateLimit) (now : Nat) (n : SuiteNode)
    (op : SuiteOp) (N : Bytes) (hN : n.retired N ≠ none) :
    (n.step C rl now op).1.retired N ≠ none := by
  cases op with
  | recv M =>
    simp only [SuiteNode.step]
    split
    · rename_i n' e hr
      obtain ⟨v, s', hr', h1, -, -, hv1, -⟩ := SuiteNode.recv_retired_eq hr
      rw [h1]
      have hs : stepState C rl now v M = s' := by
        unfold stepState; rw [hr']
      rw [← hs]
      have hN' : v.retired N ≠ none := by rw [hv1]; exact hN
      exact (T9_status_monotone_step (C := C) (rl := rl) now _ M N).1 hN'
    · exact hN
  | key i op' =>
    simp only [SuiteNode.step]
    split
    · rename_i k _
      split
      · exact (nodeOp_facts C rl now ((n.housekeep C now).view C k) op').retired N hN
      · exact hN
    · exact hN
  | addKey sk pk =>
    simp only [SuiteNode.step]
    split <;> exact hN
  | forgetKey i =>
    simp only [SuiteNode.step]
    split
    · split <;> exact hN
    · exact hN
  | fetch N =>
    simp only [SuiteNode.step]
    split <;> exact hN

/-! ## T9 (former A1 and B1): a retired Node Identifier, for every key of the suite -/

/-- T9 (spec "Node State": "a status that the node records applies to all of
    them"; step 10). With any number of identity keys of one suite: if `N`
    is retired in the node's table, a Sealed Message from `N` addressed to any
    of these keys is accepted only if it is a Retirement Notice that carries
    a Retirement message for `N`. -/
theorem T9_suite_retired_sender {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M N : Bytes} {a : Accepted} (hN : n.retired N ≠ none)
    (h : n.recv C rl now M = some (n', .sealed a)) (hs : a.inner.sender = N) :
    a.inner.contentType = 4 ∧ retirementSubject C n.supports a.inner.content = some N := by
  obtain ⟨v, s', hr, -, -, -, hv1, -, hv3, -⟩ := SuiteNode.recv_retired_eq h
  rw [← hv3]
  exact T9_retired_sender_rejected (s := v) (by rw [hv1]; exact hN) hr hs

/-- T9 ("Processing a Bundle", for the shared table): no Bundle for a retired
    `N` is accepted. -/
theorem T9_suite_no_bundle_for_retired {C : Crypto} {rl : RateLimit} {now : Nat}
    {n n' : SuiteNode} {M N : Bytes} {b : BundleBody} (hN : n.retired N ≠ none) :
    n.recv C rl now M ≠ some (n', .bundle N b) := by
  intro h
  obtain ⟨v, s', hr, -, -, -, hv1, -⟩ := SuiteNode.recv_retired_eq h
  exact hN (hv1 ▸ T9_bundle_not_retired (s := v) hr)

/-- T10 ("A sender MUST NOT send a Sealed Message to a Node Identifier that
    is retired", for the shared table): no identity key of the suite sends a
    Sealed Message to a Node Identifier that is retired in the node's table. -/
theorem T10_suite_no_send_to_retired {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} {N : Bytes} {ct : Nat} {c : Bytes} {b : BundleBody} {r : PrekeyRecord}
    {q : Nat} {M : Bytes} (h : (n.step C rl now op).2 = some (.sealed N ct c b r q M)) :
    n.retired N = none := by
  rcases SuiteNode.step_some h with ⟨M', e, -, he, -⟩ | ⟨i, op', k, -, -, -, ho, -⟩ |
      ⟨_, -, he, -⟩
  · cases he
  rotate_left
  · cases he
  · have := (nodeOp_facts C rl now ((n.housekeep C now).view C k) op').out
    rw [ho] at this
    exact this.2.2.2.2.2.2.1

/-- T9/T10 (former findings A1 and B1). In a node with any number of
    identity keys of one suite, once `N` is retired in the node's table, in
    every later step and whatever the node does with any of its keys: a
    Sealed Message from `N` is accepted only if it is a Retirement Notice
    that carries a Retirement message for `N`; no Bundle for `N` is accepted;
    no Sealed Message is sent to `N`. -/
theorem T9_suite_once_retired (C : Crypto) (rl : RateLimit) (N : Bytes) :
    ∀ (ops : List (Nat × SuiteOp)) (n : SuiteNode), n.retired N ≠ none →
      ∀ x ∈ (n.run C rl ops).2,
        (∀ a, x.2 = .event (.sealed a) → a.inner.sender = N →
          a.inner.contentType = 4 ∧ retirementSubject C n.supports a.inner.content = some N) ∧
        (∀ b, x.2 ≠ .event (.bundle N b)) ∧
        (∀ ct c b r q M, x.2 ≠ .sealed N ct c b r q M)
  | [], _, _, x, hx => by cases hx
  | (now, op) :: rest, n, hN, x, hx => by
    simp only [SuiteNode.run, List.mem_append] at hx
    rcases hx with hx | hx
    · cases ho : (n.step C rl now op).2 with
      | none => rw [ho] at hx; cases hx
      | some o =>
        rw [ho] at hx
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
        subst hx
        refine ⟨fun a ha hs => ?_, fun b hb => ?_, fun ct c b r q M hb => ?_⟩
        · simp only at ha
          subst ha
          rcases SuiteNode.step_some ho with ⟨M, e, -, he, hr⟩ | ⟨i, op', k, -, -, hrec, ho', -⟩ |
              ⟨_, -, he', -⟩
          · cases he
            have := T9_suite_retired_sender (n := n.housekeep C now) hN hr hs
            simpa using this
          · rw [nodeOp_event ho'] at hrec; cases hrec
          · cases he'
        · simp only at hb
          subst hb
          rcases SuiteNode.step_some ho with ⟨M, e, -, he, hr⟩ | ⟨i, op', k, -, -, hrec, ho', -⟩ |
              ⟨_, -, he', -⟩
          · cases he
            exact T9_suite_no_bundle_for_retired (n := n.housekeep C now) hN hr
          · rw [nodeOp_event ho'] at hrec; cases hrec
          · cases he'
        · simp only at hb
          subst hb
          exact hN (T10_suite_no_send_to_retired ho)
    · have ih := T9_suite_once_retired C rl N rest _ (SuiteNode.step_retired C rl now n op N hN) x hx
      rw [(SuiteNode.step_supports C rl now n op).2] at ih
      exact ih

/-! ## T9 (former A2): the exception of step 10 -/

/-- A valid Retirement message for `N` is a Retirement message for `N`. -/
theorem parseRetirement_subject {C : Crypto} {sup : Suite → Bool} {X : Suite} {R N : Bytes}
    {c : RetClaim} (h : parseRetirement C sup X R = some (N, c)) :
    retirementSubject C sup R = some N := by
  obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp h
  unfold retirementSubject
  rw [hd]
  rcases retClaim_some hc with ⟨b, hb, -, rfl, -⟩ | ⟨b, hb, -, rfl, -⟩ <;> simp [hb, hs]

/-- Steps 1 to 9, the sequence test of step 10 and step 11 except its test on
    the content of a Retirement Notice: everything that `Accepts` requires
    besides the two tests that involve the retirement status. -/
structure AcceptsBase (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (M : Bytes)
    (a : Accepted) : Prop where
  len : 8 ≤ M.length
  hdr : (headerCodec (· == s.suite)).dec M = some (a.header, a.bodyBytes)
  blen : a.bodyBytes.length = a.header.bodyLength
  sealed : a.header.type = .sealed
  minlen : minSealedBodyLength s.suite ≤ a.header.bodyLength
  sb : Codec.decodeFull (sealedBodyCodec s.suite a.header.bodyLength) a.bodyBytes = some a.body
  rcv : a.body.receiver = s.ownId C
  pk : findPrekey s.prekeys a.body.prekeyKind a.body.prekeyId = some a.prekey
  eh : a.envelopeHeader = M.take 45
  pt : C.openBase s.suite a.body.enc a.prekey.sk
        (sealedInfo s.suite a.body.receiver a.body.prekeyKind a.body.prekeyId)
        a.envelopeHeader a.body.ciphertext = some a.plaintext
  inner : parseInner s.suite a.plaintext = some a.inner
  sender : a.inner.sender = nodeId C s.suite a.inner.senderIk
  notZero : a.inner.sender ≠ zeroId
  notSelf : a.inner.sender ≠ s.ownId C
  sig : C.verify s.suite a.inner.senderIk
        (messageSignedData a.envelopeHeader a.body.enc a.inner) a.inner.signature = true
  fresh : seqFresh s.peers a.inner = true
  ack : ackStatusOk a.inner = true
  rate : ((s.peers a.inner.sender).isSome || !rl s now) = true

/-- T9 (step 10: "If `sender` is retired, reject, unless `content_type` is
    Retirement Notice and `content` is a Retirement message for `sender`";
    former finding A2). A Retirement Notice from `N` that carries a Retirement
    message for `N` is accepted exactly when the other steps pass (including
    the sequence test of step 10 and the rate limit) and rules 1–3 accept the
    carried message — whether `N` is retired or not. -/
theorem T9_retired_sender_announces {C : Crypto} {rl : RateLimit} {now : Nat} {s : State}
    {M N : Bytes} {a : Accepted} (h4 : a.inner.contentType = 4) (hs : a.inner.sender = N)
    (hsub : retirementSubject C s.supports a.inner.content = some N) :
    Accepts C rl now s M a ↔ AcceptsBase C rl now s M a ∧
      ∃ st, a.retirement = some (N, st) ∧
        checkRetirement C s (some N) a.inner.content = some (N, st) := by
  constructor
  · intro hA
    refine ⟨⟨hA.len, hA.hdr, hA.blen, hA.sealed, hA.minlen, hA.sb, hA.rcv, hA.pk, hA.eh, hA.pt,
      hA.inner, hA.sender, hA.notZero, hA.notSelf, hA.sig, hA.fresh, hA.ack, hA.rate⟩, ?_⟩
    rcases noticeCheck_some.mp hA.notice with ⟨h4', -⟩ | ⟨-, N', st, hret, hc⟩
    · exact absurd h4 h4'
    · rw [hs] at hc
      obtain ⟨c, hp, -, -⟩ := checkRetirement_some.mp hc
      have e := parseRetirement_subject hp
      rw [hsub] at e
      cases e
      exact ⟨st, hret, hc⟩
  · rintro ⟨hB, st, hret, hc⟩
    refine ⟨hB.len, hB.hdr, hB.blen, hB.sealed, hB.minlen, hB.sb, hB.rcv, hB.pk, hB.eh, hB.pt,
      hB.inner, hB.sender, hB.notZero, hB.notSelf, hB.sig, Or.inr ?_, hB.fresh, hB.ack, ?_,
      hB.rate⟩
    · simp [noticeForSender, h4, hsub, hs]
    · exact noticeCheck_some.mpr (Or.inr ⟨h4, N, st, hret, by rw [hs]; exact hc⟩)

/-- T9 (step 10, what such a notice does). If `N` is retired and a Sealed
    Message from `N` is accepted, it is a Retirement Notice whose carried
    message passes rules 1–3, and the new state is the state of step 12:
    the one-time prekey used (if any) is deleted, the peer record of `N` gets
    the new `last_sequence`, and the carried message is applied (the status
    of `N`, the Fetches and Bundles of `N`). The node's own retirement is not
    touched. Nothing else changes. -/
theorem T9_retired_sender_announces_effect {C : Crypto} {rl : RateLimit} {now : Nat}
    {s s' : State} {M N : Bytes} {a : Accepted} (hN : s.retired N ≠ none)
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (hs : a.inner.sender = N) :
    a.inner.contentType = 4 ∧
    ∃ st, checkRetirement C s (some N) a.inner.content = some (N, st) ∧
      s' = applyRetirement C now
        { s with prekeys := deleteOneTime s.prekeys a.body.prekeyKind a.body.prekeyId
                 peers := updatePeers s.peers N a.inner.senderIk a.inner.sequence } N st ∧
      s'.own = s.own := by
  obtain ⟨h4, hsub⟩ := T9_retired_sender_rejected hN h hs
  obtain ⟨hA, rfl⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  obtain ⟨-, st, hret, hc⟩ := (T9_retired_sender_announces h4 hs hsub).mp hA
  refine ⟨h4, st, hc, ?_, ?_⟩
  · unfold acceptState; rw [hret, hs]
  · rw [acceptState_own, hret]
    simp only
    have : N ≠ s.ownId C := hs ▸ hA.notSelf
    simp [this]

/-- T9 (the exception lets nothing else through). A retired sender has no
    Data message, Acknowledgment or Data Request accepted, and no Retirement
    Notice whose content is anything but a Retirement message for itself. -/
theorem T9_retired_sender_announces_only {C : Crypto} {rl : RateLimit} {now : Nat}
    {s s' : State} {M N : Bytes} {a : Accepted} (hN : s.retired N ≠ none)
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (hs : a.inner.sender = N) :
    a.inner.contentType ≠ 1 ∧ a.inner.contentType ≠ 2 ∧ a.inner.contentType ≠ 3 ∧
    ∀ N', retirementSubject C s.supports a.inner.content = some N' → N' = N := by
  obtain ⟨h4, hsub⟩ := T9_retired_sender_rejected hN h hs
  refine ⟨by omega, by omega, by omega, fun N' h' => ?_⟩
  rw [hsub] at h'
  cases h'
  rfl

theorem nextStatus_of_retired {c : RetClaim} {x : RetStatus} {st : RetStatus}
    (h : nextStatus c (some x) = some st) : st = .revoked := by
  cases c <;> cases x <;> simp only [nextStatus] at h <;>
    (try split at h) <;> simp_all

/-- T9 (spec "Security Considerations", Retirement: "a node accepts from that
    Node Identifier no Sealed Message other than a Retirement Notice about
    it, which can only make it revoked"). A Sealed Message from a retired
    sender that is accepted leaves the sender revoked. -/
theorem T9_retired_sender_only_revokes {C : Crypto} {rl : RateLimit} {now : Nat}
    {s s' : State} {M N : Bytes} {a : Accepted} (hN : s.retired N ≠ none)
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) (hs : a.inner.sender = N) :
    s'.retired N = some .revoked := by
  obtain ⟨-, st, hc, hs', -⟩ := T9_retired_sender_announces_effect hN h hs
  obtain ⟨c, -, -, hn⟩ := checkRetirement_some.mp hc
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hN
  rw [hx] at hn
  rw [hs', nextStatus_of_retired hn]
  simp [applyRetirement]

/-- T9 (former A2, the scenario). A peer `rcv` has `A` rotated by a Rotation
    that another party signed with a copy of `A`'s key (to a successor `E`).
    The owner of `A` sends its own Rotation `R1`, which conflicts with it, in
    a Retirement Notice signed with `A` itself. The peer accepts the notice
    (step 10 lets it through, rules 1–3 accept `R1`) and ends with `A`
    revoked. `H` gives the conditions of `T4_completeness` on the Sealed
    Message; its step-10 condition holds through the exception (the toy
    instance meets all of them: the `#eval` "A2" in `Axioms.lean`).
    Hypothesis: `Crypto.Correct`. -/
theorem T9_owner_rotation_reaches_holder {C : Crypto} (hC : C.Correct) {snd rcv : State}
    {p : Prekey} {R1 : Bytes} (rand : Bytes) (rl : RateLimit) (now : Nat)
    {ns ns' : Nat} {nn nn' h h' : Bytes}
    (hst : rcv.retired (snd.ownId C) = some (.rotated ns nn h))
    (hR1 : parseRetirement C rcv.supports rcv.suite R1 = some (snd.ownId C, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h))
    (H : HonestSetup C snd rcv p 4 R1)
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now = false) :
    ∃ rcv', receive C rl now rcv
        (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk 4 R1 rand).2
      = some (rcv', .delivered ⟨snd.ownId C, 4, R1⟩) ∧
      rcv'.retired (snd.ownId C) = some .revoked := by
  obtain ⟨rcv', h1, h2, -⟩ :=
    T9_notice_complete hC rand rl now H hrate (T9_equivocation_check hst hR1 hne)
  exact ⟨rcv', h1, h2⟩

/-! ## T10 (former B2): the node's own Retirement messages, for all its keys -/

theorem keyPart_view (C : Crypto) (n : SuiteNode) (k : KeyState) : (n.view C k).keyPart = k := rfl

/-- A valid Retirement message is processed with the state of the suite (the
    view of the first key). -/
theorem SuiteNode.stateFor_retirement {C : Crypto} {n : SuiteNode} {M N : Bytes} {c : RetClaim}
    (hM : parseRetirement C n.supports n.suite M = some (N, c)) :
    n.stateFor C M = some 0 := by
  obtain ⟨msg, hd, hs, hc⟩ := parseRetirement_some.mp hM
  obtain ⟨body, hh, -, -⟩ := decodeMessage_header (sup' := (· == n.suite)) hd (by simp [hs])
  have ht := decodeMessage_type hd
  unfold SuiteNode.stateFor
  rw [hh]
  rcases retClaim_some hc with ⟨b, hb, -⟩ | ⟨b, hb, -⟩ <;> simp [ht, hb, Body.msgType]

/-- A Rotation for one of the node's own Node Identifiers that conflicts
    with the recorded Rotation, received as a message of type 0x06: accepted
    with the state of the suite; the Node Identifier becomes revoked in the
    shared table, and only the key whose Node Identifier it is is marked
    exposed and keeps the message. Every other key is unchanged. -/
theorem SuiteNode.recv_conflicting {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {M N : Bytes} {ns ns' : Nat} {nn nn' h h' : Bytes} (hk : n.keys ≠ [])
    (hst : n.retired N = some (.rotated ns nn h))
    (hM : parseRetirement C n.supports n.suite M = some (N, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    n.recv C rl now M = some
      ({ n with retired := fun x => if x = N then some .revoked else n.retired x
                pendingFetches := n.pendingFetches.filter (fun x => x != N)
                bundles := n.bundles.filter (fun x => x.1 != N)
                keys := n.keys.map fun kj =>
                  if kj.nid C n.suite = N then
                    { kj with own := some (ownExposed now kj.own),
                              accepted := kj.accepted ++ [(.rotate ns' nn' h', M)] }
                  else kj },
       .retirement N .revoked) := by
  obtain ⟨k0, ks, hks⟩ := List.exists_cons_of_ne_nil hk
  have hsf := SuiteNode.stateFor_retirement (C := C) hM
  have hv : parseRetirement C (n.view C k0).supports (n.view C k0).suite M
      = some (N, .rotate ns' nn' h') := hM
  have hck : checkRetirement C (n.view C k0) none M = some (N, .revoked) :=
    T9_equivocation_check hst hv hne
  have hrd : receiveDetailed C rl now (n.view C k0) M
      = some (applyRetirement C now (n.view C k0) N .revoked, .retirement N .revoked) := by
    rw [receiveDetailed_of_retirement hv]
    simp only [processRetirement, hck, Option.map_some]
  have hwc : withClaim C n.suite M = some (.rotate ns' nn' h', M) := by
    simp [withClaim, parseRetirement_of_sup (sup' := fun _ => true) rfl hM]
  unfold SuiteNode.recv
  rw [hsf, hks]
  simp only [List.getElem?_cons_zero]
  rw [← hks, hrd]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true, retirementOf]
  have hset : n.keys.set 0 { applyRetirement C now (n.view C k0) N .revoked with own := k0.own }.keyPart
      = n.keys := by
    rw [hks]; rfl
  simp only [SuiteNode.noteAccepted, SuiteNode.put, hset, hwc, Option.toList_some]
  rfl

/-- T10 (spec "Processing a Retirement Message": a node that accepts a
    Retirement message for one of its own Node Identifiers "MUST treat the
    private key of that identity key as exposed"; former finding B2). The
    node's key `x` was rotated by the node's own Rotation, recorded in the
    shared table. A Rotation for `x` that conflicts with it, which the node
    did not send, is accepted with the state of the suite: `x` is revoked in
    the shared table (for every key of the suite), `x` and only `x` is
    treated as exposed, and `x` keeps the message among those it accepted.
    The hypotheses ask nothing of the per-key state of `x` beyond its public
    key, so this holds also after that state was deleted
    (`T10_foreign_rotation_after_forget`). -/
theorem T10_foreign_rotation_exposes_only_retired_key {C : Crypto} {rl : RateLimit} {now : Nat}
    {n : SuiteNode} {x : KeyState} {M : Bytes} {ns ns' : Nat} {nn nn' h h' : Bytes}
    (hx : x ∈ n.keys)
    (hst : n.retired (x.nid C n.suite) = some (.rotated ns nn h))
    (hM : parseRetirement C n.supports n.suite M = some (x.nid C n.suite, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    ∃ n', n.recv C rl now M = some (n', .retirement (x.nid C n.suite) .revoked) ∧
      n'.retired (x.nid C n.suite) = some .revoked ∧
      (∀ y, y ≠ x.nid C n.suite → n'.retired y = n.retired y) ∧
      n'.keys = n.keys.map fun kj =>
        if kj.nid C n.suite = x.nid C n.suite then
          { kj with own := some (ownExposed now kj.own),
                    accepted := kj.accepted ++ [(.rotate ns' nn' h', M)] }
        else kj := by
  refine ⟨_, SuiteNode.recv_conflicting (List.ne_nil_of_mem hx) hst hM hne, by simp, ?_, rfl⟩
  intro y hy
  simp [hy]

/-- T10 (former B2, after deletion: "even if it has already deleted the key or
    the rest of its state"). The node deleted the per-key state of its
    retired key `x` (the `i`-th), keeping only the Retirement messages
    (`KeyState.remnant`). A Rotation for `x` that conflicts with the recorded
    one is still accepted, revokes `x`, and the remnant of `x` is marked
    exposed and keeps the message. -/
theorem T10_foreign_rotation_after_forget {C : Crypto} {rl : RateLimit} {now : Nat}
    {n : SuiteNode} {i : Nat} {x : KeyState} {M : Bytes} {ns ns' : Nat} {nn nn' h h' : Bytes}
    (hx : n.keys[i]? = some x)
    (hst : n.retired (x.nid C n.suite) = some (.rotated ns nn h))
    (hM : parseRetirement C n.supports n.suite M = some (x.nid C n.suite, .rotate ns' nn' h'))
    (hne : ¬ (ns' = ns ∧ nn' = nn ∧ h' = h)) :
    ∃ n', { n with keys := n.keys.set i x.remnant }.recv C rl now M
        = some (n', .retirement (x.nid C n.suite) .revoked) ∧
      n'.retired (x.nid C n.suite) = some .revoked ∧
      n'.keys[i]? = some { x.remnant with own := some (ownExposed now x.own),
                                          accepted := x.accepted ++ [(.rotate ns' nn' h', M)] } := by
  have hmem : x.remnant ∈ (n.keys.set i x.remnant) := by
    have hi : i < n.keys.length := (List.getElem?_eq_some_iff.mp hx).1
    exact List.mem_iff_getElem?.mpr ⟨i, by simp [hi]⟩
  obtain ⟨n', h1, h2, -, h4⟩ := T10_foreign_rotation_exposes_only_retired_key
    (n := { n with keys := n.keys.set i x.remnant }) (rl := rl) (now := now) hmem hst hM hne
  refine ⟨n', h1, h2, ?_⟩
  rw [h4]
  have hi : i < n.keys.length := (List.getElem?_eq_some_iff.mp hx).1
  simp [hi, KeyState.remnant, KeyState.nid]

/-! ### Every own message stays applied, for every key of the suite -/

/-- The table of `t` is that of `s` with some claims joined. -/
def RetJoins (s t : Bytes → Option RetStatus) : Prop :=
  ∀ N, t N = s N ∨ ∃ c, t N = joinStatus (s N) c

theorem RetJoins.absorbs {s t : Bytes → Option RetStatus} (h : RetJoins s t) {N : Bytes}
    {c : RetClaim} (hc : nextStatus c (s N) = none) : nextStatus c (t N) = none := by
  rcases h N with e | ⟨c', e⟩ <;> rw [e]
  · exact hc
  · exact nextStatus_none_join hc

theorem recordOwn_joins (C : Crypto) (s : State) (c : RetClaim) :
    RetJoins s.retired (recordOwn C s c).retired := by
  intro N
  rcases recordOwn_cases C s c with ⟨-, h⟩ | ⟨st, hn, h⟩
  · rw [h]; exact Or.inl rfl
  · rw [h]
    by_cases hN : N = s.ownId C
    · subst hN; exact Or.inr ⟨c, by simp [joinStatus, hn]⟩
    · exact Or.inl (by simp [hN])

theorem nodeOp_retJoins (C : Crypto) (rl : RateLimit) (now : Nat) (s : State) (op : NodeOp) :
    RetJoins s.retired (nodeOp C rl now s op).1.retired := by
  cases op with
  | recv M =>
    simp only [nodeOp]
    split
    · rename_i s' e h
      intro N
      rcases T9_every_change_is_a_join h N with e | ⟨M', c, -, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨c, e⟩
    · intro N; exact Or.inl rfl
  | revoke =>
    simp only [nodeOp]
    split
    · exact recordOwn_joins C s _
    · intro N; exact Or.inl rfl
  | rotate ns newSk newPk be =>
    simp only [nodeOp]
    split
    · exact recordOwn_joins C s _
    · intro N; exact Or.inl rfl
  | resend i =>
    simp only [nodeOp]
    split
    · exact recordOwn_joins C s _
    · split
      · exact recordOwn_joins C s _
      · intro N; exact Or.inl rfl
    · intro N; exact Or.inl rfl
  | _ =>
    simp only [nodeOp]
    repeat' split
    all_goals intro N; exact Or.inl rfl

/-- Every Retirement message that the node has sent for one of its identity
    keys of the suite is applied to the shared table: none would change the
    status of that key's Node Identifier. -/
def SuiteApplied (C : Crypto) (n : SuiteNode) : Prop :=
  ∀ k ∈ n.keys, ∀ x ∈ k.sent, nextStatus x.1 (n.retired (k.nid C n.suite)) = none

/-- A family of keys whose public keys and sent messages are those of keys of
    `n`, over a table that joins claims to that of `n`, keeps `SuiteApplied`. -/
theorem SuiteApplied.of_keys {C : Crypto} {n m : SuiteNode} (hI : SuiteApplied C n)
    (hsu : m.suite = n.suite) (hr : RetJoins n.retired m.retired)
    (hk : ∀ k' ∈ m.keys, ∃ k ∈ n.keys, k'.ikPk = k.ikPk ∧ k'.sent = k.sent) :
    SuiteApplied C m := by
  intro k' hk' x hx
  obtain ⟨k, hkn, hpk, hs⟩ := hk k' hk'
  have : k'.nid C m.suite = k.nid C n.suite := by simp [KeyState.nid, hpk, hsu]
  rw [this]
  exact hr.absorbs (hI k hkn x (hs ▸ hx))

theorem mem_set_cases {α : Type} {l : List α} {i : Nat} {v x : α} (h : x ∈ l.set i v) :
    x ∈ l ∨ x = v := by
  obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_set] at hx
  split at hx
  · exact Or.inr hx.symm
  · exact Or.inl (hx ▸ List.getElem_mem _)

theorem SuiteApplied.housekeep {C : Crypto} {n : SuiteNode} (now : Nat) (hI : SuiteApplied C n) :
    SuiteApplied C (n.housekeep C now) := by
  refine hI.of_keys rfl (fun N => Or.inl rfl) ?_
  intro k' hk'
  simp only [SuiteNode.housekeep, List.mem_map] at hk'
  obtain ⟨k, hk, rfl⟩ := hk'
  exact ⟨k, hk, rfl, rfl⟩

theorem SuiteApplied.recv {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M : Bytes} {e : Event} (hI : SuiteApplied C n) (h : n.recv C rl now M = some (n', e)) :
    SuiteApplied C n' := by
  rcases SuiteNode.recv_some h with ⟨i, k, s', -, hki, hr, rfl⟩ | ⟨hk0, s', -, rfl⟩
  rotate_left
  · intro k' hk'
    simp [SuiteNode.put, hk0] at hk'
  obtain ⟨hsu, -, hj⟩ := SuiteNode.recv_join h
  refine hI.of_keys hsu ?_ ?_
  · intro N
    rcases hj with ⟨-, e⟩ | ⟨N0, R, c, -, -, e⟩
    · exact Or.inl (by rw [e])
    · rw [e]
      by_cases hN : N = N0
      · subst hN; exact Or.inr ⟨c, by simp⟩
      · exact Or.inl (by simp [hN])
  · intro k' hk'
    have hkey : ∀ x ∈ (n.put i { s' with own := k.own }).keys,
        ∃ k ∈ n.keys, x.ikPk = k.ikPk ∧ x.sent = k.sent := by
      intro x hx
      rcases mem_set_cases hx with hx | rfl
      · exact ⟨x, hx, rfl, rfl⟩
      · refine ⟨k, List.mem_of_getElem? hki, (recv_facts hr).2.1, recv_sent hr⟩
    cases hre : retirementOf M e with
    | none => rw [hre] at hk'; exact hkey k' hk'
    | some p =>
      obtain ⟨N, R⟩ := p
      rw [hre, noteAccepted_keys, List.mem_map] at hk'
      obtain ⟨x, hx, rfl⟩ := hk'
      obtain ⟨k0, hk0, h1, h2⟩ := hkey x hx
      split
      · exact ⟨k0, hk0, h1, h2⟩
      · exact ⟨k0, hk0, h1, h2⟩

theorem SuiteApplied.step {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} (hI : SuiteApplied C n) : SuiteApplied C (n.step C rl now op).1 := by
  have hH := hI.housekeep (C := C) now
  cases op with
  | fetch N =>
    simp only [SuiteNode.step]
    split
    · exact hH
    · exact hH
  | recv M =>
    simp only [SuiteNode.step]
    split
    · rename_i n' e hr; exact hH.recv hr
    · exact hH
  | key i op =>
    simp only [SuiteNode.step]
    split
    · rename_i k hk
      split
      · -- the key that did the operation: its own messages are applied
        -- (`nodeOp_ownApplied`); the other keys: the table only grows
        have hkm : k ∈ (n.housekeep C now).keys := List.mem_of_getElem? hk
        have hown : OwnApplied C ((n.housekeep C now).view C k) := fun x hx => hH k hkm x hx
        have hA := nodeOp_ownApplied C rl now _ op hown
        have hF := nodeOp_facts C rl now ((n.housekeep C now).view C k) op
        intro k' hk' x hx
        rcases mem_set_cases hk' with hk' | rfl
        · have e1 : k'.nid C ((n.housekeep C now).put i
              (nodeOp C rl now ((n.housekeep C now).view C k) op).1).suite
              = k'.nid C (n.housekeep C now).suite := rfl
          rw [e1]
          exact (nodeOp_retJoins C rl now _ op).absorbs (hH k' hk' x hx)
        · have := hA x hx
          have e2 : (nodeOp C rl now ((n.housekeep C now).view C k) op).1.ownId C
              = ((nodeOp C rl now ((n.housekeep C now).view C k) op).1.keyPart).nid C
                ((n.housekeep C now).put i
                  (nodeOp C rl now ((n.housekeep C now).view C k) op).1).suite := by
            simp only [State.ownId, KeyState.nid, State.keyPart, hF.suite]; rfl
          rw [← e2]
          exact this
      · exact hH
    · exact hH
  | addKey sk pk =>
    simp only [SuiteNode.step]
    split
    · exact hH
    · intro k' hk' x hx
      simp only [List.mem_append, List.mem_singleton] at hk'
      rcases hk' with hk' | rfl
      · exact hH k' hk' x hx
      · cases hx
  | forgetKey i =>
    simp only [SuiteNode.step]
    split
    · rename_i k hk
      split
      · refine hH.of_keys rfl (fun N => Or.inl rfl) ?_
        intro k' hk'
        rcases mem_set_cases hk' with hk' | rfl
        · exact ⟨k', hk', rfl, rfl⟩
        · exact ⟨k, List.mem_of_getElem? hk, rfl, rfl⟩
      · exact hH
    · exact hH

/-- T10 (spec "Retiring One's Own Identity Key": "it applies the message to
    the state of the suite of that key … It does so for each Retirement
    message that it sends"). In every run of a node with any number of
    identity keys of one suite, from a state in which this holds (for
    example: no Retirement message sent), every Retirement message that the
    node has sent for any of its keys is applied to the shared table — also
    after the per-key state of a key was deleted (its sent messages are kept). -/
theorem T10_suite_own_messages_applied (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × SuiteOp)) (n : SuiteNode), SuiteApplied C n →
      SuiteApplied C (n.run C rl ops).1
  | [], _, h => h
  | (now, op) :: rest, n, h => by
    simp only [SuiteNode.run]
    exact T10_suite_own_messages_applied C rl rest _ h.step

/-- T10 (former B2; spec "a Retirement message for one of its own Node
    Identifiers that it accepts under the rules above was not sent by the
    node"). In a node whose sent messages are applied (`SuiteApplied`, kept by
    every step), a Retirement message for the Node Identifier of one of its
    keys `k` that the node accepts — directly or in a Retirement Notice,
    whichever of its keys the notice is addressed to — has a claim that none
    of the messages it sent for `k` has. So its own message, and any copy of
    it or message that agrees with it, is never accepted as news, and the node
    never treats a key as exposed because of a message that it sent itself:
    `noteAccepted` marks exposed only keys for which a message of another
    origin was accepted. -/
theorem T10_own_message_never_news {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M N R : Bytes} {e : Event} {k : KeyState} (hI : SuiteApplied C n)
    (h : n.recv C rl now M = some (n', e)) (he : retirementOf M e = some (N, R))
    (hk : k ∈ n.keys) (hN : k.nid C n.suite = N) :
    ∃ c, parseRetirement C (fun _ => true) n.suite R = some (N, c) ∧ ∀ x ∈ k.sent, x.1 ≠ c := by
  rcases SuiteNode.recv_some h with ⟨i, ki, s', -, -, hr, -⟩ | ⟨hk0, -⟩
  rotate_left
  · rw [hk0] at hk; cases hk
  rcases receiveDetailed_retirementOf hr with ⟨he', -⟩ | ⟨N0, R0, c, st, he', hp, hn, -⟩
  · rw [he] at he'; cases he'
  · rw [he] at he'
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    refine ⟨c, parseRetirement_of_sup rfl hp, fun x hx hxc => ?_⟩
    have := hI k hk x hx
    rw [hN, hxc] at this
    simp only [view_retired] at hn
    rw [hn] at this
    cases this

/-- T10 (former Y and B2, restated over the shared table). When the node
    sends, with its key `x`, a Revocation or a Rotation for `x`, the shared
    table has the claim of that message recorded for the Node Identifier of
    `x` afterwards: every copy of it, or message that agrees with it, is
    rejected under rule 3 with the state of every identity key of the suite,
    received directly or in a Retirement Notice from anyone. -/
theorem T10_own_retirement_noted_in_other_key {C : Crypto} {rl : RateLimit} {now : Nat}
    {n : SuiteNode} {i : Nat} {op : NodeOp} {x : KeyState} {o : NodeOut} {c : RetClaim}
    {R : Bytes} (hI : SuiteApplied C n) (hx : n.keys[i]? = some x)
    (ho : (n.step C rl now (.key i op)).2 = some o)
    (hc : o = .revocation R ∧ c = .revoke ∨ ∃ ns nn h, o = .rotation ns nn h R ∧ c = .rotate ns nn h) :
    ∀ kj ∈ (n.step C rl now (.key i op)).1.keys, ∀ (via : Option Bytes) (M : Bytes),
      parseRetirement C n.supports n.suite M = some (x.nid C n.suite, c) →
      checkRetirement C ((n.step C rl now (.key i op)).1.view C kj) via M = none := by
  intro kj _ via M hM
  rcases SuiteNode.step_some ho with ⟨M', e, he, -⟩ | ⟨i', op', k, he, hk, -, hout, hst⟩ |
      ⟨_, he, -⟩
  · cases he
  rotate_left
  · cases he
  · cases he
    have hkx : k.ikPk = x.ikPk := by
      have : (n.housekeep C now).keys[i]? = some (Pqsm.housekeep now (n.view C x)).keyPart := by
        simp [SuiteNode.housekeep, hx]
      rw [this] at hk
      cases hk
      rfl
    have hsent := (nodeOp_sent C rl now ((n.housekeep C now).view C k) op).2 o hout
    have hI' := (hI.step (rl := rl) (now := now) (op := .key i op))
    have hmem : (nodeOp C rl now ((n.housekeep C now).view C k) op).1.keyPart
        ∈ (n.step C rl now (.key i op)).1.keys := by
      rw [hst]
      have hi : i < (n.housekeep C now).keys.length := (List.getElem?_eq_some_iff.mp hk).1
      exact List.mem_iff_getElem?.mpr ⟨i, by
        show ((n.housekeep C now).keys.set i _)[i]? = _
        have hi' : i < n.keys.length := by simpa using hi
        simp [hi']⟩
    have hin : (c, R) ∈ (nodeOp C rl now ((n.housekeep C now).view C k) op).1.sent := by
      rcases hc with ⟨rfl, rfl⟩ | ⟨ns, nn, h, rfl, rfl⟩ <;> exact hsent
    have hF := nodeOp_facts C rl now ((n.housekeep C now).view C k) op
    have habs := hI' _ hmem (c, R) hin
    have hid : ((nodeOp C rl now ((n.housekeep C now).view C k) op).1.keyPart).nid C
        (n.step C rl now (.key i op)).1.suite = x.nid C n.suite := by
      show nodeId C (n.step C rl now (.key i op)).1.suite
          (nodeOp C rl now ((n.housekeep C now).view C k) op).1.ikPk = nodeId C n.suite x.ikPk
      rw [(SuiteNode.step_supports C rl now n _).1, hF.ikPk]
      show nodeId C n.suite k.ikPk = _
      rw [hkx]
    rw [hid] at habs
    apply checkRetirement_recorded habs
    have e1 := SuiteNode.step_supports C rl now n (.key i op)
    simp only [view_supports, view_suite, e1.1, e1.2]
    exact hM

/-! ## T3/T8 (former B1): Fetches, Bundles and one-time prekeys are per suite -/

/-- The view of a key after the deletions that are due is the state of that
    key after them (`housekeep` of `Owner.lean`): an operation with key `i`
    of a suite is `nodeStep` on the view of that key. -/
theorem view_housekeep (C : Crypto) (now : Nat) (n : SuiteNode) (k : KeyState) :
    (n.housekeep C now).view C ((Pqsm.housekeep now (n.view C k)).keyPart)
      = Pqsm.housekeep now (n.view C k) := by
  have h1 : (n.housekeep C now).peersAny = n.peersAny := by
    funext N
    simp [SuiteNode.peersAny, SuiteNode.housekeep, List.any_map, Function.comp_def,
      State.keyPart, Pqsm.housekeep, SuiteNode.view]
  have h2 : (n.housekeep C now).ownIds C = n.ownIds C := by
    simp [SuiteNode.ownIds, SuiteNode.housekeep, List.map_map, Function.comp_def, KeyState.nid,
      State.keyPart, Pqsm.housekeep, SuiteNode.view]
  unfold SuiteNode.view
  rw [h1, h2]
  rfl

theorem housekeep_keys_get (C : Crypto) (now : Nat) (n : SuiteNode) (i : Nat) :
    (n.housekeep C now).keys[i]? = (n.keys[i]?).map fun k => (Pqsm.housekeep now (n.view C k)).keyPart := by
  simp [SuiteNode.housekeep]

/-- An operation with key `i` is `nodeStep` (deletions due, then `nodeOp`) on
    the view of that key. -/
theorem SuiteNode.step_key_out {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} {o : NodeOut} (h : (n.step C rl now op).2 = some o) :
    (∃ M e, op = .recv M ∧ o = .event e ∧
      (n.housekeep C now).recv C rl now M = some ((n.step C rl now op).1, e)) ∨
    (∃ i op' k, op = .key i op' ∧ n.keys[i]? = some k ∧ op'.isRecv = false ∧
      (nodeStep C rl now (n.view C k) op').2 = some o ∧
      (n.step C rl now op).1 = (n.housekeep C now).put i (nodeStep C rl now (n.view C k) op').1) ∨
    (∃ N, op = .fetch N ∧ o = .fetch (sendFetch ((n.housekeep C now).suiteView C) N).2 ∧
      (n.step C rl now op).1 =
        { n.housekeep C now with pendingFetches := N :: (n.housekeep C now).pendingFetches }) := by
  rcases SuiteNode.step_some h with h1 | ⟨i, op', k, he, hk, hr, ho, hs⟩ | ⟨N, h1, h2, -, h3⟩
  · exact Or.inl h1
  rotate_left
  · exact Or.inr (Or.inr ⟨N, h1, h2, h3⟩)
  · right; left
    rw [housekeep_keys_get] at hk
    obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [view_housekeep] at ho hs
    exact ⟨i, op', k0, he, hk0, hr, ho, hs⟩

/-- How the record of the one-time prekeys used changes in one step of the
    suite: as in `sendRun`, whichever key sends. `t` is any state with the
    suite and the record of `n`. -/
theorem SuiteNode.step_used {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} {t : State} (h1 : t.suite = n.suite) (h2 : t.usedOneTime = n.usedOneTime) :
    match (n.step C rl now op).2 with
    | some (.sealed N ct c b r _ _) =>
      r = selectPrekey t N b ∧
      (n.step C rl now op).1.usedOneTime = (sendFromBundle C t N b ct c []).1.usedOneTime
    | some .forgot => (n.step C rl now op).1.usedOneTime = (forgetExpired t now).usedOneTime
    | _ => (n.step C rl now op).1.usedOneTime = n.usedOneTime := by
  cases ho : (n.step C rl now op).2 with
  | none =>
    simp only
    cases op with
    | recv M =>
      simp only [SuiteNode.step] at ho ⊢
      split at ho
      · cases ho
      · rfl
    | key i op' =>
      simp only [SuiteNode.step] at ho ⊢
      split
      · rename_i k hk
        split
        · rename_i hc
          rw [hk] at ho
          simp only [hc, ↓reduceIte] at ho
          have hf := (nodeOp_facts C rl now ((n.housekeep C now).view C k) op').out
          rw [ho] at hf
          exact hf
        · rfl
      · rfl
    | addKey sk pk => simp only [SuiteNode.step]; split <;> rfl
    | forgetKey i => simp only [SuiteNode.step]; split <;> (try split) <;> rfl
    | fetch N => simp only [SuiteNode.step]; split <;> rfl
  | some o =>
    rcases SuiteNode.step_key_out ho with ⟨M, e, rfl, rfl, hr⟩ | ⟨i, op', k, rfl, hk, -, hout, hs⟩ |
        ⟨N, rfl, rfl, hs⟩
    rotate_right
    · simp only
      rw [hs]
      rfl
    · simp only
      rcases SuiteNode.recv_some hr with ⟨i, k, s', -, -, hrd, he⟩ | ⟨-, s', hrd, he⟩
      · rw [he]
        have := (recv_facts hrd).2.2.2.2.1
        cases hre : retirementOf M e with
        | none => exact this
        | some p => obtain ⟨N, R⟩ := p; exact this
      · rw [he]
        exact (recv_facts hrd).2.2.2.2.1
    · have hf := (nodeStep_facts C rl now (n.view C k) op').out
      rw [hout] at hf
      have e1 : (Pqsm.housekeep now (n.view C k)).suite = t.suite := h1.symm
      have e2 : (Pqsm.housekeep now (n.view C k)).usedOneTime = t.usedOneTime := h2.symm
      rw [hs]
      cases o with
      | sealed N ct c b r q M =>
        exact ⟨hf.2.1.trans (selectPrekey_congr e1 e2 N b),
          hf.2.2.1.trans (sendFromBundle_used_congr C e1 e2 N b ct c [] [])⟩
      | forgot =>
        show (nodeStep C rl now (n.view C k) op').1.usedOneTime = (forgetExpired t now).usedOneTime
        rw [hf]; simp only [forgetExpired]; rw [e2]
      | event e => exact hf
      | fetch M => exact hf
      | prekey k id => exact hf.1
      | publish M => exact hf.1
      | revocation M => exact hf.1
      | rotation ns nn hh M => exact hf.1
      | successorSig X nid sig => exact hf.1

theorem SuiteNode.run_cons (C : Crypto) (rl : RateLimit) (n : SuiteNode) (now : Nat)
    (op : SuiteOp) (rest : List (Nat × SuiteOp)) :
    n.run C rl ((now, op) :: rest) =
      (((n.step C rl now op).1.run C rl rest).1,
       ((n.step C rl now op).2.map fun o => (now, o)).toList
         ++ ((n.step C rl now op).1.run C rl rest).2) := rfl

/-- The sealed messages that a suite run sends are those of `sendRun` over the
    sends and forgettings of the run, from the record of the suite: all the
    keys of the suite share one record. -/
theorem SuiteNode.run_sendRun (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × SuiteOp)) (n : SuiteNode) (t : State), t.suite = n.suite →
    t.usedOneTime = n.usedOneTime →
    (n.run C rl ops).2.filterMap (sealedOut n.suite)
      = (sendRun C t ((n.run C rl ops).2.filterMap sendEventOut)).2
  | [], _, _, _, _ => rfl
  | (now, op) :: rest, n, t, h1, h2 => by
    rw [SuiteNode.run_cons, List.filterMap_append, List.filterMap_append]
    have hsu := (SuiteNode.step_supports C rl now n op).1
    have hu := SuiteNode.step_used (C := C) (rl := rl) (now := now) (op := op) h1 h2
    have same : (n.step C rl now op).1.usedOneTime = n.usedOneTime →
        ((n.step C rl now op).1.run C rl rest).2.filterMap (sealedOut n.suite)
          = (sendRun C t (((n.step C rl now op).1.run C rl rest).2.filterMap sendEventOut)).2 := by
      intro e
      have ih := SuiteNode.run_sendRun C rl rest (n.step C rl now op).1 t (h1.trans hsu.symm)
        (h2.trans e.symm)
      rw [hsu] at ih
      exact ih
    cases hout : (n.step C rl now op).2 with
    | none => rw [hout] at hu; exact same hu
    | some out =>
      rw [hout] at hu
      cases out with
      | sealed N ct c b r q M =>
        have ih := SuiteNode.run_sendRun C rl rest (n.step C rl now op).1
          (sendFromBundle C t N b ct c []).1 (h1.trans hsu.symm) hu.2.symm
        rw [hsu] at ih
        simp only [Option.map_some, Option.toList_some, List.filterMap_cons, sealedOut,
          sendEventOut, List.filterMap_nil, List.singleton_append, sendRun]
        rw [ih, ← h1, hu.1]
      | forgot =>
        have ih := SuiteNode.run_sendRun C rl rest (n.step C rl now op).1 (forgetExpired t now)
          (h1.trans hsu.symm) hu.symm
        rw [hsu] at ih
        simp only [Option.map_some, Option.toList_some, List.filterMap_cons, sealedOut,
          sendEventOut, List.filterMap_nil, List.singleton_append, sendRun, List.nil_append]
        exact ih
      | event e => exact same hu
      | fetch M => exact same hu
      | prekey k id => exact same hu
      | publish M => exact same hu
      | revocation M => exact same hu
      | rotation ns nn hh M => exact same hu
      | successorSig X nid sig => exact same hu

theorem SuiteNode.run_times (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × SuiteOp)) (n : SuiteNode), ∀ y ∈ (n.run C rl ops).2,
      ∃ op, (y.1, op) ∈ ops
  | [], _, y, hy => by simp [SuiteNode.run] at hy
  | (now, op) :: rest, n, y, hy => by
    rw [SuiteNode.run_cons] at hy
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hy
    rcases hy with ⟨out, -, rfl⟩ | hy
    · exact ⟨op, List.mem_cons_self ..⟩
    · obtain ⟨op', h⟩ := SuiteNode.run_times C rl rest _ y hy
      exact ⟨op', List.mem_cons_of_mem _ h⟩

theorem SuiteNode.run_sendOk (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × SuiteOp)) (n : SuiteNode), ops.Pairwise (fun a b => a.1 ≤ b.1) →
    SendOk ((n.run C rl ops).2.filterMap sendEventOut)
  | [], _, _ => trivial
  | (now, op) :: rest, n, hp => by
    rw [SuiteNode.run_cons, List.filterMap_append]
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hp
    have ih := SuiteNode.run_sendOk C rl rest (n.step C rl now op).1 hrest
    have htimes : ∀ e' ∈ ((n.step C rl now op).1.run C rl rest).2.filterMap sendEventOut,
        now ≤ e'.time := by
      intro e' he'
      obtain ⟨y, hy, hye⟩ := List.mem_filterMap.mp he'
      obtain ⟨op', hop'⟩ := SuiteNode.run_times C rl rest _ y hy
      rw [sendEventOut_time hye]
      exact hhead _ hop'
    cases hout : (n.step C rl now op).2 with
    | none => exact ih
    | some out =>
      cases out with
      | sealed N ct c b r q M =>
        rcases SuiteNode.step_key_out hout with ⟨M', e, -, he, -⟩ | ⟨i, op', k, -, -, -, ho, -⟩ |
            ⟨_, -, he, -⟩
        · cases he
        rotate_left
        · cases he
        · obtain ⟨-, -, hk, hl, -⟩ := T10_no_send_to_retired C rl now (n.view C k) op' N ct c b r q M ho
          show SendOk (SendEvent.send now N b ct c [] :: _)
          exact ⟨htimes, ⟨by rw [hk]; decide, hl⟩, ih⟩
      | forgot =>
        show SendOk (SendEvent.forget now :: _)
        exact ⟨htimes, trivial, ih⟩
      | _ => exact ih

/-- T3 (spec "Node State": the one-time prekeys that it has encrypted a
    message to are held per suite; "A sender MUST NOT encrypt two messages to
    the same one-time prekey"; former finding B1). In any run of a node with
    any number of identity keys of one suite whose times never decrease, if
    the node encrypts two Sealed Messages (in this order, with the same key or
    with two different keys) to the same one-time prekey (suite, recipient,
    `prekey_id`), the second is sent strictly after the `not_after` of the
    record used for the first. -/
theorem T3_suite_one_time_once (C : Crypto) (rl : RateLimit) (n : SuiteNode)
    (ops : List (Nat × SuiteOp)) (hp : ops.Pairwise (fun a b => a.1 ≤ b.1)) :
    ((n.run C rl ops).2.filterMap (sealedOut n.suite)).Pairwise
      (fun x y => x.2.2.2.kind = 2 → y.2.2.2.kind = 2 →
        x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → x.2.2.2.prekeyId = y.2.2.2.prekeyId →
        x.2.2.2.notAfter < y.1) := by
  let t : State := n.view C { ikPk := [], ikSk := [] }
  rw [SuiteNode.run_sendRun C rl ops n t rfl rfl]
  exact T3_sender_one_time_once C t _ (SuiteNode.run_sendOk C rl ops n hp)

theorem list_set_self {α : Type} {l : List α} {i : Nat} {v : α} (h : l[i]? = some v) :
    l.set i v = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
    simp [hi, hv]
  · simp [hij]

/-- A Bundle accepted in one state is rejected in a state of the same suite
    that has no outstanding Fetch for its Node Identifier. -/
theorem processBundle_replay {C : Crypto} {now now' : Nat} {s t s' : State} {M N : Bytes}
    {b : BundleBody} (hs : t.suite = s.suite) (hp : processBundle C now s M = some (s', N, b))
    (hN : N ∉ t.pendingFetches) : processBundle C now' t M = none := by
  unfold processBundle at hp ⊢
  rw [hs]
  simp only [bind, Option.bind_eq_some_iff] at hp
  obtain ⟨msg, hd, hp⟩ := hp
  simp only [bind, hd, Option.bind_some]
  split at hp
  · rename_i bb hbb
    simp only [Option.bind_eq_some_iff, check_eq_some, pure, Option.some.injEq,
      Prod.mk.injEq] at hp
    obtain ⟨-, -, -, -, b', -, -, rfl, -⟩ := hp
    have : (t.pendingFetches.contains (nodeId C s.suite bb.ik)) = false := by
      simpa using hN
    rw [this]; rfl
  · cases hp

/-- T8 (spec "Node State": outstanding Fetches and held Bundles are per suite;
    former finding B1). A Bundle that answers a Fetch is processed with the
    state of the suite, once: the node holds it once (whatever the number of
    its identity keys), the Fetch is no longer outstanding, and no key's state
    changes. If that was the only outstanding Fetch for `N`, the same Bundle
    is rejected afterwards, at any time. -/
theorem T8_suite_bundle_once {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M N : Bytes} {b : BundleBody} (h : n.recv C rl now M = some (n', .bundle N b)) :
    n'.bundles = n.bundles ++ [(N, b)] ∧ n'.pendingFetches = n.pendingFetches.erase N ∧
    n'.keys = n.keys ∧
    (n.pendingFetches.count N = 1 → ∀ now', n'.recv C rl now' M = none) := by
  have hpart : n'.bundles = n.bundles ++ [(N, b)] ∧ n'.pendingFetches = n.pendingFetches.erase N ∧
      n'.keys = n.keys := by
    rcases SuiteNode.recv_some h with ⟨i, k, s', -, hk, hr, rfl⟩ | ⟨hk0, s', hr, rfl⟩
    · obtain ⟨hs', -, -, -⟩ := processBundle_some (receiveDetailed_bundle hr)
      subst hs'
      refine ⟨rfl, rfl, ?_⟩
      simp only [retirementOf, SuiteNode.noteAccepted, SuiteNode.put]
      exact list_set_self hk
    · obtain ⟨hs', -, -, -⟩ := processBundle_some (receiveDetailed_bundle hr)
      subst hs'
      refine ⟨rfl, rfl, ?_⟩
      simp [SuiteNode.put, hk0]
  refine ⟨hpart.1, hpart.2.1, hpart.2.2, fun hc now' => ?_⟩
  have hN : N ∉ n'.pendingFetches := by
    rw [hpart.2.1]
    intro hm
    have := List.count_erase_self (a := N) (l := n.pendingFetches)
    rw [hc] at this
    exact (List.count_eq_zero.mp this) hm
  obtain ⟨v, s', hr, -, hsu', -, -, hv2, -, -⟩ := SuiteNode.recv_retired_eq h
  have hb := receiveDetailed_bundle hr
  obtain ⟨hd, body, -, hh, -, hcases⟩ := receiveDetailed_cases' hr
  have hty : hd.type = .bundle := by
    rcases hcases with ⟨a, he, -⟩ | ⟨N', b', he, ht, -⟩ | ⟨N', st, he, -⟩ <;> cases he; exact ht
  cases hrecv : n'.recv C rl now' M with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨n'', e2⟩ := r
    obtain ⟨v2, s'', hr2, -, -, -, -, hv2', -, hvp⟩ := SuiteNode.recv_retired_eq hrecv
    obtain ⟨hd2, body2, -, hh2, -, hcases2⟩ := receiveDetailed_cases' hr2
    have hsuite : v2.suite = v.suite := by rw [hv2', hsu', hv2]
    rw [hsuite] at hh2
    rw [hh] at hh2
    simp only [Option.some.injEq, Prod.mk.injEq] at hh2
    obtain ⟨rfl, rfl⟩ := hh2
    rcases hcases2 with ⟨a, -, ht, -⟩ | ⟨N', b', -, -, hb2⟩ | ⟨N', st, -, ht, -⟩
    · rw [hty] at ht; cases ht
    · rw [processBundle_replay (now' := now') hsuite hb (by rw [hvp]; exact hN)] at hb2
      cases hb2
    · rw [hty] at ht; rcases ht with ht | ht <;> cases ht

/-! ## A supported suite without any identity key (spec "Node State") -/

/-- In the state of a suite without identity key, no Node Identifier is one
    of the node's own. -/
theorem suiteView_not_own (C : Crypto) {n : SuiteNode} (hk : n.keys = []) (N : Bytes) :
    (n.suiteView C).isOwnId C N = false := by
  simp [State.isOwnId, SuiteNode.suiteView, SuiteNode.view, SuiteNode.ownIds, hk]

/-- T9 (spec "Node State": "A node that supports a suite without having an
    identity key of it can thus fetch and process the Bundles and Retirement
    messages of that suite, for example those of a successor"; "Processing a
    Retirement Message": "the node SHOULD send a Fetch for it: a relay that
    holds a Retirement message for the successor answers with it, and the
    node then accepts it"; replaces the former
    `Defect_successor_in_keyless_suite_unlearnable`). The state of a suite in
    which the node has no identity key, with a Fetch outstanding for `N`,
    accepts every valid Retirement message for `N` that changes its status:
    the status is recorded in the suite's table, the Fetch is no longer
    outstanding, and the suite still has no key. -/
theorem T9_keyless_suite_learns {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {M N : Bytes} {c : RetClaim} {st : RetStatus} (hk : n.keys = [])
    (hM : parseRetirement C n.supports n.suite M = some (N, c)) (hf : N ∈ n.pendingFetches)
    (hst : nextStatus c (n.retired N) = some st) :
    ∃ n', n.recv C rl now M = some (n', .retirement N st) ∧ n'.retired N = some st ∧
      N ∉ n'.pendingFetches ∧ n'.keys = [] := by
  have hcon : concernedBy C (n.suiteView C) none N = true :=
    concernedBy_iff.mpr (Or.inl (by simp [State.concerned, SuiteNode.suiteView, SuiteNode.view, hf]))
  have hck : checkRetirement C (n.suiteView C) none M = some (N, st) :=
    checkRetirement_some.mpr ⟨c, hM, hcon, hst⟩
  have hrd : receiveDetailed C rl now (n.suiteView C) M
      = some (applyRetirement C now (n.suiteView C) N st, .retirement N st) := by
    rw [receiveDetailed_of_retirement (s := n.suiteView C) hM]
    simp [processRetirement, hck]
  refine ⟨n.put 0 (applyRetirement C now (n.suiteView C) N st), ?_, ?_, ?_, ?_⟩
  · unfold SuiteNode.recv
    rw [SuiteNode.stateFor_retirement hM]
    simp only [hk, List.getElem?_nil, ↓reduceIte, hrd]
  · simp [SuiteNode.put, applyRetirement]
  · simp [SuiteNode.put, applyRetirement]
  · simp [SuiteNode.put, hk]

/-- "can thus fetch": a suite state with or without identity key sends a
    Fetch for any `N` that it has not recorded as revoked; the Fetch is then
    outstanding, and nothing else changes but the deletions that are due.
    With `T9_keyless_suite_learns`: a node that supports the suite of a
    successor without a key of it fetches the successor and learns its
    retirement from the answer. -/
theorem T9_suite_fetch_outstanding (C : Crypto) (rl : RateLimit) (now : Nat) (n : SuiteNode)
    (N : Bytes) (hN : n.retired N ≠ some .revoked) :
    (n.step C rl now (.fetch N)).2 = some (.fetch (sendFetch ((n.housekeep C now).suiteView C) N).2) ∧
    N ∈ (n.step C rl now (.fetch N)).1.pendingFetches ∧
    (n.step C rl now (.fetch N)).1.keys = (n.housekeep C now).keys ∧
    (n.step C rl now (.fetch N)).1.retired = n.retired := by
  have hN' : (n.housekeep C now).retired N ≠ some .revoked := hN
  simp only [SuiteNode.step, hN', ↓reduceIte]
  exact ⟨trivial, List.mem_cons_self .., trivial, rfl⟩

/-- T9, for the whole node: a node that supports suite `X` and has a state
    for it (with or without identity key) processes the Retirement messages
    of suite `X` with that state. With the state of `X` keyless and a Fetch
    outstanding for the successor `N`, it accepts the successor's
    Retirement message. -/
theorem T9_supported_suite_learns {C : Crypto} {rl : RateLimit} {now : Nat} {pn : PNode}
    {X : Suite} {n : SuiteNode} {M N : Bytes} {c : RetClaim} {st : RetStatus}
    (hX : pn.suites X = some n) (hb : Suite.ofByte (M.getD 2 0).toNat = some X)
    (hk : n.keys = []) (hM : parseRetirement C n.supports n.suite M = some (N, c))
    (hf : N ∈ n.pendingFetches) (hst : nextStatus c (n.retired N) = some st) :
    ∃ pn' n', pn.recv C rl now M = some (pn', .retirement N st) ∧ pn'.suites X = some n' ∧
      n'.retired N = some st := by
  obtain ⟨n', h1, h2, -, -⟩ := T9_keyless_suite_learns (rl := rl) (now := now) hk hM hf hst
  refine ⟨⟨fun Y => if Y = X then some n' else pn.suites Y⟩, n', ?_, by simp, h2⟩
  unfold PNode.recv
  rw [hb]
  simp only [hX, h1, Option.map_some]

/-- "It rejects a message of a suite that it does not support." -/
theorem T9_unsupported_suite_rejected (C : Crypto) (rl : RateLimit) (now : Nat)
    (pn : PNode) (X : Suite) (hX : pn.suites X = none) (M : Bytes)
    (hM : Suite.ofByte (M.getD 2 0).toNat = some X) : pn.recv C rl now M = none := by
  unfold PNode.recv
  rw [hM]
  simp only [hX]

/-- A suite without identity key accepts no Sealed Message ("cannot send
    Sealed Messages in it"; step 4: no `receiver` is its own). -/
theorem T9_keyless_no_sealed {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M : Bytes} {a : Accepted} (hk : n.keys = []) : n.recv C rl now M ≠ some (n', .sealed a) := by
  intro h
  rcases SuiteNode.recv_some h with ⟨i, k, s', -, hki, -⟩ | ⟨-, s', hr, -⟩
  · rw [hk] at hki; cases hki
  · obtain ⟨hd, body, -, hh, -, hcases⟩ := receiveDetailed_cases' hr
    have ht : hd.type = .sealed := by
      rcases hcases with ⟨a', he, ht, -⟩ | ⟨N', b', he, -⟩ | ⟨N', st, he, -⟩ <;> cases he; exact ht
    unfold SuiteNode.recv at h
    have hh' : (headerCodec (· == n.suite)).dec M = some (hd, body) := hh
    simp [SuiteNode.stateFor, hh', ht, SuiteNode.keyIndex, hk] at h

/-- T10 ("can thus fetch … but cannot send Sealed Messages in it"). A suite
    without identity key, in a step that adds no key, produces only a Fetch
    (for a Node Identifier that it has not recorded as revoked) or a received
    event other than a Sealed Message: no Sealed Message, no Publish, no
    Retirement message. -/
theorem T10_keyless_sends_nothing {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} {o : NodeOut} (hk : n.keys = []) (h : (n.step C rl now op).2 = some o) :
    (∃ e, o = .event e ∧ ∀ a, e ≠ .sealed a) ∨
    (∃ N, o = .fetch (sendFetch ((n.housekeep C now).suiteView C) N).2 ∧
      n.retired N ≠ some .revoked) := by
  rcases SuiteNode.step_some h with ⟨M, e, -, rfl, hr⟩ | ⟨i, op', k, -, hki, -⟩ |
      ⟨N, -, rfl, hrev, -⟩
  · refine Or.inl ⟨e, rfl, fun a he => ?_⟩
    subst he
    have hk' : (n.housekeep C now).keys = [] := by simp [SuiteNode.housekeep, hk]
    exact T9_keyless_no_sealed hk' hr
  · simp [SuiteNode.housekeep, hk] at hki
  · exact Or.inr ⟨N, rfl, hrev⟩

/-! ## Limits of delivery in Retirement Notices (spec "Retiring One's Own Identity Key") -/

theorem parseInner_sequence_lt {X : Suite} {pt : Bytes} {m : InnerMessage}
    (h : parseInner X pt = some m) : m.sequence < 18446744073709551616 := by
  unfold parseInner at h
  simp only [bind, Option.bind_eq_some_iff, check_eq_some, pure] at h
  obtain ⟨-, -, ⟨m', r⟩, hd, h⟩ := h
  simp only [Option.some.injEq] at h
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h
  have hw := ((innerFieldsCodec X).sound _ _ _ hd).1
  simp only [innerFieldsCodec, Codec.iso, Codec.seq, Codec.uint] at hw
  have := hw.1.2.2.2.1
  simpa using this

/-- Limit (spec "Retiring One's Own Identity Key": "as long as it holds the
    key and the peer accepts its `sequence`"; "an attacker that holds a copy
    of the key can push the peer's `last_sequence` out of reach"). A node
    whose peer record for `N` has `last_sequence` = 2^64 - 1 accepts no
    Sealed Message from `N` any more, Retirement Notices included. -/
theorem Limit_peer_sequence_out_of_reach {C : Crypto} {rl : RateLimit} {now : Nat}
    {s s' : State} {M : Bytes} {a : Accepted} {r : PeerRecord}
    (hp : s.peers a.inner.sender = some r) (hr : r.lastSequence = 18446744073709551615) :
    receiveSealedDetailed C rl now s M ≠ some (s', a) := by
  intro h
  obtain ⟨hA, -⟩ := receive_iff.mp h
  have hf := hA.fresh
  have hlt := parseInner_sequence_lt hA.inner
  simp only [seqFresh, hp, hr, decide_eq_true_eq] at hf
  omega

/-- Limit ("as long as … the peer accepts its `sequence`", own side): a key
    whose sequence counter is at 2^64 - 1 sends no Sealed Message, Retirement
    Notices included. -/
theorem Limit_sequence_exhausted_no_notice (C : Crypto) (rl : RateLimit) (now : Nat) (s : State)
    (op : NodeOp) (hs : s.sequence = 18446744073709551615) {N : Bytes} {ct : Nat} {c : Bytes}
    {b : BundleBody} {r : PrekeyRecord} {q : Nat} {M : Bytes} :
    (nodeStep C rl now s op).2 ≠ some (.sealed N ct c b r q M) := by
  intro h
  have hf := (nodeStep_facts C rl now s op).out
  rw [h] at hf
  have e1 : (housekeep now s).sequence = s.sequence := rfl
  have := hf.2.2.2.1
  have := hf.2.2.2.2.2.1
  omega

/-- T9 ("such a peer still gets the message from a relay with a Fetch"). A
    node that has a peer record for `N` — whatever its `last_sequence` — is
    concerned by `N` (rule 2) and accepts a valid Retirement message for `N`
    received as a message of type 0x05 or 0x06 (for example in the answer of
    a relay to a Fetch) that changes the status of `N`. -/
theorem T9_peer_gets_retirement_directly {C : Crypto} {rl : RateLimit} {now : Nat} {s : State}
    {M N : Bytes} {c : RetClaim} {st : RetStatus} {r : PeerRecord} (hp : s.peers N = some r)
    (hM : parseRetirement C s.supports s.suite M = some (N, c))
    (hst : nextStatus c (s.retired N) = some st) :
    receive C rl now s M = some (applyRetirement C now s N st, .retirement N st) :=
  T9_rules_complete (checkRetirement_some.mpr ⟨c, hM,
    concernedBy_iff.mpr (Or.inl (by simp [State.concerned, hp])), hst⟩)

/-! ## Findings -/


/-! ## T10 (round nine, B3/C2): no Rotation of an own key that the node did not sign -/

/-- The Rotations that the node signs in a run: those sent by a `rotate`
    operation of one of its keys (the only operation that signs one). -/
def SuiteNode.signedRot (C : Crypto) (rl : RateLimit) : SuiteNode → List (Nat × SuiteOp) → List Bytes
  | _, [] => []
  | n, (now, op) :: rest =>
    (match op, (n.step C rl now op).2 with
     | .key _ op', some (.rotation _ _ _ M) => if op'.isRotate then [M] else []
     | _, _ => []) ++ SuiteNode.signedRot C rl (n.step C rl now op).1 rest

/-- Every Rotation kept by a key of the suite is in `L`. -/
def RotKept (n : SuiteNode) (L : List Bytes) : Prop :=
  ∀ k ∈ n.keys, ∀ ns nn hh M, (RetClaim.rotate ns nn hh, M) ∈ k.sent → M ∈ L

theorem RotKept.mono {n : SuiteNode} {L L' : List Bytes} (h : RotKept n L) (hL : ∀ x ∈ L, x ∈ L') :
    RotKept n L' := fun k hk ns nn hh M hm => hL _ (h k hk ns nn hh M hm)

theorem RotKept.housekeep {C : Crypto} {n : SuiteNode} {L : List Bytes} (now : Nat)
    (h : RotKept n L) : RotKept (n.housekeep C now) L := by
  intro k hk ns nn hh M hm
  simp only [SuiteNode.housekeep, List.mem_map] at hk
  obtain ⟨k0, hk0, rfl⟩ := hk
  exact h k0 hk0 ns nn hh M hm

theorem RotKept.recv {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode} {M : Bytes}
    {e : Event} {L : List Bytes} (h : RotKept n L) (hr : n.recv C rl now M = some (n', e)) :
    RotKept n' L := by
  rcases SuiteNode.recv_some hr with ⟨i, k, s', -, hki, hrd, rfl⟩ | ⟨hk0, s', -, rfl⟩
  · have hkey : ∀ x ∈ (n.put i { s' with own := k.own }).keys, ∀ ns nn hh M,
        (RetClaim.rotate ns nn hh, M) ∈ x.sent → M ∈ L := by
      intro x hx ns nn hh M hm
      rcases mem_set_cases hx with hx | rfl
      · exact h x hx ns nn hh M hm
      · have e1 : s'.sent = k.sent := recv_sent hrd
        exact h k (List.mem_of_getElem? hki) ns nn hh M (by rw [← e1]; exact hm)
    cases hre : retirementOf M e with
    | none => exact hkey
    | some p =>
      obtain ⟨N, R⟩ := p
      intro x hx ns nn hh M hm
      rw [noteAccepted_keys, List.mem_map] at hx
      obtain ⟨x0, hx0, rfl⟩ := hx
      split at hm
      · exact hkey x0 hx0 ns nn hh M hm
      · exact hkey x0 hx0 ns nn hh M hm
  · intro x hx
    simp [SuiteNode.put, hk0] at hx

/-- One step keeps `RotKept`, adding the Rotation that it signs, if any. -/
theorem RotKept.step {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode} {op : SuiteOp}
    {L : List Bytes} (h : RotKept n L) :
    RotKept (n.step C rl now op).1 (L ++ SuiteNode.signedRot C rl n [(now, op)]) := by
  have hH := (h.housekeep (C := C) now).mono (L' := L ++ SuiteNode.signedRot C rl n [(now, op)])
    (fun x hx => List.mem_append_left _ hx)
  cases op with
  | recv M =>
    simp only [SuiteNode.step]
    split
    · rename_i n' e hr; exact hH.recv hr
    · exact hH
  | key i op' =>
    simp only [SuiteNode.step] at hH ⊢
    split
    · rename_i k hk
      split
      · intro x hx ns nn hh M hm
        rcases mem_set_cases hx with hx | rfl
        · exact hH x hx ns nn hh M hm
        · rcases (nodeOp_rot_origin C rl now ((n.housekeep C now).view C k) op').1 ns nn hh M hm with
            hm | ⟨ho, hrot⟩
          · exact hH k (List.mem_of_getElem? hk) ns nn hh M hm
          · apply List.mem_append_right
            simp only [SuiteNode.signedRot, SuiteNode.step, hk, List.append_nil]
            rename_i hc
            simp only [hc, ↓reduceIte, ho, hrot, List.mem_singleton]
      · exact hH
    · exact hH
  | addKey sk pk =>
    simp only [SuiteNode.step]
    split
    · exact hH
    · intro x hx ns nn hh M hm
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hH x hx ns nn hh M hm
      · cases hm
  | forgetKey i =>
    simp only [SuiteNode.step]
    split
    · rename_i k hk
      split
      · intro x hx ns nn hh M hm
        rcases mem_set_cases hx with hx | rfl
        · exact hH x hx ns nn hh M hm
        · exact hH k (List.mem_of_getElem? hk) ns nn hh M hm
      · exact hH
    · exact hH
  | fetch N =>
    simp only [SuiteNode.step]
    split
    · exact hH
    · exact hH

theorem housekeep_ownIds (C : Crypto) (now : Nat) (n : SuiteNode) :
    (n.housekeep C now).ownIds C = n.ownIds C := by
  simp [SuiteNode.ownIds, SuiteNode.housekeep, List.map_map, Function.comp_def, KeyState.nid,
    State.keyPart, Pqsm.housekeep, SuiteNode.view]

/-- Only `send` produces a Sealed Message. -/
theorem nodeOp_sealed_send {C : Crypto} {rl : RateLimit} {now : Nat} {s : State} {op : NodeOp}
    {N : Bytes} {ct : Nat} {c : Bytes} {b : BundleBody} {r : PrekeyRecord} {q : Nat} {M : Bytes}
    (h : (nodeOp C rl now s op).2 = some (.sealed N ct c b r q M)) :
    ∃ N0 rand, op = .send N0 ct c rand := by
  cases op with
  | send N0 ct0 c0 rand =>
    refine ⟨N0, rand, ?_⟩
    simp only [nodeOp] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, NodeOut.sealed.injEq] at h
        rw [h.2.1, h.2.2.1]
      · cases h
    · cases h
  | recv M0 =>
    simp only [nodeOp] at h
    split at h <;> simp at h
  | _ =>
    exfalso
    simp only [nodeOp] at h
    repeat' split at h
    all_goals simp at h

/-- What one step sends: a Rotation sent as type 0x06 is kept (in `L`) or
    signed in this step; a Retirement Notice, signed with any key of the
    suite, whose content is a Rotation for one of the node's own Node
    Identifiers carries a kept copy. -/
theorem SuiteNode.step_rot_signed {C : Crypto} {rl : RateLimit} {now : Nat} {n : SuiteNode}
    {op : SuiteOp} {L : List Bytes} (h : RotKept n L) {o : NodeOut}
    (ho : (n.step C rl now op).2 = some o) :
    (∀ ns nn hh M, o = .rotation ns nn hh M → M ∈ L ++ SuiteNode.signedRot C rl n [(now, op)]) ∧
    (∀ N c b r q M N' ns nn hh, o = .sealed N 4 c b r q M →
      parseRetirement C (fun _ => true) n.suite c = some (N', .rotate ns nn hh) →
      N' ∈ n.ownIds C → c ∈ L) := by
  have hH := h.housekeep (C := C) now
  cases op with
  | recv M =>
    simp only [SuiteNode.step] at ho
    split at ho
    · simp only [Option.some.injEq] at ho; subst ho
      exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
    · cases ho
  | addKey sk pk => simp only [SuiteNode.step] at ho; split at ho <;> cases ho
  | forgetKey i =>
    simp only [SuiteNode.step] at ho
    split at ho
    · split at ho <;> cases ho
    · cases ho
  | fetch N =>
    simp only [SuiteNode.step] at ho
    split at ho
    · cases ho
    · simp only [Option.some.injEq] at ho; subst ho
      exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
  | key i op' =>
    have ho0 := ho
    simp only [SuiteNode.step] at ho
    split at ho
    · rename_i k hk
      split at ho
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hkm : k ∈ (n.housekeep C now).keys := List.mem_of_getElem? hk
        refine ⟨fun ns nn hh M hoM => ?_, fun N c b r q M N' ns nn hh hoS hp hN' => ?_⟩
        · subst hoM
          rcases (nodeOp_rot_origin C rl now ((n.housekeep C now).view C k) op').2 ns nn hh M ho
            with hm | hrot
          · exact List.mem_append_left _ (hH k hkm ns nn hh M hm)
          · apply List.mem_append_right
            simp only [SuiteNode.signedRot, ho0, hrot, ↓reduceIte, List.append_nil,
              List.mem_singleton]
        · subst hoS
          have hf := (nodeOp_facts C rl now ((n.housekeep C now).view C k) op').out
          rw [ho] at hf
          have hcp := hf.2.2.2.2.2.2.2.2.2 rfl
          have hN'' : N' ∈ (n.housekeep C now).ownIds C := by rw [housekeep_ownIds]; exact hN'
          simp only [SuiteNode.ownIds, List.mem_map] at hN''
          obtain ⟨kj, hkj, rfl⟩ := hN''
          by_cases hsame : kj.nid C (n.housekeep C now).suite = k.nid C (n.housekeep C now).suite
          · obtain ⟨o', -, hcp'⟩ := hcp (.rotate ns nn hh) (by
              show parseRetirement C (fun _ => true) n.suite c = some (k.nid C n.suite, _)
              rw [hp]
              exact congrArg (fun x => some (x, RetClaim.rotate ns nn hh)) hsame)
            exact hH k hkm ns nn hh c hcp'.1
          · -- a notice signed with key `k` for the other key `kj`
            have hall := hc.2
            cases op' with
            | send N0 ct content rand =>
              simp only [SuiteNode.othersAllow] at hall
              have hcont : content = c := by
                have := (nodeOp_facts C rl now ((n.housekeep C now).view C k) (.send N0 ct content rand)).out
                simp only [nodeOp] at ho
                split at ho
                · split at ho
                  · simp only [Option.some.injEq, NodeOut.sealed.injEq] at ho
                    exact ho.2.2.1
                  · cases ho
                · cases ho
              have hct : ct = 4 := by
                simp only [nodeOp] at ho
                split at ho
                · split at ho
                  · simp only [Option.some.injEq, NodeOut.sealed.injEq] at ho
                    exact ho.2.1
                  · cases ho
                · cases ho
              subst hcont hct
              have hp' : parseRetirement C (fun _ => true) (n.housekeep C now).suite content
                  = some (kj.nid C (n.housekeep C now).suite, .rotate ns nn hh) := hp
              rw [hp'] at hall
              simp only [List.all_eq_true] at hall
              have hm : mayCopy ((n.housekeep C now).view C kj) (.rotate ns nn hh) content = true := by
                have := hall kj hkj
                rw [Bool.or_eq_true] at this
                rcases this with h' | h'
                · exfalso
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
                  exact h' ⟨trivial, trivial, hsame⟩
                · exact h'
              cases hko : kj.own with
              | none => simp [mayCopy, SuiteNode.view, hko] at hm
              | some o0 =>
                simp only [mayCopy, SuiteNode.view, hko, Bool.and_eq_true, decide_eq_true_eq] at hm
                exact hH kj hkj _ _ _ content hm.1
            | _ =>
              obtain ⟨_, _, he⟩ := nodeOp_sealed_send ho
              cases he
      · cases ho
    · cases ho

theorem SuiteNode.signedRot_append (C : Crypto) (rl : RateLimit) :
    ∀ (pre post : List (Nat × SuiteOp)) (n : SuiteNode),
      SuiteNode.signedRot C rl n (pre ++ post) =
        SuiteNode.signedRot C rl n pre ++ SuiteNode.signedRot C rl (n.run C rl pre).1 post
  | [], post, n => rfl
  | (now, op) :: pre, post, n => by
    simp only [List.cons_append, SuiteNode.signedRot, SuiteNode.run, List.append_assoc]
    rw [SuiteNode.signedRot_append C rl pre post]

theorem RotKept.run {C : Crypto} {rl : RateLimit} :
    ∀ (ops : List (Nat × SuiteOp)) (n : SuiteNode) (L : List Bytes), RotKept n L →
      RotKept (n.run C rl ops).1 (L ++ SuiteNode.signedRot C rl n ops)
  | [], n, L, h => by simpa [SuiteNode.run, SuiteNode.signedRot] using h
  | (now, op) :: rest, n, L, h => by
    have h1 := h.step (C := C) (rl := rl) (now := now) (op := op)
    have ih := RotKept.run (C := C) (rl := rl) rest _ _ h1
    simp only [SuiteNode.run]
    refine ih.mono fun x hx => ?_
    simp only [SuiteNode.signedRot, List.append_nil, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)

/-- T10 (spec "Retiring One's Own Identity Key": "MUST NOT send a Rotation
    for that key other than the first Rotation that it signed and sent for
    it … In particular, it never sends a Rotation for that key that it did
    not sign itself"; "Processing a Retirement Message": the node "can
    forward a Revocation, but no Rotation that it did not sign"). In every
    run of the state of a suite, with any number of identity keys, from a
    state whose kept Rotations are in `L` (for example none kept, `L = []`),
    at every step: every Rotation that the node sends as a message of type
    0x06 is one that it signed in the run (or was kept at the start), and
    every Retirement Notice that it sends — signed with the key of the
    Rotation or with any other of its keys of the suite — whose content is a
    Rotation for one of its own Node Identifiers carries such a Rotation.
    A Rotation that the node accepted and did not sign is never sent. -/
theorem T10_own_rotation_signed (C : Crypto) (rl : RateLimit) (n : SuiteNode) (L : List Bytes)
    (hL : RotKept n L) (pre : List (Nat × SuiteOp)) (now : Nat) (op : SuiteOp) (o : NodeOut)
    (ho : ((n.run C rl pre).1.step C rl now op).2 = some o) :
    (∀ ns nn hh M, o = .rotation ns nn hh M →
      M ∈ L ++ SuiteNode.signedRot C rl n (pre ++ [(now, op)])) ∧
    (∀ N c b r q M N' ns nn hh, o = .sealed N 4 c b r q M →
      parseRetirement C (fun _ => true) n.suite c = some (N', .rotate ns nn hh) →
      N' ∈ (n.run C rl pre).1.ownIds C → c ∈ L ++ SuiteNode.signedRot C rl n pre) := by
  have hK := RotKept.run (C := C) (rl := rl) pre n L hL
  have hsu : (n.run C rl pre).1.suite = n.suite := by
    clear ho hK hL
    induction pre generalizing n with
    | nil => rfl
    | cons x pre ih =>
      obtain ⟨t, op'⟩ := x
      simp only [SuiteNode.run]
      rw [ih]; exact (SuiteNode.step_supports C rl t n op').1
  obtain ⟨h1, h2⟩ := SuiteNode.step_rot_signed hK ho
  refine ⟨fun ns nn hh M hM => ?_, fun N c b r q M N' ns nn hh hS hp hN => ?_⟩
  · have := h1 ns nn hh M hM
    rw [SuiteNode.signedRot_append]
    simpa [List.append_assoc] using this
  · exact h2 N c b r q M N' ns nn hh hS (by rw [hsu]; exact hp) hN

/-! ## T3/T10 (round nine, B2): no expired prekey, no one-time prekey twice -/

/-- T3 ("A sender MUST NOT encrypt two messages to the same one-time
    prekey", with the MAY "forget an entry after the prekey's `not_after`").
    In any run of a node whose times never decrease — in which it may forget
    the entries after their `not_after` (`forgetUsed`) — no two Sealed
    Messages are encrypted to the same one-time prekey (same suite,
    recipient, `prekey_id` and `not_after`): a second message to it would be
    sent after its `not_after` (`T3_node_one_time_once`), and the node
    encrypts only to prekeys that have not expired
    (`T3_node_one_time_fresh`, `T10_sends_only_to_unexpired`). -/
theorem T3_node_one_time_never_twice (C : Crypto) (rl : RateLimit) (s : State)
    (ops : List (Nat × NodeOp)) (hp : ops.Pairwise (fun a b => a.1 ≤ b.1)) :
    ((nodeRun C rl s ops).2.filterMap (sealedOut s.suite)).Pairwise
      (fun x y => x.2.2.2.kind = 2 → y.2.2.2.kind = 2 →
        ¬ (x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.prekeyId = y.2.2.2.prekeyId ∧
           x.2.2.2.notAfter = y.2.2.2.notAfter)) := by
  have hP := T3_node_one_time_once C rl s ops hp
  have hF := T3_node_one_time_fresh C rl s ops hp
  refine List.Pairwise.imp_of_mem ?_ hP
  intro x y _ hy hxy hk1 hk2 ⟨e1, e2, e3, e4⟩
  have h1 := hxy hk1 hk2 e1 e2 e3
  have h2 := hF y hy hk2
  omega

/-- T3, for a node with any number of identity keys of one suite (they share
    the record of the one-time prekeys used): no two Sealed Messages, sent
    with the same key or with two keys, are encrypted to the same one-time
    prekey, forgetting included. -/
theorem T3_suite_one_time_never_twice (C : Crypto) (rl : RateLimit) (n : SuiteNode)
    (ops : List (Nat × SuiteOp)) (hp : ops.Pairwise (fun a b => a.1 ≤ b.1)) :
    ((n.run C rl ops).2.filterMap (sealedOut n.suite)).Pairwise
      (fun x y => x.2.2.2.kind = 2 → y.2.2.2.kind = 2 →
        ¬ (x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.prekeyId = y.2.2.2.prekeyId ∧
           x.2.2.2.notAfter = y.2.2.2.notAfter)) := by
  have hP := T3_suite_one_time_once C rl n ops hp
  have hF : ∀ y ∈ (n.run C rl ops).2.filterMap (sealedOut n.suite),
      y.2.2.2.kind = 2 → y.1 < y.2.2.2.notAfter := by
    let t : State := n.view C { ikPk := [], ikSk := [] }
    rw [SuiteNode.run_sendRun C rl ops n t rfl rfl]
    exact sendRun_otp_fresh C _ t (SuiteNode.run_sendOk C rl ops n hp)
  refine List.Pairwise.imp_of_mem ?_ hP
  intro x y _ hy hxy hk1 hk2 ⟨e1, e2, e3, e4⟩
  have h1 := hxy hk1 hk2 e1 e2 e3
  have h2 := hF y hy hk2
  omega

/-- T10 ("Sending a Sealed Message", steps 1–2: a Bundle "whose signed
    prekey's `not_after` is greater than now", the one-time prekey only if
    "its `not_after` is greater than now"). Whichever key of the suite sends,
    the prekey that a Sealed Message is encrypted to has not expired. -/
theorem T10_suite_sends_only_to_unexpired {C : Crypto} {rl : RateLimit} {now : Nat}
    {n : SuiteNode} {op : SuiteOp} {N : Bytes} {ct : Nat} {c : Bytes} {b : BundleBody}
    {r : PrekeyRecord} {q : Nat} {M : Bytes}
    (h : (n.step C rl now op).2 = some (.sealed N ct c b r q M)) : now < r.notAfter := by
  rcases SuiteNode.step_key_out h with ⟨M', e, -, he, -⟩ | ⟨i, op', k, -, -, -, ho, -⟩ |
      ⟨_, -, he, -⟩
  · cases he
  · exact T10_sends_only_to_unexpired C rl now (n.view C k) op' ho
  · cases he

/-! ## T8 (round nine, B1): several Fetches for one Node Identifier -/

/-- Receiving a sequence of byte strings, counting the Bundles for `N` that
    are accepted. -/
def bundleRun (C : Crypto) (rl : RateLimit) (N : Bytes) : State → List (Nat × Bytes) → State × Nat
  | s, [] => (s, 0)
  | s, (now, M) :: Ms =>
    match receiveDetailed C rl now s M with
    | some (s', .bundle N' _) =>
      ((bundleRun C rl N s' Ms).1, (if N' = N then 1 else 0) + (bundleRun C rl N s' Ms).2)
    | some (s', _) => bundleRun C rl N s' Ms
    | none => bundleRun C rl N s Ms

theorem count_filter_le {l : List Bytes} {N N' : Bytes} :
    (l.filter (fun n => n != N')).count N ≤ l.count N := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    split
    · simp only [List.count_cons]; omega
    · simp only [List.count_cons]; omega

/-- One accepted message: an accepted Bundle for `N` ends exactly one Fetch
    for `N`; nothing else adds one. -/
theorem receiveDetailed_fetch_count {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M N : Bytes} {e : Event} (h : receiveDetailed C rl now s M = some (s', e)) :
    s'.pendingFetches.count N + (match e with | .bundle N' _ => if N' = N then 1 else 0 | _ => 0)
      ≤ s.pendingFetches.count N := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
  · have hf := T2_accept_frame (C := C) (rl := rl) h
    simp only [Nat.add_zero]
    cases hret : a.retirement with
    | none => rw [(hf.2.2.2.2.2.2.2.2.2.1 hret).2.1]; exact Nat.le_refl _
    | some p =>
      obtain ⟨N0, st⟩ := p
      rw [(hf.2.2.2.2.2.2.2.2.2.2.1 N0 st hret).2.2.2.1]
      exact count_filter_le
  · obtain ⟨rfl, hmem, -, -⟩ := processBundle_some hb
    show (s.pendingFetches.erase N').count N + (if N' = N then 1 else 0) ≤ s.pendingFetches.count N
    by_cases hN : N' = N
    · subst hN
      have := List.count_erase_self (a := N') (l := s.pendingFetches)
      have hpos : 0 < s.pendingFetches.count N' := List.count_pos_iff.mpr hmem
      simp only [ite_true]
      omega
    · have : (s.pendingFetches.erase N').count N = s.pendingFetches.count N := by
        rw [List.count_erase]
        simp [hN]
      simp only [hN, ite_false]
      omega
  · obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    simp only [applyRetirement, Nat.add_zero]
    exact count_filter_le

/-- T8 (spec "Processing a Bundle": "A node can have several Fetches for `N`
    outstanding … Each accepted Bundle for `N` ends exactly one of them").
    With `k` Fetches for `N` outstanding, the node accepts at most `k`
    Bundles for `N` in any sequence of received byte strings (in which it
    sends no other Fetch), and the Bundles accepted and the Fetches still
    outstanding together are at most `k`. -/
theorem T8_bundles_at_most_fetches (C : Crypto) (rl : RateLimit) (N : Bytes) :
    ∀ (Ms : List (Nat × Bytes)) (s : State),
      (bundleRun C rl N s Ms).2 + (bundleRun C rl N s Ms).1.pendingFetches.count N
        ≤ s.pendingFetches.count N
  | [], s => by simp [bundleRun]
  | (now, M) :: Ms, s => by
    simp only [bundleRun]
    cases h : receiveDetailed C rl now s M with
    | none => exact T8_bundles_at_most_fetches C rl N Ms s
    | some p =>
      obtain ⟨s', e⟩ := p
      have h1 := receiveDetailed_fetch_count (N := N) h
      have ih := T8_bundles_at_most_fetches C rl N Ms s'
      cases e with
      | bundle N' b =>
        simp only at h1 ⊢
        omega
      | sealed a => simp only at h1 ⊢; omega
      | retirement N' st => simp only at h1 ⊢; omega

/-- T8/T9 ("an accepted Retirement message for `N` ends all of them"). After
    a Retirement message for `N` is accepted — received directly or in a
    Retirement Notice — no Fetch for `N` is outstanding. -/
theorem T8_retirement_ends_all_fetches {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M N R : Bytes} {e : Event} (h : receiveDetailed C rl now s M = some (s', e))
    (he : retirementOf M e = some (N, R)) : N ∉ s'.pendingFetches := by
  rcases receiveDetailed_cases h with ⟨a, rfl, hs⟩ | ⟨N', b, rfl, hb⟩ | ⟨N', st, rfl, hr⟩
  · have hf := T2_accept_frame (C := C) (rl := rl) h
    simp only [retirementOf, Option.map_eq_some_iff] at he
    obtain ⟨⟨N0, st⟩, hret, he⟩ := he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rw [(hf.2.2.2.2.2.2.2.2.2.2.1 _ st hret).2.2.2.1]
    simp
  · cases he
  · simp only [retirementOf, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨-, rfl⟩ := processRetirement_some.mp hr
    simp [applyRetirement]

/-! ## T3 (round nine, C1): replay protection is per identity key -/

/-- T3 ("Replay protection": "since the signature covers the `receiver`, a
    message cannot be replayed to another identity key"). A Sealed Message
    that the state of one identity key accepts is rejected by the state of
    every other identity key of the node of the same suite: step 4 of each
    key accepts only its own Node Identifier as `receiver`, and `receiver`
    is part of the message. (No cryptographic hypothesis.) -/
theorem T3_accepted_by_one_key {C : Crypto} {rl : RateLimit} {now now' : Nat} {s t s' t' : State}
    {M : Bytes} {a a' : Accepted} (hsu : t.suite = s.suite) (hid : t.ownId C ≠ s.ownId C)
    (h : receiveDetailed C rl now s M = some (s', .sealed a)) :
    receiveDetailed C rl now' t M ≠ some (t', .sealed a') := by
  intro h'
  obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  obtain ⟨hB, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h')
  have h1 := hA.hdr
  have h2 := hB.hdr
  rw [hsu, h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨e1, e2⟩ := h2
  have h3 := hA.sb
  have h4 := hB.sb
  rw [hsu, ← e1, ← e2, h3] at h4
  simp only [Option.some.injEq] at h4
  apply hid
  rw [← hB.rcv, ← hA.rcv, h4]

/-! ## T11 (round nine, C8): the key that accepted a message answers it -/

/-- The answer of a suite to a received byte string `M`, decided in the state
    `n` that received it: the operation of the identity key that processed
    `M` (`stateFor`), sending what `respond` says. -/
def SuiteNode.answerOp (C : Crypto) (app : App) (n : SuiteNode) (M : Bytes) (e : Option Event)
    (rand : Bytes) : Option SuiteOp :=
  match respond C app M e, n.stateFor C M with
  | some (N, ct, c), some i => some (.key i (.send N ct c rand))
  | _, _ => none

/-- T11 (spec "Message Exchanges": "answers with the identity key that
    accepted the message; no other identity key of the node answers for
    it"). The answer to a Sealed Message accepted by a suite is an operation
    of the key `k` that accepted it (its Node Identifier is the `receiver`),
    to the `sender`; for any key of the suite with another Node Identifier —
    for example the successor of a rotated key — the answer is not an
    operation of that key. -/
theorem T11_suite_answer_by_accepting_key {C : Crypto} {rl : RateLimit} {now : Nat} {app : App}
    {n n' : SuiteNode} {M rand : Bytes} {a : Accepted} {op : SuiteOp}
    (h : n.recv C rl now M = some (n', .sealed a))
    (hop : n.answerOp C app M (some (.sealed a)) rand = some op) :
    ∃ i k s' ct c, op = .key i (.send a.inner.sender ct c rand) ∧ n.keys[i]? = some k ∧
      receiveDetailed C rl now (n.view C k) M = some (s', .sealed a) ∧
      a.body.receiver = k.nid C n.suite ∧
      ∀ j kj op', n.keys[j]? = some kj → kj.nid C n.suite ≠ k.nid C n.suite → op ≠ .key j op' := by
  rcases SuiteNode.recv_some h with ⟨i, k, s', hi, hk, hr, -⟩ | ⟨hk0, -, hr, -⟩
  · unfold SuiteNode.answerOp at hop
    rw [hi] at hop
    cases hres : respond C app M (some (.sealed a)) with
    | none => rw [hres] at hop; cases hop
    | some x =>
      obtain ⟨N, ct, c⟩ := x
      rw [hres] at hop
      simp only [Option.some.injEq] at hop
      obtain ⟨a0, ha0, hN, -⟩ := T11_answer_sound C app M _ N ct c hres
      simp only [Option.some.injEq, Event.sealed.injEq] at ha0
      subst ha0
      obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp hr)
      refine ⟨i, k, s', ct, c, by rw [← hop, hN], hk, hr, hA.rcv, ?_⟩
      intro j kj op' hj hne hji
      rw [← hop] at hji
      simp only [SuiteOp.key.injEq] at hji
      obtain ⟨rfl, -⟩ := hji
      rw [hk] at hj
      cases hj
      exact hne rfl
  · exact absurd h (T9_keyless_no_sealed hk0)

/-- T11 ("A retired identity sends no answer"), per key: an answer by a
    retired key of the suite (any content type but a Retirement Notice) is
    refused; its successor does not send it instead
    (`T11_suite_answer_by_accepting_key`). -/
theorem T11_suite_retired_key_no_answer (C : Crypto) (rl : RateLimit) (now : Nat) (n : SuiteNode)
    (i : Nat) (k : KeyState) (hk : n.keys[i]? = some k) (hown : k.own ≠ none) (N : Bytes) (ct : Nat)
    (c rand : Bytes) (hct : ct ≠ 4) :
    (n.step C rl now (.key i (.send N ct c rand))).2 = none := by
  have hk' : (n.housekeep C now).keys[i]? = some (Pqsm.housekeep now (n.view C k)).keyPart := by
    rw [housekeep_keys_get, hk]; rfl
  simp only [SuiteNode.step, hk']
  split
  · rw [view_housekeep]
    exact Limit_retired_cannot_acknowledge C rl now (n.view C k) N ct c rand hown hct
  · rfl

end Pqsm
