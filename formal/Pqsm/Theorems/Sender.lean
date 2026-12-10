/-
  Honest sender: never encrypts two messages to the same unexpired one-time
  prekey (spec "Sending a Sealed Message"), even though it MAY forget entries
  after their `not_after`. No cryptographic hypothesis.
-/
import Pqsm.Theorems.Prekeys

namespace Pqsm

theorem selectPrekey_otp {snd : State} {N : Bytes} {b : BundleBody}
    (hsp : b.signedPrekey.kind ≠ 2) (hk : (selectPrekey snd N b).kind = 2) :
    snd.usedOTP N (selectPrekey snd N b).prekeyId = false ∧
    b.oneTimePrekey = some (selectPrekey snd N b) := by
  unfold selectPrekey at hk ⊢
  split at hk
  · rename_i o ho
    by_cases hm : snd.usedOTP N o.prekeyId = true
    · simp only [hm, ↓reduceIte] at hk; exact absurd hk hsp
    · simp only [hm] at hk ⊢
      exact ⟨by simpa using hm, ho⟩
  · exact absurd hk hsp

theorem usedOTP_of_mem {snd : State} {N : Bytes} {id na : Nat}
    (h : (snd.suite, N, id, na) ∈ snd.usedOneTime) : snd.usedOTP N id = true := by
  unfold State.usedOTP
  rw [List.any_eq_true]
  exact ⟨_, h, by simp⟩

/-- Well-behaved send events: times never decrease, and every Bundle sent from
    has a signed prekey of kind ≠ 0x02 and an unexpired one-time prekey (both
    hold for Bundles accepted by `validateBundle` at that time). -/
def SendOk : List SendEvent → Prop
  | [] => True
  | e :: rest => (∀ e' ∈ rest, e.time ≤ e'.time) ∧
      (match e with
       | .send now _ b _ _ _ => b.signedPrekey.kind ≠ 2 ∧
           ∀ o, b.oneTimePrekey = some o → now < o.notAfter
       | .forget _ => True) ∧ SendOk rest

/-- A Bundle accepted by `validateBundle` at time `now` meets the per-send
    condition of `SendOk` when sent from at `now`. -/
theorem validateBundle_sendable {C : Crypto} {now : Nat} {N : Bytes} {X : Suite} {M : Bytes}
    {b : BundleBody} (h : validateBundle C now N X M = some b) :
    b.signedPrekey.kind ≠ 2 ∧ ∀ o, b.oneTimePrekey = some o → now < o.notAfter := by
  obtain ⟨-, -, hk, -⟩ := validateBundle_some h
  exact ⟨by omega, fun o ho => ((T8_bundle_lifetimes h).2.2.2 o ho).1⟩

/-- Key fact: once (key, `na`) is remembered, or `na` lies before the current
    time `T`, any later message to the one-time prekey `key` is sent strictly
    after `na`. -/
theorem sendRun_after (C : Crypto) (sk : Suite) (Nk : Bytes) (ik na : Nat) :
    ∀ (evs : List SendEvent) (s : State) (T : Nat), SendOk evs → s.suite = sk →
    (∀ e ∈ evs, T ≤ e.time) →
    ((sk, Nk, ik, na) ∈ s.usedOneTime ∨ na < T) →
    ∀ y ∈ (sendRun C s evs).2, y.2.2.2.kind = 2 → y.2.1 = sk → y.2.2.1 = Nk →
      y.2.2.2.prekeyId = ik → na < y.1
  | [], _, _, _, _, _, _, y, hy => by simp [sendRun] at hy
  | .send now N b ct c rnd :: rest, s, T, hok, hs, hT, hc, y, hy => by
    obtain ⟨hmono, ⟨hsp, -⟩, hok'⟩ := hok
    have hTn : T ≤ now := hT _ List.mem_cons_self
    simp only [sendRun, List.mem_cons] at hy
    rcases hy with rfl | hy
    · intro hk h1 h2 h3
      simp only at hk h1 h2 h3
      rcases hc with hm | hlt
      · obtain ⟨hfresh, -⟩ := selectPrekey_otp hsp hk
        subst h1 h2 h3
        rw [← hs] at hm
        rw [usedOTP_of_mem hm] at hfresh
        cases hfresh
      · exact Nat.lt_of_lt_of_le hlt hTn
    · refine sendRun_after C sk Nk ik na rest (sendFromBundle C s N b ct c rnd).1 now hok' hs
        (fun e he => hmono e he) ?_ y hy
      rcases hc with hm | hlt
      · left
        simp only [sendFromBundle]
        split
        · exact List.mem_cons_of_mem _ hm
        · exact hm
      · exact Or.inr (Nat.lt_of_lt_of_le hlt hTn)
  | .forget now :: rest, s, T, hok, hs, hT, hc, y, hy => by
    obtain ⟨hmono, -, hok'⟩ := hok
    have hTn : T ≤ now := hT _ List.mem_cons_self
    simp only [sendRun] at hy
    refine sendRun_after C sk Nk ik na rest (forgetExpired s now) now hok' hs
      (fun e he => hmono e he) ?_ y hy
    rcases hc with hm | hlt
    · by_cases hle : now ≤ na
      · left
        simp only [forgetExpired, List.mem_filter, decide_eq_true_eq]
        exact ⟨hm, hle⟩
      · right; omega
    · exact Or.inr (Nat.lt_of_lt_of_le hlt hTn)

/-- Every message the sender encrypts to a one-time prekey is sent before that
    prekey's `not_after`. -/
theorem sendRun_otp_fresh (C : Crypto) : ∀ (evs : List SendEvent) (s : State), SendOk evs →
    ∀ y ∈ (sendRun C s evs).2, y.2.2.2.kind = 2 → y.1 < y.2.2.2.notAfter
  | [], _, _, y, hy => by simp [sendRun] at hy
  | .send now N b ct c rnd :: rest, s, hok, y, hy => by
    obtain ⟨-, ⟨hsp, hfr⟩, hok'⟩ := hok
    simp only [sendRun, List.mem_cons] at hy
    rcases hy with rfl | hy
    · intro hk
      exact hfr _ (selectPrekey_otp hsp hk).2
    · exact sendRun_otp_fresh C rest _ hok' y hy
  | .forget now :: rest, s, hok, y, hy => by
    simp only [sendRun] at hy
    exact sendRun_otp_fresh C rest _ hok.2.2 y hy

theorem sendRun_suite (C : Crypto) : ∀ (evs : List SendEvent) (s : State),
    ∀ y ∈ (sendRun C s evs).2, y.2.1 = s.suite
  | [], _, y, hy => by simp [sendRun] at hy
  | .send now N b ct c rnd :: rest, s, y, hy => by
    simp only [sendRun, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · exact (sendRun_suite C rest _ y hy).trans rfl
  | .forget now :: rest, s, y, hy => by
    simp only [sendRun] at hy
    exact (sendRun_suite C rest _ y hy).trans rfl

/-- T3 (sender side, "A sender MUST NOT encrypt two messages to the same one-time
    prekey", with forgetting after `not_after` allowed). Along any well-behaved
    sequence of sends and `forgetExpired` steps, if two messages (in this order)
    are encrypted to the same one-time prekey (suite, recipient, prekey_id), then
    the second is sent strictly after the `not_after` of the record used for the
    first, i.e. after that one-time prekey had expired. Every such message is
    also sent before its own record's `not_after`. -/
theorem T3_sender_one_time_once (C : Crypto) : ∀ (s : State) (evs : List SendEvent),
    SendOk evs →
    (sendRun C s evs).2.Pairwise (fun x y => x.2.2.2.kind = 2 → y.2.2.2.kind = 2 →
      x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 → x.2.2.2.prekeyId = y.2.2.2.prekeyId →
      x.2.2.2.notAfter < y.1)
  | _, [], _ => by simp [sendRun]
  | s, .send now N b ct c rnd :: rest, hok => by
    have hok0 := hok
    obtain ⟨hmono, ⟨hsp, -⟩, hok'⟩ := hok
    simp only [sendRun]
    refine List.Pairwise.cons ?_ (T3_sender_one_time_once C _ rest hok')
    intro y hy hk1 hk2 h1 h2 h3
    have hk1' : (selectPrekey s N b).kind = 2 := hk1
    refine sendRun_after C s.suite N (selectPrekey s N b).prekeyId (selectPrekey s N b).notAfter
      rest (sendFromBundle C s N b ct c rnd).1 now hok' rfl (fun e he => hmono e he) (Or.inl ?_)
      y hy hk2 h1.symm h2.symm h3.symm
    simp only [sendFromBundle, hk1', ↓reduceIte]
    exact List.mem_cons_self
  | s, .forget now :: rest, hok => by
    simp only [sendRun]
    exact T3_sender_one_time_once C _ rest hok.2.2

/-- T3 (sender side), corollary: if the owner never reuses a `prekey_id`
    (so the same one-time prekey always carries the same `not_after`), the
    honest sender never encrypts two messages to the same one-time prekey. -/
theorem T3_sender_one_time_once_nodup (C : Crypto) (s : State) (evs : List SendEvent)
    (hok : SendOk evs)
    (hsame : ∀ x ∈ (sendRun C s evs).2, ∀ y ∈ (sendRun C s evs).2,
      x.2.2.1 = y.2.2.1 → x.2.2.2.prekeyId = y.2.2.2.prekeyId →
      x.2.2.2.kind = 2 → y.2.2.2.kind = 2 → x.2.2.2.notAfter = y.2.2.2.notAfter) :
    (sendRun C s evs).2.Pairwise (fun x y => x.2.2.2.kind = 2 → y.2.2.2.kind = 2 →
      ¬ (x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.prekeyId = y.2.2.2.prekeyId)) := by
  have hP := T3_sender_one_time_once C s evs hok
  have hF := sendRun_otp_fresh C evs s hok
  refine List.Pairwise.imp_of_mem ?_ hP
  intro x y hx hy hxy hk1 hk2 ⟨e1, e2, e3⟩
  have h1 := hxy hk1 hk2 e1 e2 e3
  have h2 := hF y hy hk2
  have h3 := hsame x hx y hy e2 e3 hk1 hk2
  omega

end Pqsm
