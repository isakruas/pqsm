/-
  T1 for the new structures, and T14: relays of a node, the relay table,
  the sending rule, the relay's storage rule and retrieval (spec "Relay
  Addresses and Contacts", "Retrieval Messages", "Relays of a Node",
  "Relay Behavior", "Retrieving Stored Messages", "Transport").
-/
import Pqsm.Retrieval
import Pqsm.Theorems.Parsing
import Pqsm.Theorems.Completeness
import Pqsm.Theorems.Retirement
import Pqsm.Theorems.Transport
import Pqsm.Theorems.SuiteNode

namespace Pqsm

/-! ## T1: relay addresses, relay lists, Contacts, retrieval messages -/

/-- T1, RelayAddress: decoding the encoding of a well-formed address gives it
    back, and whatever is decoded re-encodes to exactly the input. -/
theorem T1_relay_address (a : RelayAddress) (b : Bytes) :
    (relayAddressCodec.wf a → Codec.decodeFull relayAddressCodec (encodeRelayAddress a) = some a) ∧
    (Codec.decodeFull relayAddressCodec b = some a →
      relayAddressCodec.wf a ∧ encodeRelayAddress a = b) :=
  ⟨fun h => Codec.decodeFull_enc _ _ h, fun h => Codec.decodeFull_sound _ h⟩

/-- T1, RelayList (the content of a Relay List): a valid list round-trips, and
    a decoded list is valid and is the unique parse of the input. -/
theorem T1_relay_list (l : List RelayAddress) (b : Bytes) :
    (relayListCodec.wf l → relayListValid l = true →
      decodeRelayList (encodeRelayList l) = some l) ∧
    (decodeRelayList b = some l → relayListValid l = true ∧ encodeRelayList l = b) := by
  constructor
  · intro h1 h2
    exact Codec.decodeFull_enc validRelayListCodec l ⟨h1, h2⟩
  · intro h
    obtain ⟨⟨_, h2⟩, he⟩ := Codec.decodeFull_sound validRelayListCodec h
    exact ⟨h2, he⟩

/-- What a valid RelayList is, spelled out. -/
theorem relayListValid_iff (l : List RelayAddress) :
    relayListValid l = true ↔ 1 ≤ l.length ∧ l.length ≤ 16 ∧
      (∀ a ∈ l, (a.transport = 1 ∨ a.transport = 2) ∧ a.port ≠ 0 ∧ 1 ≤ a.host.length) ∧
      allDistinct l = true := by
  simp [relayListValid, relayAddressValid, List.all_eq_true, and_assoc]

/-- T1, Contact (binary form). -/
theorem T1_contact (c : Contact) (b : Bytes) :
    (contactCodec.wf c → decodeContact (encodeContact c) = some c) ∧
    (decodeContact b = some c → contactCodec.wf c ∧ encodeContact c = b) :=
  ⟨fun h => Codec.decodeFull_enc _ _ h, fun h => Codec.decodeFull_sound _ h⟩

/-- The relay list of a decoded Contact is valid. -/
theorem contact_relays_valid {b : Bytes} {c : Contact} (h : decodeContact b = some c) :
    relayListValid c.relays = true := by
  obtain ⟨hw, -⟩ := Codec.decodeFull_sound _ h
  simp only [contactCodec, Codec.iso, Codec.seq, validRelayListCodec, Codec.filter] at hw
  exact hw.1.2.2.2

/-- T1, the five retrieval messages (Retrieve Request, Challenge, Retrieve,
    Retrieval End, Retrieval Ack): each round-trips through `decodeMessage`
    and each decoded one is the unique parse of the input. -/
theorem T1_retrieval_messages (sup : Suite → Bool) (hd : OuterHeader) (b : Bytes) (N : Bytes)
    (rb : RetrieveBody) (j k : Nat) :
    (∀ body ∈ [Body.retrieveRequest N, .challenge N, .retrieve rb, .retrievalEnd j k,
        .retrievalAck j],
      (WfMessage sup ⟨hd, body⟩ → decodeMessage sup (encodeMessage ⟨hd, body⟩) = some ⟨hd, body⟩) ∧
      (decodeMessage sup b = some ⟨hd, body⟩ → encodeMessage ⟨hd, body⟩ = b)) := by
  intro body _
  exact ⟨T1_message_decode_encode sup _, fun h => (T1_message_encode_decode sup b _ h).2⟩

/-- The bodies of the retrieval messages: `body_length` is 32 for a Retrieve
    Request and a Challenge, `Nik + 4 + host_length + Nsig` for a Retrieve and
    8 for a Retrieval End and 4 for a Retrieval Ack. -/
theorem T1_retrieval_body_lengths (sup : Suite → Bool) (b : Bytes) (h : OuterHeader) :
    (∀ N, decodeMessage sup b = some ⟨h, .retrieveRequest N⟩ → h.bodyLength = 32 ∧ N.length = 32) ∧
    (∀ ch, decodeMessage sup b = some ⟨h, .challenge ch⟩ → h.bodyLength = 32 ∧ ch.length = 32) ∧
    (∀ rb, decodeMessage sup b = some ⟨h, .retrieve rb⟩ →
      h.bodyLength = Nik h.suite + 4 + rb.relay.host.length + Nsig h.suite ∧
      rb.ik.length = Nik h.suite ∧ rb.signature.length = Nsig h.suite) ∧
    (∀ j k, decodeMessage sup b = some ⟨h, .retrievalEnd j k⟩ → h.bodyLength = 8) ∧
    (∀ k, decodeMessage sup b = some ⟨h, .retrievalAck k⟩ → h.bodyLength = 4) := by
  have key : ∀ body, decodeMessage sup b = some ⟨h, body⟩ →
      (bodyCodec h.type h.suite h.bodyLength).wf body ∧
      ((bodyCodec h.type h.suite h.bodyLength).enc body).length = h.bodyLength ∧
      h.type = body.msgType := by
    intro body hb
    have ht := decodeMessage_type hb
    obtain ⟨hw, -⟩ := Codec.decodeFull_sound _ hb
    simp only [messageCodec, Codec.iso, Codec.seq, Codec.exact] at hw
    exact ⟨hw.1.2.1, hw.1.2.2, ht⟩
  refine ⟨fun N hb => ?_, fun ch hb => ?_, fun rb hb => ?_, fun j k hb => ?_, fun k hb => ?_⟩
  · obtain ⟨hw, hl, ht⟩ := key _ hb
    simp only [Body.msgType] at ht
    rw [ht] at hw hl
    simp only [bodyCodec, Codec.iso, Codec.bytes] at hw hl
    exact ⟨hl.symm.trans hw.1, hw.1⟩
  · obtain ⟨hw, hl, ht⟩ := key _ hb
    simp only [Body.msgType] at ht
    rw [ht] at hw hl
    simp only [bodyCodec, Codec.iso, Codec.bytes] at hw hl
    exact ⟨hl.symm.trans hw.1, hw.1⟩
  · obtain ⟨hw, hl, ht⟩ := key _ hb
    simp only [Body.msgType] at ht
    rw [ht] at hw hl
    obtain ⟨ik, ⟨t, p, host⟩, sg⟩ := rb
    simp only [bodyCodec, retrieveCodec, relayAddressCodec, Codec.iso, Codec.seq, Codec.bytes,
      Codec.uint, List.length_append, encodeBE_length] at hw hl
    refine ⟨?_, hw.1.1.1, hw.1.1.2.2⟩
    simp only at hl ⊢
    omega
  · obtain ⟨hw, hl, ht⟩ := key _ hb
    simp only [Body.msgType] at ht
    rw [ht] at hw hl
    simp only [bodyCodec, Codec.iso, Codec.seq, Codec.uint, encodeBE_length,
      List.length_append] at hl
    omega
  · obtain ⟨hw, hl, ht⟩ := key _ hb
    simp only [Body.msgType] at ht
    rw [ht] at hw hl
    simp only [bodyCodec, Codec.iso, Codec.uint, encodeBE_length] at hl
    exact hl.symm

/-- The address of a decoded Retrieve is well-formed. -/
theorem retrieve_relay_wf {sup : Suite → Bool} {b : Bytes} {h : OuterHeader} {rb : RetrieveBody}
    (hb : decodeMessage sup b = some ⟨h, .retrieve rb⟩) : relayAddressCodec.wf rb.relay := by
  have ht := decodeMessage_type hb
  obtain ⟨hw, -⟩ := Codec.decodeFull_sound _ hb
  simp only [messageCodec, Codec.iso, Codec.seq, Codec.exact] at hw
  have hw2 := hw.1.2.1
  simp only [Body.msgType] at ht
  simp only [ht, bodyCodec, retrieveCodec, Codec.iso, Codec.seq] at hw2
  exact hw2.1.1.2.1

/-- Encoding a well-formed relay address is injective. -/
theorem encodeRelayAddress_inj {a a' : RelayAddress} (h : relayAddressCodec.wf a)
    (h' : relayAddressCodec.wf a') (e : encodeRelayAddress a = encodeRelayAddress a') : a = a' := by
  have e1 := Codec.decodeFull_enc _ _ h
  have e2 := Codec.decodeFull_enc _ _ h'
  unfold encodeRelayAddress at e
  rw [e] at e1
  rw [e1] at e2
  exact Option.some.inj e2

/-- `retrieve_signed_data` determines the challenge and the relay address
    (for 32-byte Node Identifiers and challenges and well-formed addresses). -/
theorem retrieveSignedData_inj {s s' : Suite} {N N' ch ch' : Bytes} {a a' : RelayAddress}
    (hN : N.length = N'.length) (hch : ch.length = ch'.length)
    (ha : relayAddressCodec.wf a) (ha' : relayAddressCodec.wf a')
    (h : retrieveSignedData s N ch a = retrieveSignedData s' N' ch' a') :
    N = N' ∧ ch = ch' ∧ a = a' := by
  unfold retrieveSignedData at h
  simp only [List.append_assoc] at h
  have h1 := List.append_inj h (by rfl)
  have h2 := List.append_inj h1.2 (by rfl)
  have h3 := List.append_inj h2.2 (by simp [u8, encodeBE_length])
  have h4 := List.append_inj h3.2 hN
  have h5 := List.append_inj h4.2 hch
  exact ⟨h4.1, h5.1, encodeRelayAddress_inj ha ha' h5.2⟩

/-! ## Step 7 and step 10 for a Relay List -/

theorem parseInner_relayList {s : Suite} {pt : Bytes} {m : InnerMessage}
    (h : parseInner s pt = some m) (hct : m.contentType = 5) :
    ∃ l, decodeRelayList m.content = some l := by
  unfold parseInner at h
  simp only [bind, Option.bind_eq_some_iff, check_eq_some, pure, Option.some.injEq] at h
  obtain ⟨_, -, r, -, _, -, _, -, _, -, _, h5, he⟩ := h
  subst he
  simp only [relayListContentOk, hct, bne_self_eq_false, Bool.false_or, Option.isSome_iff_exists]
    at h5
  exact h5

/-- T14 (step 7: "`content_length` MUST be the size of a valid RelayList").
    The content of an accepted Relay List is a valid RelayList. -/
theorem T14_relay_list_valid {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State} {M : Bytes}
    {a : Accepted} (h : receiveDetailed C rl now s M = some (s', .sealed a))
    (hct : a.inner.contentType = 5) :
    ∃ l, decodeRelayList a.inner.content = some l ∧ relayListValid l = true := by
  obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  obtain ⟨l, hl⟩ := parseInner_relayList hA.inner hct
  exact ⟨l, hl, ((T1_relay_list l a.inner.content).2 hl).1⟩

/-- T14 (step 10). A Relay List from a sender that the node has recorded as
    retired is never accepted: only a Retirement Notice for itself gets
    through. -/
theorem T14_relay_list_not_from_retired {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M : Bytes} {a : Accepted} (h : receiveDetailed C rl now s M = some (s', .sealed a))
    (hct : a.inner.contentType = 5) : s.retired a.inner.sender = none := by
  rcases T9_accepted_sender_active h with h1 | h1
  · exact h1
  · rw [noticeForSender_iff] at h1
    rw [hct] at h1
    cases h1.1

/-! ## T14: the relay table changes only through a Contact or an accepted Relay List -/

theorem SuiteNode.step_recv_event {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M : Bytes} {o : Option NodeOut} (h : n.step C rl now (.recv M) = (n', o)) :
    (∃ e, o = some (.event e) ∧ (n.housekeep C now).recv C rl now M = some (n', e)) ∨
    (o = none ∧ n' = n.housekeep C now ∧ (n.housekeep C now).recv C rl now M = none) := by
  simp only [SuiteNode.step] at h
  split at h
  · rename_i n1 e1 h1
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨e1, rfl, h1⟩
  · rename_i h1
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨rfl, rfl, h1⟩

/-- One step: the relay table entry of `N` stays, or it is set from a Contact
    for `N` of the suite (keeping the recorded sequence), or it changes by an
    event that the suite accepted. -/
theorem RNode.step_table (C : Crypto) (rl : RateLimit) (now : Nat) (r : RNode) (op : ROp)
    (N : Bytes) :
    (r.step C rl now op).1.table N = r.table N ∨
    (∃ c, op = .contact c ∧ c.nodeId = N ∧ c.suite = r.n.suite ∧
      (r.step C rl now op).1.table N = some (c.relays, r.table.seq N)) ∨
    (∃ src M n' e, op = .recv src M ∧ r.n.step C rl now (.recv M) = (n', some (.event e)) ∧
      (r.step C rl now op).1.table = r.table.onEvent C (r.n.suiteView C) M e) ∨
    (∃ M N0 ns hh l q0, op = .verifyLater M ∧ verifyLater C (r.n.suiteView C) M = some N0 ∧
      r.n.retired N0 = some (.rotated ns N hh) ∧ ns = r.n.suite.toByte ∧ r.table N = none ∧
      r.table N0 = some (l, q0) ∧ (r.step C rl now op).1.table N = some (l, none)) := by
  cases op with
  | verifyLater M =>
    simp only [RNode.step]
    cases hv : verifyLater C (r.n.suiteView C) M with
    | none => exact Or.inl rfl
    | some N0 =>
      simp only
      cases hr : r.n.retired N0 with
      | none => exact Or.inl rfl
      | some st =>
        cases st with
        | revoked => exact Or.inl rfl
        | rotated ns nn hh =>
          simp only
          split
          · rename_i hc
            cases h0 : r.table N0 with
            | none => exact Or.inl rfl
            | some p =>
              obtain ⟨l, q0⟩ := p
              simp only [RelayTable.set]
              by_cases hN : N = nn
              · subst hN
                exact Or.inr (Or.inr (Or.inr ⟨M, N0, ns, hh, l, q0, rfl, hv, hr, hc.1, hc.2, h0,
                  by simp⟩))
              · exact Or.inl (by simp [hN])
          · exact Or.inl rfl
  | contact c =>
    simp only [RNode.step]
    split
    · rename_i hs
      simp only [RelayTable.set]
      by_cases hN : N = c.nodeId
      · subst hN
        exact Or.inr (Or.inl ⟨c, rfl, rfl, hs, by simp⟩)
      · exact Or.inl (by simp [hN])
    · exact Or.inl rfl
  | recv src M =>
    simp only [RNode.step]
    cases hst : r.n.step C rl now (.recv M) with
    | mk n' o =>
      cases o with
      | none => exact Or.inl rfl
      | some out =>
        cases out with
        | event e => exact Or.inr (Or.inr (Or.inl ⟨src, M, n', e, rfl, hst, rfl⟩))
        | _ => exact Or.inl rfl
  | fetch N' dst =>
    simp only [RNode.step]
    split
    · split
      · split <;> exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  | op o =>
    simp only [RNode.step]
    split
    · exact Or.inl rfl
    · split
      · split <;> exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl

theorem rotationOf_relayListOf {X : Suite} {M : Bytes} {e : Event} {x : Bytes × Bytes × Bytes}
    (h : rotationOf X M e = some x) : relayListOf e = none := by
  cases e with
  | sealed a =>
    simp only [rotationOf] at h
    simp only [relayListOf]
    split at h
    · split at h
      · rename_i hc
        have hn : ¬ a.inner.contentType = 5 := by rw [hc.1]; decide
        simp only [hn, ↓reduceIte]
      · cases h
    · cases h
  | bundle _ _ => rfl
  | retirement _ _ => rfl

/-- What an accepted event does to the entry of `N`: nothing; or a Relay List
    content from `N` newer than the recorded one sets its list and sequence;
    or a Rotation of `N0` whose successor `N` is verified, when no entry for
    `N` is recorded, gives `N` the relay list of `N0` without a sequence. -/
theorem RelayTable.onEvent_cases (C : Crypto) (v : State) (M : Bytes) (t : RelayTable)
    (e : Event) (N : Bytes) :
    t.onEvent C v M e N = t N ∨
    (∃ l q, relayListOf e = some (N, l, q) ∧ t.newer N q = true ∧
      t.onEvent C v M e N = some (l, some q)) ∨
    (∃ N0 X l q0, relayListOf e = none ∧ rotationOf v.suite M e = some (N0, N, X) ∧
      successorVerifiedIn C v X = true ∧ t N = none ∧ t N0 = some (l, q0) ∧
      t.onEvent C v M e N = some (l, none)) := by
  unfold RelayTable.onEvent
  cases hl : relayListOf e with
  | some p =>
    obtain ⟨S, l, q⟩ := p
    simp only
    split
    · rename_i hn
      simp only [RelayTable.set]
      by_cases hN : N = S
      · subst hN; exact Or.inr (Or.inl ⟨l, q, rfl, hn, by simp⟩)
      · exact Or.inl (by simp [hN])
    · exact Or.inl rfl
  | none =>
    simp only
    cases hr : rotationOf v.suite M e with
    | none => exact Or.inl rfl
    | some p =>
      obtain ⟨N0, S', X⟩ := p
      simp only
      split
      · rename_i hc
        cases h0 : t N0 with
        | none => exact Or.inl rfl
        | some p =>
          obtain ⟨l, q0⟩ := p
          simp only [RelayTable.set]
          by_cases hN : N = S'
          · subst hN
            exact Or.inr (Or.inr ⟨N0, X, l, q0, by first | trivial | rfl, by first | trivial | rfl,
              hc.1, hc.2, h0, by simp⟩)
          · exact Or.inl (by simp [hN])
      · exact Or.inl rfl

/-- What sets a relay list from a received message: a Relay List content
    accepted from `N` by one of the identity keys of the suite, whose content
    is that valid relay list, while `N` was not retired. -/
theorem relayListOf_accepted {C : Crypto} {rl : RateLimit} {now : Nat} {n n' : SuiteNode}
    {M N : Bytes} {e : Event} {l : List RelayAddress} {q : Nat}
    (h : n.step C rl now (.recv M) = (n', some (.event e))) (hl : relayListOf e = some (N, l, q)) :
    ∃ v s' a, receiveDetailed C rl now v M = some (s', .sealed a) ∧ e = .sealed a ∧
      a.inner.sender = N ∧ a.inner.contentType = 5 ∧ decodeRelayList a.inner.content = some l ∧
      a.inner.sequence = q ∧
      relayListValid l = true ∧ v.retired = n.retired ∧ n.retired N = none := by
  rcases SuiteNode.step_recv_event h with ⟨e', he', hr⟩ | ⟨h1, -⟩
  · simp only [Option.some.injEq, NodeOut.event.injEq] at he'
    subst he'
    obtain ⟨v, s', hv, -, -, -, hvr, -⟩ := SuiteNode.recv_retired_eq hr
    cases e with
    | sealed a =>
      simp only [relayListOf] at hl
      split at hl
      · rename_i hct
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hl
        obtain ⟨l', hl', rfl, rfl, rfl⟩ := hl
        have hnr := T14_relay_list_not_from_retired hv hct
        rw [hvr, housekeep_retired'] at hnr
        refine ⟨v, s', a, hv, rfl, rfl, hct, hl', rfl, ((T1_relay_list _ _).2 hl').1, ?_, hnr⟩
        rw [hvr, housekeep_retired']
      · cases hl
    | bundle _ _ => cases hl
    | retirement _ _ => cases hl
  · cases h1

/-- T14 ("A node records in its relay table, for a Node Identifier `N`: the
    relay list of a Contact for `N` that the application gives it; the relay
    list of a Relay List content that it accepts from `N`, with any of its
    identity keys, if no Relay List content from `N` is recorded, or if its
    `sequence` is greater than that of the one recorded; when it accepts a
    Rotation for `N` whose successor is verified and has no relay list for
    the successor, the relay list of `N`, as the relay list of the
    successor, without a `sequence`", and the same when it "verifies the
    successor of a Rotation later"; step 10). In one step of a node, the
    entry of `N` stays the same, or it becomes the relay list of a Contact
    for `N` of the suite with the sequence recorded before, or the valid
    relay list of a Relay List content that an identity key of the suite
    accepted from `N` — and then `N` was not retired and the content is
    newer than the recorded one — or, if `N` had no entry, the relay list of
    `N0` for an accepted Rotation of `N0` whose verified successor is `N`,
    or for a Rotation of `N0` recorded earlier whose successor `N` the node
    verifies later. -/
theorem T14_relay_table_sources (C : Crypto) (rl : RateLimit) (now : Nat) (r : RNode) (op : ROp)
    (N : Bytes) :
    (r.step C rl now op).1.table N = r.table N ∨
    (∃ c, op = .contact c ∧ c.nodeId = N ∧ c.suite = r.n.suite ∧
      (r.step C rl now op).1.table N = some (c.relays, r.table.seq N)) ∨
    (∃ src M v s' a l, op = .recv src M ∧ receiveDetailed C rl now v M = some (s', .sealed a) ∧
      a.inner.sender = N ∧ a.inner.contentType = 5 ∧ decodeRelayList a.inner.content = some l ∧
      relayListValid l = true ∧ v.retired = r.n.retired ∧ r.n.retired N = none ∧
      r.table.newer N a.inner.sequence = true ∧
      (r.step C rl now op).1.table N = some (l, some a.inner.sequence)) ∨
    (∃ src M n' e N0 X l q0, op = .recv src M ∧ r.n.step C rl now (.recv M) = (n', some (.event e)) ∧
      rotationOf (r.n.suiteView C).suite M e = some (N0, N, X) ∧
      successorVerifiedIn C (r.n.suiteView C) X = true ∧ r.table N = none ∧
      r.table N0 = some (l, q0) ∧ (r.step C rl now op).1.table N = some (l, none)) ∨
    (∃ M N0 ns hh l q0, op = .verifyLater M ∧ verifyLater C (r.n.suiteView C) M = some N0 ∧
      r.n.retired N0 = some (.rotated ns N hh) ∧ ns = r.n.suite.toByte ∧ r.table N = none ∧
      r.table N0 = some (l, q0) ∧ (r.step C rl now op).1.table N = some (l, none)) := by
  rcases RNode.step_table C rl now r op N with h | h | ⟨src, M, n', e, hop, hst, ht⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  rotate_left
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rw [ht]
    rcases RelayTable.onEvent_cases C (r.n.suiteView C) M r.table e N with h | ⟨l, q, hl, hn, h⟩ |
        ⟨N0, X, l, q0, -, hro, hv, h0, h1, h⟩
    · exact Or.inl h
    · obtain ⟨v, s', a, hv, -, h1, h2, h3, rfl, h4, h5, h6⟩ := relayListOf_accepted hst hl
      exact Or.inr (Or.inr (Or.inl ⟨src, M, v, s', a, l, hop, hv, h1, h2, h3, h4, h5, h6, hn, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨src, M, n', e, N0, X, l, q0, hop, hst, hro, hv, h0, h1, h⟩)))

/-! ## T14: the relay table never goes back to an older Relay List -/

theorem RelayTable.onEvent_seq (C : Crypto) (v : State) (M : Bytes) (t : RelayTable) (e : Event)
    (N : Bytes) (q : Nat) (h : t.seq N = some q) :
    ∃ q', (t.onEvent C v M e).seq N = some q' ∧ q ≤ q' := by
  simp only [RelayTable.seq] at h ⊢
  rcases RelayTable.onEvent_cases C v M t e N with h1 | ⟨l, q1, -, hn, h1⟩ |
      ⟨N0, X, l, q0, -, -, -, h0, -, h1⟩
  · rw [h1]; exact ⟨q, h, Nat.le_refl _⟩
  · rw [h1]
    simp only [RelayTable.newer, RelayTable.seq, h, decide_eq_true_eq] at hn
    exact ⟨q1, rfl, Nat.le_of_lt hn⟩
  · rw [h0] at h; cases h

/-- One step of the node never lowers the recorded `sequence` of `N`. -/
theorem RNode.step_seq (C : Crypto) (rl : RateLimit) (now : Nat) (r : RNode) (op : ROp)
    (N : Bytes) (q : Nat) (h : r.table.seq N = some q) :
    ∃ q', (r.step C rl now op).1.table.seq N = some q' ∧ q ≤ q' := by
  rcases RNode.step_table C rl now r op N with h1 | ⟨c, -, -, -, h1⟩ | ⟨src, M, n', e, -, -, ht⟩ |
      ⟨M, N0, ns, hh, l, q0, -, -, -, -, h0, -, -⟩
  · exact ⟨q, by simp only [RelayTable.seq] at h ⊢; rw [h1]; exact h, Nat.le_refl _⟩
  · exact ⟨q, by simp only [RelayTable.seq] at h ⊢; rw [h1]; exact h, Nat.le_refl _⟩
  · rw [ht]; exact RelayTable.onEvent_seq C _ M _ e N q h
  · simp only [RelayTable.seq, h0] at h; cases h

theorem RNode.run_seq (C : Crypto) (rl : RateLimit) (N : Bytes) :
    ∀ (ops : List (Nat × ROp)) (r : RNode) (q : Nat), r.table.seq N = some q →
      ∃ q', (r.run C rl ops).1.table.seq N = some q' ∧ q ≤ q'
  | [], r, q, h => ⟨q, h, Nat.le_refl _⟩
  | (now, op) :: rest, r, q, h => by
    obtain ⟨q1, h1, hq1⟩ := r.step_seq C rl now op N q h
    obtain ⟨q2, h2, hq2⟩ := RNode.run_seq C rl N rest _ q1 h1
    exact ⟨q2, h2, Nat.le_trans hq1 hq2⟩

/-- A step that accepts a Relay List content from `N` with sequence `q` (by
    any identity key of the suite) leaves a recorded sequence of `N` of at
    least `q`: it records the content, or the recorded one is at least as
    recent. -/
theorem RNode.step_relayList_seq {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode}
    {src : RelayAddress} {M N : Bytes} {n' : SuiteNode} {e : Event} {l : List RelayAddress}
    {q : Nat} (hst : r.n.step C rl now (.recv M) = (n', some (.event e)))
    (hl : relayListOf e = some (N, l, q)) :
    ∃ q', (r.step C rl now (.recv src M)).1.table.seq N = some q' ∧ q ≤ q' := by
  have ht : (r.step C rl now (.recv src M)).1.table = r.table.onEvent C (r.n.suiteView C) M e := by
    simp only [RNode.step, hst]
  rw [ht]
  simp only [RelayTable.seq, RelayTable.onEvent, hl]
  split
  · exact ⟨q, by simp [RelayTable.set], Nat.le_refl _⟩
  · rename_i hn
    simp only [RelayTable.newer, RelayTable.seq] at hn
    split at hn
    · rename_i q0 h0
      simp only [decide_eq_true_eq] at hn
      exact ⟨q0, h0, by omega⟩
    · exact absurd rfl hn

/-- A Relay List content from `N` that is not newer than the recorded one
    ("a Relay List that arrives after a more recent one changes nothing")
    leaves the whole relay table unchanged. -/
theorem T14_stale_relay_list_ignored {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode}
    {src : RelayAddress} {M N : Bytes} {n' : SuiteNode} {e : Event} {l : List RelayAddress}
    {q : Nat} (hst : r.n.step C rl now (.recv M) = (n', some (.event e)))
    (hl : relayListOf e = some (N, l, q)) (hn : r.table.newer N q = false) :
    (r.step C rl now (.recv src M)).1.table = r.table := by
  simp only [RNode.step, hst, RelayTable.onEvent, hl, hn]
  rfl

/-- T14 (the relay table never goes back to an older Relay List, across the
    identity keys of a suite: "The `sequence` numbers of `N` come from one
    counter, so the greatest is the most recent; a Relay List that arrives
    after a more recent one changes nothing"). In any run of a node with
    all its identity keys of a suite — Contacts, received byte strings,
    Fetches, sending, any order — once some identity key of the suite has
    accepted a Relay List content from `N` with sequence `q`, the relay
    table records for `N` a sequence of at least `q` at every later point:
    no later Relay List with a lower sequence, accepted by the same or by
    another identity key, is recorded (`T14_stale_relay_list_ignored`), and
    no Contact or Rotation lowers it. This replaces the round-ten witness
    `Defect_relay_table_regresses`. -/
theorem T14_relay_table_no_regress (C : Crypto) (rl : RateLimit) (r : RNode)
    (pre post : List (Nat × ROp)) (now : Nat) (src : RelayAddress) (M N : Bytes)
    (n' : SuiteNode) (e : Event) (l : List RelayAddress) (q : Nat)
    (hst : (r.run C rl pre).1.n.step C rl now (.recv M) = (n', some (.event e)))
    (hl : relayListOf e = some (N, l, q)) :
    ∃ q', (r.run C rl (pre ++ (now, .recv src M) :: post)).1.table.seq N = some q' ∧ q ≤ q' := by
  have hrun : ∀ (l1 l2 : List (Nat × ROp)) (r : RNode),
      (r.run C rl (l1 ++ l2)).1 = ((r.run C rl l1).1.run C rl l2).1 := by
    intro l1 l2
    induction l1 with
    | nil => intro r; rfl
    | cons x l ih => intro r; obtain ⟨t, o⟩ := x; exact ih _
  rw [hrun]
  obtain ⟨q1, h1, hq1⟩ := RNode.step_relayList_seq (src := src) hst hl
  obtain ⟨q2, h2, hq2⟩ := RNode.run_seq C rl N post _ q1 h1
  exact ⟨q2, h2, Nat.le_trans hq1 hq2⟩

/-! ## T14: the last Relay List accepted from `N` by one identity key has the highest sequence -/

/-- The accepted Relay Lists from `N`, in the order of acceptance. -/
def relayListsFrom (N : Bytes) (acc : List Accepted) : List Accepted :=
  acc.filter fun a => a.inner.sender == N && a.inner.contentType == 5

theorem pairwise_getLast {α : Type} {R : α → α → Prop} :
    ∀ {l : List α} {x : α}, l.Pairwise R → l.getLast? = some x → ∀ a ∈ l, a = x ∨ R a x
  | [], _, _, h, _, _ => by cases h
  | [y], x, _, h, a, ha => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp only [List.mem_singleton] at ha
    exact Or.inl (ha.trans h)
  | y :: z :: l, x, hp, h, a, ha => by
    have hl : (z :: l).getLast? = some x := by
      rw [List.getLast?_cons_cons] at h; exact h
    have hx : x ∈ z :: l := List.mem_of_getLast? hl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr ((List.pairwise_cons.mp hp).1 x hx)
    · exact pairwise_getLast (List.pairwise_cons.mp hp).2 hl a ha

/-- T14 ("Since `sequence` increases, the last one accepted is the most
    recent"), for one identity key. In any sequence of byte strings received
    by the state of one identity key, the last Relay List accepted from `N`
    has a greater `sequence` than every other Relay List accepted from `N`:
    a relay table kept per identity key ends with the relay list of highest
    sequence. (For the relay table of a suite, shared by its identity keys,
    see `T14_relay_table_no_regress`.) -/
theorem T14_last_relay_list_highest (C : Crypto) (rl : RateLimit) (s : State)
    (Ms : List (Nat × Bytes)) (N : Bytes) (x : Accepted)
    (hx : (relayListsFrom N (runTrace C rl s Ms).2).getLast? = some x) :
    ∀ a ∈ relayListsFrom N (runTrace C rl s Ms).2, a = x ∨ a.inner.sequence < x.inner.sequence := by
  have hp := (T3_sequences_increasing (C := C) (rl := rl) s Ms).filter
    (fun a => a.inner.sender == N && a.inner.contentType == 5)
  intro a ha
  rcases pairwise_getLast hp hx a ha with h | h
  · exact Or.inl h
  · right
    apply h
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp (List.mem_of_getLast? hx)).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    rw [h1.1, h2.1]

/-! ## T14: the sending rule -/

/-- One step: where the node sends. A Fetch goes only to a relay of the relay
    list of `N` in the relay table; a Sealed Message only to a relay that
    answered with a Bundle for `N` that agrees with the Bundle used (identity
    key, signed prekey, and the one-time prekey if one is used). Nothing else
    is sent to a relay. -/
theorem RNode.step_toRelay {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode} {op : ROp}
    {dst : RelayAddress} {o : NodeOut} (h : (r.step C rl now op).2 = some (.toRelay dst o)) :
    (∃ N l q, op = .fetch N dst ∧ r.table N = some (l, q) ∧ dst ∈ l ∧
      (r.n.step C rl now (.fetch N)).2 = some o) ∨
    (∃ N ct c b pr q M b0, o = .sealed N ct c b pr q M ∧ (N, b0, dst) ∈ r.sources ∧
      sameBundle b0 b = true) := by
  cases op with
  | verifyLater M =>
    simp only [RNode.step] at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp at h
  | contact c =>
    simp only [RNode.step] at h
    split at h <;> cases h
  | recv src M =>
    simp only [RNode.step] at h
    split at h
    · simp at h
    · cases h
  | fetch N dst' =>
    simp only [RNode.step] at h
    split at h
    · rename_i l q hl
      split at h
      · rename_i hc
        split at h
        · rename_i n' o' ho
          simp only [Option.some.injEq, RRes.toRelay.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine Or.inl ⟨N, l, q, rfl, hl, by simpa using hc, ?_⟩
          rw [ho]
        · cases h
      · cases h
    · cases h
  | op o' =>
    simp only [RNode.step] at h
    split at h
    · cases h
    · split at h
      · rename_i n' N ct c b pr q M ho
        split at h
        · rename_i dst' hd
          simp only [Option.some.injEq, RRes.toRelay.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [findSource, Option.map_eq_some_iff] at hd
          obtain ⟨x, hx, rfl⟩ := hd
          have hm := List.mem_of_find?_eq_some hx
          have hp := List.find?_some hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          refine Or.inr ⟨N, ct, c, b, pr, q, M, x.2.1, rfl, ?_, hp.2⟩
          obtain ⟨x1, x2, x3⟩ := x
          simp only at hp ⊢
          rw [← hp.1]; exact hm
        · cases h
      · simp at h
      · cases h

/-- The Bundles accepted in a run, with the relay that answered with each. -/
def RNode.bundleLog (C : Crypto) (rl : RateLimit) :
    RNode → List (Nat × ROp) → List (Bytes × BundleBody × RelayAddress)
  | _, [] => []
  | r, (now, op) :: rest =>
    (match op, (r.step C rl now op).2 with
     | .recv src _, some (.other (.event (.bundle N b))) => [(N, b, src)]
     | _, _ => []) ++ RNode.bundleLog C rl (r.step C rl now op).1 rest

theorem RNode.sources_step {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode} {op : ROp}
    {L : List (Bytes × BundleBody × RelayAddress)} (h : ∀ x ∈ r.sources, x ∈ L) :
    ∀ x ∈ (r.step C rl now op).1.sources, x ∈ L ++ RNode.bundleLog C rl r [(now, op)] := by
  intro x hx
  cases op with
  | verifyLater M =>
    simp only [RNode.step] at hx
    split at hx <;> (try split at hx) <;> (try split at hx) <;> (try split at hx) <;>
      exact List.mem_append_left _ (h x hx)
  | contact c =>
    simp only [RNode.step] at hx
    split at hx <;> exact List.mem_append_left _ (h x hx)
  | recv src M =>
    simp only [RNode.step] at hx
    split at hx
    · rename_i n' e hst
      simp only at hx
      cases e with
      | bundle N b =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · apply List.mem_append_right
          simp [RNode.bundleLog, RNode.step, hst]
        · exact List.mem_append_left _ (h x hx)
      | _ => exact List.mem_append_left _ (h x hx)
    · exact List.mem_append_left _ (h x hx)
  | fetch N dst =>
    simp only [RNode.step] at hx
    split at hx
    · split at hx
      · split at hx <;> exact List.mem_append_left _ (h x hx)
      · exact List.mem_append_left _ (h x hx)
    · exact List.mem_append_left _ (h x hx)
  | op o =>
    simp only [RNode.step] at hx
    split at hx
    · exact List.mem_append_left _ (h x hx)
    · split at hx
      · split at hx <;> exact List.mem_append_left _ (h x hx)
      · exact List.mem_append_left _ (h x hx)
      · exact List.mem_append_left _ (h x hx)

theorem RNode.run_cons (C : Crypto) (rl : RateLimit) (r : RNode) (now : Nat) (op : ROp)
    (rest : List (Nat × ROp)) :
    r.run C rl ((now, op) :: rest) =
      (((r.step C rl now op).1.run C rl rest).1,
       ((r.step C rl now op).2.map fun o => (now, o)).toList ++
         ((r.step C rl now op).1.run C rl rest).2) := rfl

/-- Every output of a run is the output of one of its steps. -/
theorem RNode.run_out (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × ROp)) (r : RNode) (t : Nat) (o : RRes), (t, o) ∈ (r.run C rl ops).2 →
      ∃ pre op post, ops = pre ++ (t, op) :: post ∧ ((r.run C rl pre).1.step C rl t op).2 = some o
  | [], r, t, o, h => by simp [RNode.run] at h
  | (now, op) :: rest, r, t, o, h => by
    rw [RNode.run_cons] at h
    rcases List.mem_append.mp h with h | h
    · cases ho : (r.step C rl now op).2 with
      | none => rw [ho] at h; cases h
      | some o' =>
        rw [ho] at h
        simp only [Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], op, rest, rfl, ho⟩
    · obtain ⟨pre, op', post, he, ho⟩ := RNode.run_out C rl rest _ t o h
      exact ⟨(now, op) :: pre, op', post, by rw [he]; rfl, ho⟩

theorem RNode.bundleLog_append (C : Crypto) (rl : RateLimit) :
    ∀ (pre post : List (Nat × ROp)) (r : RNode),
      RNode.bundleLog C rl r (pre ++ post) =
        RNode.bundleLog C rl r pre ++ RNode.bundleLog C rl (r.run C rl pre).1 post
  | [], post, r => rfl
  | (now, op) :: pre, post, r => by
    simp only [List.cons_append, RNode.bundleLog, RNode.run_cons, List.append_assoc]
    rw [RNode.bundleLog_append C rl pre post]

theorem RNode.sources_run (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × ROp)) (r : RNode) (L : List (Bytes × BundleBody × RelayAddress)),
      (∀ x ∈ r.sources, x ∈ L) →
      ∀ x ∈ (r.run C rl ops).1.sources, x ∈ L ++ RNode.bundleLog C rl r ops
  | [], r, L, h => by simpa [RNode.run, RNode.bundleLog] using h
  | (now, op) :: rest, r, L, h => by
    intro x hx
    rw [RNode.run_cons] at hx
    have := RNode.sources_run C rl rest _ _ (RNode.sources_step (now := now) (op := op) h) x hx
    simp only [RNode.bundleLog, List.mem_append, List.append_nil] at this ⊢
    rcases this with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

/-- What `bundleLog` records: a step of the run in which the node received a
    byte string from the relay at `src` and the suite accepted it as a Bundle
    for `N`. -/
theorem RNode.bundleLog_mem (C : Crypto) (rl : RateLimit) :
    ∀ (ops : List (Nat × ROp)) (r : RNode) (N : Bytes) (b : BundleBody) (src : RelayAddress),
      (N, b, src) ∈ RNode.bundleLog C rl r ops →
      ∃ pre t M post, ops = pre ++ (t, .recv src M) :: post ∧
        ((r.run C rl pre).1.step C rl t (.recv src M)).2 = some (.other (.event (.bundle N b)))
  | [], r, N, b, src, h => by simp [RNode.bundleLog] at h
  | (now, op) :: rest, r, N, b, src, h => by
    simp only [RNode.bundleLog, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i src' M' N' b' ho
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨[], now, M', rest, rfl, ho⟩
      · cases h
    · obtain ⟨pre, t, M, post, he, ho⟩ := RNode.bundleLog_mem C rl rest _ N b src h
      exact ⟨(now, op) :: pre, t, M, post, by rw [he]; rfl, ho⟩

/-- An accepted Bundle event of a node step comes from a Bundle that the suite
    accepted: it answered an outstanding Fetch for `N`, `N` is not retired,
    and its Prekey Records are valid (`processBundle`). -/
theorem RNode.step_bundle_event {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode}
    {src : RelayAddress} {M N : Bytes} {b : BundleBody}
    (h : (r.step C rl now (.recv src M)).2 = some (.other (.event (.bundle N b)))) :
    ∃ n', (r.n.housekeep C now).recv C rl now M = some (n', .bundle N b) := by
  simp only [RNode.step] at h
  split at h
  · rename_i n' e hst
    simp only [Option.some.injEq, RRes.other.injEq, NodeOut.event.injEq] at h
    subst h
    rcases SuiteNode.step_recv_event hst with ⟨e', he', hr⟩ | ⟨h1, -⟩
    · simp only [Option.some.injEq, NodeOut.event.injEq] at he'
      subst he'
      exact ⟨n', hr⟩
    · cases h1
  · cases h

/-- T14 ("To send to `N`, a node sends its Fetch for `N` to one or more
    relays of the relay list of `N` in its relay table, and sends each Sealed
    Message to the relay that answered with the Bundle that it uses for that
    message"). In every run of a node that starts with no recorded Bundle
    source, every Sealed Message is sent to a relay `dst` from which, earlier
    in the run, the node received a Bundle for the same `N` that the suite
    accepted and that agrees with the Bundle used (identity key, signed
    prekey, and the one-time prekey if the message uses one); and every
    Fetch is sent to a relay of the relay list of `N` that the node holds at
    that moment. The node never sends a Sealed Message to another relay. -/
theorem T14_sends_to_bundle_relay (C : Crypto) (rl : RateLimit) (r : RNode)
    (h0 : r.sources = []) (ops : List (Nat × ROp)) (t : Nat) (dst : RelayAddress) (o : NodeOut)
    (ho : (t, RRes.toRelay dst o) ∈ (r.run C rl ops).2) :
    (∃ pre post N l q, ops = pre ++ (t, .fetch N dst) :: post ∧
      (r.run C rl pre).1.table N = some (l, q) ∧ dst ∈ l) ∨
    (∃ N ct c b pr q M b0, o = .sealed N ct c b pr q M ∧ sameBundle b0 b = true ∧
      ∃ pre t' M' post, ops = pre ++ (t', .recv dst M') :: post ∧
        ((r.run C rl pre).1.step C rl t' (.recv dst M')).2 = some (.other (.event (.bundle N b0)))) := by
  obtain ⟨pre, op, post, he, hs⟩ := RNode.run_out C rl ops r t _ ho
  rcases RNode.step_toRelay hs with ⟨N, l, q0, rfl, hl, hd, -⟩ |
      ⟨N, ct, c, b, pr, q, M, b0, rfl, hm, hb⟩
  · exact Or.inl ⟨pre, post, N, l, q0, he, hl, hd⟩
  · right
    have hS := RNode.sources_run C rl pre r [] (by simp [h0]) _ hm
    simp only [List.nil_append] at hS
    obtain ⟨pre', t', M', post', he', ho'⟩ := RNode.bundleLog_mem C rl pre r N b0 dst hS
    refine ⟨N, ct, c, b, pr, q, M, b0, rfl, hb, pre', t', M', post' ++ (t, op) :: post, ?_, ho'⟩
    rw [he, he']; simp

/-! ## T14: the relay's storage rule -/

/-- One message at a relay, seen from the entry of (`s`, `N`): the time of
    the last accepted Publish and the stored signed prekey stay (or the
    signed prekey is deleted), unless the message is a Publish for `N` with a
    valid signed prekey that the relay accepts. -/
theorem relayStep_pub (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite) (N : Bytes) :
    (((relayStep C now R M).1.store s N).lastPublish = (R.store s N).lastPublish ∧
      (((relayStep C now R M).1.store s N).signedPrekey = (R.store s N).signedPrekey ∨
       ((relayStep C now R M).1.store s N).signedPrekey = none)) ∨
    (∃ h p, decodeMessage R.supported M = some ⟨h, .publish p⟩ ∧ h.suite = s ∧
      nodeId C s p.ik = N ∧ (R.store s N).retStatus = none ∧
      validRecord C now s p.ik N p.signedPrekey = true ∧
      ((relayStep C now R M).1.store s N).lastPublish =
        some (match (R.store s N).lastPublish with | some t => max t now | none => now) ∧
      ((relayStep C now R M).1.store s N).signedPrekey =
        newSignedPrekey (validRecord C now s p.ik N p.signedPrekey) (R.store s N).signedPrekey
          p.signedPrekey) := by
  simp only [relayStep]
  split
  · rename_i h p hd
    simp only [relayPublish]
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rename_i hret
      rw [update_store]
      split
      · rename_i hk
        obtain ⟨rfl, rfl⟩ := hk
        cases hv : validRecord C now h.suite p.ik (nodeId C h.suite p.ik) p.signedPrekey
        · left; simp [newSignedPrekey]
        · right
          refine ⟨h, p, hd, rfl, rfl, by simpa using hret, hv, ?_, ?_⟩
          · simp only [↓reduceIte]
            generalize (R.store h.suite (nodeId C h.suite p.ik)).lastPublish = o
            cases o <;> rfl
          · rw [hv]
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · rename_i h f hd
    simp only [relayAnswer]
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · simp only [relayFetch]
      split
      · split
        · split <;> (rw [update_store]; split <;> (try subst_vars) <;> simp_all)
        · rw [update_store]; split <;> (try subst_vars) <;> simp_all
      · rw [update_store]; split <;> (try subst_vars) <;> simp_all
  · simp only [relayRetire]
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · split
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · rw [update_store]; split <;> (try subst_vars) <;> simp_all
  · simp only [relayRetire]
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · split
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · rw [update_store]; split <;> (try subst_vars) <;> simp_all
  · simp only [relaySealed]
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rw [update_store]; split <;> (try subst_vars) <;> simp_all
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

/-- The signed prekey a relay stores has a `not_after` at most 30 days after
    the last Publish it accepted for that node. -/
def PubInv (R : Relay) : Prop :=
  ∀ s N sp, (R.store s N).signedPrekey = some sp →
    ∃ t, (R.store s N).lastPublish = some t ∧ sp.notAfter ≤ t + thirtyDays

theorem PubInv.empty (sup : Suite → Bool) : PubInv ⟨sup, fun _ _ => RelayEntry.empty⟩ := by
  intro s N sp h; cases h

theorem newSignedPrekey_some {v : Bool} {old : Option PrekeyRecord} {new sp : PrekeyRecord}
    (h : newSignedPrekey v old new = some sp) : (v = true ∧ sp = new) ∨ old = some sp := by
  unfold newSignedPrekey at h
  cases v with
  | false => exact Or.inr h
  | true =>
    simp only [↓reduceIte] at h
    cases old with
    | none => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    | some o =>
      simp only at h
      split at h
      · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      · exact Or.inr h

theorem validRecord_notAfter {C : Crypto} {now : Nat} {s : Suite} {ik nid : Bytes}
    {r : PrekeyRecord} (h : validRecord C now s ik nid r = true) :
    r.notAfter ≤ now + thirtyDays := by
  simp only [validRecord, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1.2
  simpa [maxSignedLifetime, thirtyDays] using this

theorem PubInv.step {C : Crypto} {now : Nat} {R : Relay} {M : Bytes} (h : PubInv R) :
    PubInv (relayStep C now R M).1 := by
  intro s N sp hsp
  rcases relayStep_pub C now R M s N with ⟨hl, hs | hs⟩ | ⟨hd, p, -, -, -, -, -, hl, hs⟩
  · rw [hs] at hsp; rw [hl]; exact h s N sp hsp
  · rw [hs] at hsp; cases hsp
  · rw [hl]
    rw [hs] at hsp
    rcases newSignedPrekey_some hsp with ⟨hv, rfl⟩ | hold
    · have := validRecord_notAfter hv
      refine ⟨_, rfl, ?_⟩
      cases (R.store s N).lastPublish with
      | none => simp only; omega
      | some t => have := Nat.le_max_right t now; simp only; omega
    · obtain ⟨t, ht, hb⟩ := h s N sp hold
      rw [ht]
      exact ⟨_, rfl, by simp only; omega⟩

theorem relayStep_lastPublish_mono {C : Crypto} {now : Nat} {R : Relay} {M : Bytes} {s : Suite}
    {N : Bytes} {t : Nat} (h : (R.store s N).lastPublish = some t) :
    ∃ t', ((relayStep C now R M).1.store s N).lastPublish = some t' ∧ t ≤ t' := by
  rcases relayStep_pub C now R M s N with ⟨hl, -⟩ | ⟨-, -, -, -, -, -, -, hl, -⟩
  · exact ⟨t, by rw [hl, h], Nat.le_refl _⟩
  · rw [hl, h]; exact ⟨_, rfl, Nat.le_max_left _ _⟩

theorem relayRunAll_lastPublish_mono (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay) (t : Nat), (R.store s N).lastPublish = some t →
      ∃ t', ((relayRunAll C R tr).1.store s N).lastPublish = some t' ∧ t ≤ t'
  | [], R, t, h => ⟨t, h, Nat.le_refl _⟩
  | (now, M) :: rest, R, t, h => by
    obtain ⟨t1, h1, ht1⟩ := relayStep_lastPublish_mono (C := C) (now := now) (M := M) h
    obtain ⟨t2, h2, ht2⟩ := relayRunAll_lastPublish_mono C s N rest _ t1 h1
    exact ⟨t2, h2, by omega⟩

theorem relayStep_bundle_stored {C : Crypto} {now : Nat} {R : Relay} {M : Bytes} {t : Nat}
    {s : Suite} {N : Bytes} {b : BundleBody}
    (h : (relayStep C now R M).2 = some (t, s, N, .bundle b)) :
    (R.store s N).signedPrekey = some b.signedPrekey := by
  simp only [relayStep] at h
  split at h
  · cases h
  · rename_i hd f _
    simp only [relayAnswer] at h
    split at h
    · simp at h
    · simp only [relayFetch] at h
      split at h
      · rename_i sp hsp
        split at h
        · split at h
          · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
              RelayOutput.bundle.injEq] at h
            obtain ⟨-, rfl, rfl, rfl⟩ := h
            exact hsp
          · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
              RelayOutput.bundle.injEq] at h
            obtain ⟨-, rfl, rfl, rfl⟩ := h
            exact hsp
        · simp at h
      · simp at h
  · cases h
  · cases h
  · rename_i hd sb _
    simp only [relaySealed] at h
    split at h <;> simp at h
  · cases h

/-- T14 (the storage window covers the Bundles; spec "Relay Behavior": "A
    relay MUST reject a Sealed Message … whose `receiver` is not a Node
    Identifier for which it has accepted a Publish in the last 30 days", and
    "Prekey Records": "`not_after` … not more than 30 days in the future").
    In every run of a relay from a state in which the stored signed prekeys
    expire within 30 days of the last Publish (an empty relay, for example),
    for every Bundle that the relay gave in the run: at the end of the run,
    and at every time `v` before the `not_after` of that Bundle's signed
    prekey, the relay still counts its Node Identifier as published in the
    last 30 days. A Sealed Message encrypted to that Bundle and arriving
    before its signed prekey expires is not rejected for want of a Publish. -/
theorem T14_bundle_within_store_window (C : Crypto) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay), PubInv R →
      ∀ y ∈ (relayRun C R tr).2, ∀ v, v < y.2.2.2.signedPrekey.notAfter →
        ((relayRun C R tr).1.store y.2.1 y.2.2.1).publishedRecently v = true
  | [], R, _, y, hy => by simp [relayRun, relayRunAll] at hy
  | (now, M) :: rest, R, hI, y, hy => by
    rw [relayRun_cons] at hy ⊢
    rcases List.mem_append.mp hy with hy | hy
    · cases ho : (relayStep C now R M).2 with
      | none => rw [ho] at hy; cases hy
      | some x =>
        rw [ho] at hy
        obtain ⟨t, s, N, out⟩ := x
        cases out with
        | bundle b =>
          simp only [Option.bind_some, bundleOut, Option.toList_some, List.mem_singleton] at hy
          subst hy
          intro v hv
          obtain ⟨tp, htp, hb⟩ := hI s N _ (relayStep_bundle_stored ho)
          obtain ⟨t1, h1, ht1⟩ := relayStep_lastPublish_mono (C := C) (now := now) (M := M) htp
          obtain ⟨t2, h2, ht2⟩ := relayRunAll_lastPublish_mono C s N rest _ t1 h1
          simp only [relayRun, RelayEntry.publishedRecently, h2, decide_eq_true_eq]
          simp only at hv
          omega
        | _ => simp [bundleOut] at hy
    · exact T14_bundle_within_store_window C rest _ hI.step y hy

/-- Every output of a relay run comes from one of its steps. -/
theorem relayRunAll_out (C : Crypto) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay) (x : Nat × Suite × Bytes × RelayOutput),
      x ∈ (relayRunAll C R tr).2 →
      ∃ pre now M post, tr = pre ++ (now, M) :: post ∧
        (relayStep C now (relayRunAll C R pre).1 M).2 = some x
  | [], R, x, h => by simp [relayRunAll] at h
  | (now, M) :: rest, R, x, h => by
    simp only [relayRunAll, List.mem_append] at h
    rcases h with h | h
    · cases ho : (relayStep C now R M).2 with
      | none => rw [ho] at h; cases h
      | some x' =>
        rw [ho] at h
        simp only [Option.toList_some, List.mem_singleton] at h
        subst h
        exact ⟨[], now, M, rest, rfl, ho⟩
    · obtain ⟨pre, t, M', post, he, ho⟩ := relayRunAll_out C rest _ x h
      exact ⟨(now, M) :: pre, t, M', post, by rw [he]; rfl, ho⟩

/-- Where a relay's record of a Publish for (`s`, `N`) comes from. -/
theorem relayRunAll_lastPublish_origin (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay),
      ((relayRunAll C R tr).1.store s N).lastPublish ≠ none →
      (R.store s N).lastPublish ≠ none ∨
      ∃ x ∈ tr, ∃ h p, decodeMessage R.supported x.2 = some ⟨h, .publish p⟩ ∧ h.suite = s ∧
        nodeId C s p.ik = N ∧ validRecord C x.1 s p.ik N p.signedPrekey = true
  | [], R, h => Or.inl h
  | (now, M) :: rest, R, h => by
    simp only [relayRunAll] at h
    rcases relayRunAll_lastPublish_origin C s N rest _ h with h1 | ⟨x, hx, h', p, hd, hs, hn, hv⟩
    · rcases relayStep_pub C now R M s N with ⟨hl, -⟩ | ⟨h'', p, hd, hs, hn, -, hv, -⟩
      · rw [hl] at h1; exact Or.inl h1
      · exact Or.inr ⟨(now, M), List.mem_cons_self .., h'', p, hd, hs, hn, hv⟩
    · rw [relayStep_supported] at hd
      exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h', p, hd, hs, hn, hv⟩

/-- T14 ("A relay MUST reject a Sealed Message … whose `receiver` is not a
    Node Identifier for which it has, in the last 30 days, accepted a
    Publish with a valid signed prekey"). In every run of a relay from the
    empty relay, every Sealed Message that the relay accepts for (`s`, `N`)
    comes after a Publish of suite `s` for `N` in the run, whose signed
    prekey was valid when the relay received it, and the relay accepted such
    a Publish less than 30 days before. A relay accepts no Sealed Message
    for a receiver that never published a valid signed prekey there. -/
theorem T14_no_mail_without_publish (C : Crypto) (sup : Suite → Bool) (tr : List (Nat × Bytes))
    (t : Nat) (s : Suite) (N M : Bytes)
    (hy : (t, s, N, RelayOutput.forward M) ∈
      (relayRunAll C ⟨sup, fun _ _ => RelayEntry.empty⟩ tr).2) :
    ∃ pre post, tr = pre ++ (t, M) :: post ∧
      ((relayRunAll C ⟨sup, fun _ _ => RelayEntry.empty⟩ pre).1.store s N).publishedRecently t
        = true ∧
      ∃ x ∈ pre, ∃ h p, decodeMessage sup x.2 = some ⟨h, .publish p⟩ ∧ h.suite = s ∧
        nodeId C s p.ik = N ∧ validRecord C x.1 s p.ik N p.signedPrekey = true := by
  obtain ⟨pre, now, M', post, he, ho⟩ := relayRunAll_out C tr _ _ hy
  obtain ⟨rfl, rfl, -, hp, -⟩ := T12_relay_forward_sound C now _ M' t s N M ho
  refine ⟨pre, post, he, hp, ?_⟩
  have hne : ((relayRunAll C ⟨sup, fun _ _ => RelayEntry.empty⟩ pre).1.store s N).lastPublish
      ≠ none := by
    intro h0
    simp [RelayEntry.publishedRecently, h0] at hp
  rcases relayRunAll_lastPublish_origin C s N pre _ hne with h0 | h0
  · exact absurd rfl h0
  · exact h0

/-! ## T14: retrieval at the relay -/

theorem retrieveOk_iff {C : Crypto} {own : List RelayAddress} {now : Nat} {R : Relay} {s : Suite}
    {b : RetrieveBody} {ch : Option (Suite × Bytes × Bytes × Nat)} :
    retrieveOk C own now R s b ch = true ↔
      ∃ N c t, ch = some (s, N, c, t) ∧ now < t + challengeWindow ∧ nodeId C s b.ik = N ∧
        b.relay ∈ own ∧ (R.store s N).retStatus ≠ some .revoked ∧
        C.verify s b.ik (retrieveSignedData s N c b.relay) b.signature = true := by
  cases ch with
  | none => simp [retrieveOk]
  | some x =>
    obtain ⟨s', N, c, t⟩ := x
    simp only [retrieveOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
      bne_iff_ne, ne_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨N, c, t, ⟨rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4, h5⟩
    · rintro ⟨N', c', t', ⟨rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

/-- What one received message does on a retrieval connection. -/
theorem connStep_cases (C : Crypto) (own : List RelayAddress) (via : Transport) (now : Nat)
    (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes) :
    let x := connStep C own via now rand R c M
    -- nothing happens
    (x = (R, c, none)) ∨
    -- a Retrieve Request is answered with a new Challenge
    (∃ h N, decodeMessage R.supported M = some ⟨h, .retrieveRequest N⟩ ∧ c.closed = false ∧
      via.unverified = false ∧ c.session = none ∧
      x = (R, { c with chal := some (h.suite, N, rand, now) }, some (.challenge rand))) ∨
    -- an accepted Retrieve is answered with the stored messages, as batch 0
    (∃ h b, decodeMessage R.supported M = some ⟨h, .retrieve b⟩ ∧ c.closed = false ∧
      via.unverified = false ∧ retrieveOk C own now R h.suite b c.chal = true ∧
      x = (R, { c with chal := none, session := some (h.suite, nodeId C h.suite b.ik),
                       pending := [(0, (R.store h.suite (nodeId C h.suite b.ik)).mail)],
                       sent := (R.store h.suite (nodeId C h.suite b.ik)).mail, next := 1 },
           some (.batch (R.store h.suite (nodeId C h.suite b.ik)).mail 0
                   (R.store h.suite (nodeId C h.suite b.ik)).mail.length))) ∨
    -- a rejected Retrieve closes the connection
    (∃ h b, decodeMessage R.supported M = some ⟨h, .retrieve b⟩ ∧ c.closed = false ∧
      via.unverified = false ∧ retrieveOk C own now R h.suite b c.chal = false ∧
      x = (R, { c with chal := none, closed := true }, some .close)) ∨
    -- a Retrieval Ack naming a batch of the connection deletes its messages
    (∃ h k s N j b, decodeMessage R.supported M = some ⟨h, .retrievalAck k⟩ ∧ c.closed = false ∧
      c.session = some (s, N) ∧ c.pending.find? (fun x => x.1 == k) = some (j, b) ∧
      x = (deleteBatch R s N b, { c with pending := c.pending.filter (fun x => x.1 != k) }, none)) := by
  simp only [connStep]
  split
  · exact Or.inl rfl
  · rename_i hcl
    have hcl : c.closed = false := by simpa using hcl
    split
    · rename_i h N hd
      split
      · exact Or.inl rfl
      · rename_i hv
        have hv : via.unverified = false ∧ c.session = none := by simpa using hv
        exact Or.inr (Or.inl ⟨h, N, hd, hcl, hv.1, hv.2, rfl⟩)
    · rename_i h b hd
      split
      · exact Or.inl rfl
      · rename_i hv
        have hv : via.unverified = false := by simpa using hv
        split
        · rename_i hok
          exact Or.inr (Or.inr (Or.inl ⟨h, b, hd, hcl, hv, hok, rfl⟩))
        · rename_i hok
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, b, hd, hcl, hv,
            by simpa using hok, rfl⟩)))
    · rename_i h k hd
      split
      · rename_i s N hs
        split
        · rename_i j b hf
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k, s, N, j, b, hd, hcl, hs, hf, rfl⟩)))
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- T14 (retrieval is authenticated; spec "Retrieving Stored Messages", step
    4). Under `Unforgeable`, a relay hands out the messages stored for a
    Node Identifier `N` only on a Retrieve received over a stream (or a
    datagram transport that verifies addresses), on an open connection whose
    last Challenge it sent less than 60 seconds before for a Retrieve Request
    for `N`, with an identity key whose Node Identifier is `N`, naming one of
    the relay's own addresses, while `N` is not revoked, and only if the
    holder of that identity key signed `retrieve_signed_data` over exactly
    that challenge and that address. The challenge is then used, and the
    messages handed out are exactly those stored for `N`. -/
theorem T14_retrieve_authentic {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop}
    (hU : Unforgeable C signedBy) {own : List RelayAddress} {via : Transport} {now : Nat}
    {rand : Bytes} {R R' : Relay} {c c' : Conn} {M : Bytes} {msgs : List Bytes} {j k : Nat}
    (h : connStep C own via now rand R c M = (R', c', some (.batch msgs j k))) :
    ∃ hd b N ch t, decodeMessage R.supported M = some ⟨hd, .retrieve b⟩ ∧
      via.unverified = false ∧ c.closed = false ∧
      c.chal = some (hd.suite, N, ch, t) ∧ now < t + challengeWindow ∧
      nodeId C hd.suite b.ik = N ∧ b.relay ∈ own ∧ (R.store hd.suite N).retStatus ≠ some .revoked ∧
      signedBy hd.suite b.ik (retrieveSignedData hd.suite N ch b.relay) ∧
      msgs = (R.store hd.suite N).mail ∧ j = 0 ∧ k = msgs.length ∧ R' = R ∧ c'.chal = none ∧
      c'.session = some (hd.suite, N) ∧ c'.pending = [(0, msgs)] ∧ c'.sent = msgs := by
  rcases connStep_cases C own via now rand R c M with h1 | ⟨hd, N, _, _, _, _, h1⟩ |
      ⟨hd, b, hdec, hcl, hv, hok, h1⟩ | ⟨hd, b, _, _, _, _, h1⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1⟩
  · rw [h1] at h; simp at h
  · rw [h1] at h; simp at h
  · rw [h1] at h
    simp only [Prod.mk.injEq, Option.some.injEq, ConnOut.batch.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨N, ch, t, hch, ht, hn, hr, hrev, hsig⟩ := retrieveOk_iff.mp hok
    subst hn
    exact ⟨hd, b, _, ch, t, hdec, hv, hcl, hch, ht, rfl, hr, hrev, hU _ _ _ _ hsig, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [h1] at h; simp at h
  · rw [h1] at h; simp at h

/-- T14, with `NodeIdInjective`: the identity key that signed is the one of
    `N` — no party without the private key of `N` can retrieve its
    messages. -/
theorem T14_retrieve_by_key_holder {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop}
    (hU : Unforgeable C signedBy) (hI : NodeIdInjective C) {own : List RelayAddress}
    {via : Transport} {now : Nat} {rand : Bytes} {R R' : Relay} {c c' : Conn} {M : Bytes}
    {msgs : List Bytes} {j k : Nat}
    (h : connStep C own via now rand R c M = (R', c', some (.batch msgs j k)))
    (s : Suite) (N ik : Bytes) (hs : c'.session = some (s, N)) (hik : nodeId C s ik = N) :
    ∃ ch t addr, c.chal = some (s, N, ch, t) ∧ now < t + challengeWindow ∧ addr ∈ own ∧
      signedBy s ik (retrieveSignedData s N ch addr) := by
  obtain ⟨hd, b, N', ch, t, -, -, -, hch, ht, hn, hr, -, hsig, -, -, -, -, -, hs', -⟩ :=
    T14_retrieve_authentic hU h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  have : b.ik = ik := hI _ _ _ (hn.trans hik.symm)
  subst this
  exact ⟨ch, t, b.relay, hch, ht, hr, hsig⟩

/-- T14 (single use, 60 seconds): on a connection with no unused Challenge,
    or whose Challenge is 60 seconds old or older, no Retrieve is accepted.
    After an accepted Retrieve the challenge is used (`T14_retrieve_authentic`:
    `c'.chal = none`), so the same Retrieve sent again on the connection is
    rejected and closes it. -/
theorem T14_challenge_single_use (C : Crypto) (own : List RelayAddress) (via : Transport)
    (now : Nat) (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes)
    (h : c.chal = none ∨ ∃ s N ch t, c.chal = some (s, N, ch, t) ∧ t + challengeWindow ≤ now) :
    ∀ msgs j k, (connStep C own via now rand R c M).2.2 ≠ some (.batch msgs j k) := by
  intro msgs j k hb
  have : connStep C own via now rand R c M =
      ((connStep C own via now rand R c M).1, (connStep C own via now rand R c M).2.1,
        some (.batch msgs j k)) := by rw [← hb]
  obtain ⟨hd, b, N, ch, t, -, -, -, hch, ht, -⟩ :=
    T14_retrieve_authentic (signedBy := fun _ _ _ => True) (fun _ _ _ _ _ => trivial) this
  rcases h with h | ⟨s', N', ch', t', h', hle⟩
  · rw [h] at hch; cases hch
  · rw [h'] at hch
    simp only [Option.some.injEq, Prod.mk.injEq] at hch
    obtain ⟨-, -, -, rfl⟩ := hch
    omega

/-- T14 ("a relay cannot use a Retrieve that it receives to retrieve the
    node's messages from another relay"; no replay of a Retrieve). Let the
    honest holder of the identity key `pk` of `N` sign `retrieve_signed_data`
    only over the pairs (challenge, address) of `L`. A relay whose own
    addresses and current challenge `ch` are not one of those pairs accepts
    no Retrieve for `N` — whatever Retrieve, from whatever party (for example
    one that the node sent to another relay, or one sent on another
    connection, whose challenge was another one). -/
theorem T14_retrieve_not_reusable {C : Crypto} {signedBy : Suite → Bytes → Bytes → Prop}
    (hU : Unforgeable C signedBy) (hI : NodeIdInjective C) (s : Suite) (pk : Bytes)
    (L : List (Bytes × RelayAddress))
    (hS : ∀ m, signedBy s pk m → ∃ x ∈ L, m = retrieveSignedData s (nodeId C s pk) x.1 x.2)
    (hL : ∀ x ∈ L, x.1.length = 32 ∧ relayAddressCodec.wf x.2)
    {own : List RelayAddress} {via : Transport} {now : Nat} {rand : Bytes} {R : Relay} {c : Conn}
    {ch : Bytes} {t : Nat} (hc : c.chal = some (s, nodeId C s pk, ch, t)) (hch : ch.length = 32)
    (hnot : ∀ x ∈ L, ¬ (x.1 = ch ∧ x.2 ∈ own)) (M : Bytes) :
    ∀ msgs j k, (connStep C own via now rand R c M).2.2 ≠ some (.batch msgs j k) := by
  intro msgs j k hb
  have : connStep C own via now rand R c M =
      ((connStep C own via now rand R c M).1, (connStep C own via now rand R c M).2.1,
        some (.batch msgs j k)) := by rw [← hb]
  obtain ⟨hd, b, N, ch', t', hdec, -, -, hch', -, hn, hr, -, hsig, -⟩ :=
    T14_retrieve_authentic hU this
  rw [hc] at hch'
  simp only [Option.some.injEq, Prod.mk.injEq] at hch'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hch'
  have hik : b.ik = pk := hI _ _ _ hn
  subst hik
  obtain ⟨x, hx, he⟩ := hS _ hsig
  obtain ⟨hx1, hx2⟩ := hL x hx
  obtain ⟨-, h1, h2⟩ := retrieveSignedData_inj rfl (hch.trans hx1.symm)
    (retrieve_relay_wf hdec) hx2 he
  exact hnot x hx ⟨h1.symm, h2 ▸ hr⟩

/-- T14 (spec "the Node Identifier is not revoked"). A relay hands out no
    stored message for a revoked Node Identifier. -/
theorem T14_revoked_cannot_retrieve (C : Crypto) (own : List RelayAddress) (via : Transport)
    (now : Nat) (rand : Bytes) (R R' : Relay) (c c' : Conn) (M : Bytes) (msgs : List Bytes)
    (j k : Nat) (h : connStep C own via now rand R c M = (R', c', some (.batch msgs j k)))
    (s : Suite) (N : Bytes)
    (hs : c'.session = some (s, N)) : (R.store s N).retStatus ≠ some .revoked := by
  obtain ⟨hd, b, N', ch, t, -, -, -, -, -, -, -, hr, -, -, -, -, -, -, hs', -⟩ :=
    T14_retrieve_authentic (signedBy := fun _ _ _ => True) (fun _ _ _ _ _ => trivial) h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  exact hr

/-- T14 ("The relay then deletes the messages of that batch"; "The relay
    deletes the messages of a batch when it receives a Retrieval Ack with
    that batch number"). On a retrieval connection, a stored message leaves
    the relay only on a Retrieval Ack whose `batch` is the number of a batch
    of the connection not yet acknowledged, and only if the message was in
    that batch; that batch was sent on the connection
    (`T14_retrieve_authentic`, `T14_push_batch`). Nothing else on the
    connection deletes a message. -/
theorem T14_deleted_only_after_ack (C : Crypto) (own : List RelayAddress) (via : Transport)
    (now : Nat) (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes) (s : Suite) (N m : Bytes)
    (hm : m ∈ (R.store s N).mail)
    (hgone : m ∉ ((connStep C own via now rand R c M).1.store s N).mail) :
    ∃ h k b, decodeMessage R.supported M = some ⟨h, .retrievalAck k⟩ ∧
      c.session = some (s, N) ∧ (k, b) ∈ c.pending ∧ m ∈ b := by
  rcases connStep_cases C own via now rand R c M with h1 | ⟨_, _, _, _, _, _, h1⟩ |
      ⟨_, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, h1⟩ |
      ⟨h, k, s', N', j, b, hd, _, hs, hf, h1⟩
  all_goals rw [h1] at hgone
  · exact absurd hm hgone
  · exact absurd hm hgone
  · exact absurd hm hgone
  · exact absurd hm hgone
  · have hj : j = k := by simpa using List.find?_some hf
    subst hj
    simp only [deleteBatch, update_store] at hgone
    split at hgone
    · rename_i hsn
      obtain ⟨rfl, rfl⟩ := hsn
      simp only [List.mem_filter, Bool.not_eq_true', not_and, Bool.not_eq_false] at hgone
      have := hgone hm
      exact ⟨h, j, b, hd, hs, List.mem_of_find?_eq_some hf, by simpa using this⟩
    · exact absurd hm hgone

/-- T14 ("ignores a Retrieval Ack whose `batch` names no batch of the
    connection, or one that it has already deleted"). A Retrieval Ack whose
    `batch` is the number of no batch waiting for its Ack on the connection
    changes nothing. -/
theorem T14_unknown_ack_ignored (C : Crypto) (own : List RelayAddress) (via : Transport)
    (now : Nat) (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes) (h : OuterHeader) (k : Nat)
    (hd : decodeMessage R.supported M = some ⟨h, .retrievalAck k⟩)
    (hk : ∀ x ∈ c.pending, x.1 ≠ k) :
    connStep C own via now rand R c M = (R, c, none) := by
  rcases connStep_cases C own via now rand R c M with h1 | ⟨_, _, hd', _⟩ |
      ⟨_, _, hd', _⟩ | ⟨_, _, hd', _⟩ | ⟨h', k', s, N, j, b, hd', _, _, hf, _⟩
  · exact h1
  · rw [hd] at hd'; simp at hd'
  · rw [hd] at hd'; simp at hd'
  · rw [hd] at hd'; simp at hd'
  · rw [hd] at hd'
    simp only [Option.some.injEq, PqsmMessage.mk.injEq, Body.retrievalAck.injEq] at hd'
    obtain ⟨-, rfl⟩ := hd'
    have hj : j = k := by simpa using List.find?_some hf
    exact absurd hj (hk _ (List.mem_of_find?_eq_some hf))

/-- The batches that the relay pushes on an open connection are stored
    messages not yet sent on the connection, numbered with the next number;
    a push deletes nothing. -/
theorem T14_push_batch (R : Relay) (c c' : Conn) (msgs : List Bytes) (j k : Nat)
    (h : connPush R c = (c', some (.batch msgs j k))) :
    ∃ s N, c.session = some (s, N) ∧ (∀ m ∈ msgs, m ∈ (R.store s N).mail ∧ m ∉ c.sent) ∧
      j = c.next ∧ k = msgs.length ∧ c'.pending = c.pending ++ [(c.next, msgs)] ∧
      c'.sent = c.sent ++ msgs ∧ c'.next = c.next + 1 := by
  unfold connPush at h
  split at h
  · rename_i s N hs
    split at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq, ConnOut.batch.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨s, N, hs, fun m hm => ?_, rfl, rfl, rfl, rfl, rfl⟩
      have := List.mem_filter.mp hm
      exact ⟨this.1, by simpa using this.2⟩
  · simp at h

/-! ## T14: a batch whose Ack is withheld is kept -/

/-- The batches of a connection: each waiting batch was sent on it and has a
    number below the next one; two waiting batches have different numbers
    and no message in common; before a Retrieve, nothing was sent; after an
    accepted Retrieve, no Challenge is waiting ("a relay ignores a Retrieve
    Request on a connection on which a Retrieve has been accepted"); and at
    most one batch waits for its Retrieval Ack ("the relay sends a batch
    only after it has received the Retrieval Ack of the previous one"). -/
def ConnInv (c : Conn) : Prop :=
  (c.session = none → c.pending = [] ∧ c.sent = []) ∧
  (∀ x ∈ c.pending, (∀ m ∈ x.2, m ∈ c.sent) ∧ x.1 < c.next) ∧
  c.pending.Pairwise (fun x y => x.1 ≠ y.1 ∧ ∀ m ∈ x.2, m ∉ y.2) ∧
  (c.session ≠ none → c.chal = none) ∧
  c.pending.length ≤ 1

theorem ConnInv.empty : ConnInv {} := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, fun h => absurd rfl h, ?_⟩ <;> simp

theorem ConnInv.step {C : Crypto} {own : List RelayAddress} {via : Transport} {now : Nat}
    {rand : Bytes} {R : Relay} {c : Conn} {M : Bytes} (hI : ConnInv c) :
    ConnInv (connStep C own via now rand R c M).2.1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hI
  rcases connStep_cases C own via now rand R c M with h | ⟨_, _, _, _, _, hse, h⟩ |
      ⟨hd, b, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, k, _, _, _, _, _, _, _, _, h⟩
  all_goals rw [h]
  · exact ⟨h0, h1, h2, h3, h4⟩
  · exact ⟨h0, h1, h2, fun h' => absurd hse h', h4⟩
  · refine ⟨fun h' => by simp at h', ?_, by simp, fun _ => rfl, by simp⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨fun m hm => hm, Nat.zero_lt_one⟩
  · exact ⟨h0, h1, h2, fun _ => rfl, h4⟩
  · refine ⟨fun hs => ?_, fun x hx => h1 x (List.mem_filter.mp hx).1, h2.filter _, h3,
      Nat.le_trans (List.length_filter_le _ _) h4⟩
    obtain ⟨hp, hs'⟩ := h0 hs
    exact ⟨by simp [hp], hs'⟩

theorem ConnInv.push {R : Relay} {c : Conn} (hI : ConnInv c) : ConnInv (connPush R c).1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hI
  unfold connPush
  split
  · rename_i s N hs
    split
    · exact ⟨h0, h1, h2, h3, h4⟩
    · rename_i hc
      have hp : c.pending = [] := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        simpa using hc.2
      refine ⟨(fun h' => by rw [hs] at h'; cases h'), ?_, ?_, h3, by simp [hp]⟩
      · intro x hx
        simp only [hp, List.nil_append, List.mem_singleton] at hx
        subst hx
        exact ⟨fun m hm => List.mem_append_right _ hm, by simp⟩
      · simp [hp]
  · exact ⟨h0, h1, h2, h3, h4⟩

theorem deleteBatch_retStatus (R : Relay) (s : Suite) (N : Bytes) (b : List Bytes) (s' : Suite)
    (N' : Bytes) : ((deleteBatch R s N b).store s' N').retStatus = (R.store s' N').retStatus := by
  simp only [deleteBatch, update_store]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rfl
  · rfl

theorem deleteBatch_supported (R : Relay) (s : Suite) (N : Bytes) (b : List Bytes) :
    (deleteBatch R s N b).supported = R.supported := rfl

theorem pairwise_disjoint_mem {l : List (Nat × List Bytes)}
    (hp : l.Pairwise (fun x y => x.1 ≠ y.1 ∧ ∀ m ∈ x.2, m ∉ y.2)) :
    ∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.1 → ∀ m ∈ x.2, m ∉ y.2 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons z l ih =>
    rcases List.pairwise_cons.mp hp with ⟨hz, hl⟩
    intro x hx y hy hxy m hmx hmy
    rcases List.mem_cons.mp hx with ex | lx <;> rcases List.mem_cons.mp hy with ey | ly
    · subst ex; subst ey; exact hxy rfl
    · subst ex; exact (hz y ly).2 m hmx hmy
    · subst ey; exact (hz x lx).2 m hmy hmx
    · exact ih hl x lx y ly hxy m hmx hmy

/-- One message on a connection with a batch `(b, ms)` waiting for its Ack,
    that is not a Retrieval Ack for `b`, keeps every message of `ms` stored
    and keeps the batch waiting. -/
theorem connStep_keeps_batch {C : Crypto} {own : List RelayAddress} {via : Transport}
    {now : Nat} {rand : Bytes} {R : Relay} {c : Conn} {M : Bytes} (hI : ConnInv c)
    {s : Suite} {N : Bytes} (hs : c.session = some (s, N)) {b : Nat} {ms : List Bytes}
    (hb : (b, ms) ∈ c.pending) (hM : ∀ h, decodeMessage R.supported M ≠ some ⟨h, .retrievalAck b⟩)
    {m : Bytes} (hm : m ∈ ms) :
    (m ∈ (R.store s N).mail → m ∈ ((connStep C own via now rand R c M).1.store s N).mail) ∧
    (b, ms) ∈ (connStep C own via now rand R c M).2.1.pending ∧
    (connStep C own via now rand R c M).2.1.session = some (s, N) := by
  rcases connStep_cases C own via now rand R c M with h | ⟨_, _, _, _, _, hse, h⟩ |
      ⟨_, _, _, _, _, hok, h⟩ | ⟨_, _, _, _, _, _, h⟩ |
      ⟨h', k, s', N', j, b', hd, _, hs', hf, h⟩
  · rw [h]; exact ⟨id, hb, hs⟩
  · rw [hs] at hse; cases hse
  · have hch : c.chal = none := hI.2.2.2.1 (by rw [hs]; simp)
    rw [hch] at hok
    simp [retrieveOk] at hok
  · rw [h]; exact ⟨id, hb, hs⟩
  · rw [h]
    rw [hs] at hs'
    simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    have hj : j = k := by simpa using List.find?_some hf
    subst hj
    have hkb : j ≠ b := fun e => hM h' (by rw [hd, e])
    have hmem := List.mem_of_find?_eq_some hf
    -- `m` is not in the acknowledged batch: the batches are disjoint
    have hnot : m ∉ b' := fun hm' =>
      pairwise_disjoint_mem hI.2.2.1 _ hb _ hmem (fun e => hkb e.symm) m hm hm'
    refine ⟨?_, ?_, hs⟩
    · intro hmail
      simp only [deleteBatch, update_store, ↓reduceIte, and_self, List.mem_filter]
      exact ⟨hmail, by simpa using hnot⟩
    · exact List.mem_filter.mpr ⟨hb, by simpa using fun e => hkb e.symm⟩

/-- A relay step keeps a stored message, unless the Node Identifier becomes
    revoked. -/
theorem relayStep_mail_keep (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite)
    (N m : Bytes) (hm : m ∈ (R.store s N).mail) :
    m ∈ ((relayStep C now R M).1.store s N).mail ∨
    ((relayStep C now R M).1.store s N).retStatus = some .revoked := by
  simp only [relayStep]
  split
  · simp only [relayPublish]
    split
    · exact Or.inl hm
    · rw [update_store]; split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact Or.inl hm
      · exact Or.inl hm
  · simp only [relayAnswer]
    split
    · exact Or.inl hm
    · simp only [relayFetch]
      split
      · split
        · split <;> (rw [update_store]; split <;> (try (rename_i hk; obtain ⟨rfl, rfl⟩ := hk)) <;>
            exact Or.inl hm)
        · rw [update_store]; split <;> (try (rename_i hk; obtain ⟨rfl, rfl⟩ := hk)) <;>
            exact Or.inl hm
      · rw [update_store]; split <;> (try (rename_i hk; obtain ⟨rfl, rfl⟩ := hk)) <;>
          exact Or.inl hm
  all_goals first
    | (simp only [relayRetire]
       split
       · exact Or.inl hm
       · split
         · exact Or.inl hm
         · rw [update_store]; split
           · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
             split
             · rename_i hr; right; simp [hr]
             · exact Or.inl hm
           · exact Or.inl hm)
    | (simp only [relaySealed]
       split
       · exact Or.inl hm
       · rw [update_store]
         split
         · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
           exact Or.inl (List.mem_append_left _ hm)
         · exact Or.inl hm)
    | exact Or.inl hm

theorem relayStep_revoked_stays (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite)
    (N : Bytes) (h : (R.store s N).retStatus = some .revoked) :
    ((relayStep C now R M).1.store s N).retStatus = some .revoked := by
  rcases (T9_relay_status_step C now R M s N).1 with h1 | ⟨c, st, -, hn, h1⟩
  · rw [h1, h]
  · rw [h, nextStatus_revoked] at hn; cases hn

/-- What happens on one connection of a relay: a message received on the
    connection, a batch pushed on it, or a message that the relay receives
    from elsewhere (a Sealed Message that arrives, a Publish, …). -/
inductive ConnEv
  | msg (now : Nat) (rand M : Bytes)
  | push
  | relay (now : Nat) (M : Bytes)
  | close

def connRun (C : Crypto) (own : List RelayAddress) (via : Transport) :
    Relay → Conn → List ConnEv → Relay × Conn
  | R, c, [] => (R, c)
  | R, c, .msg now rand M :: rest =>
    connRun C own via (connStep C own via now rand R c M).1
      (connStep C own via now rand R c M).2.1 rest
  | R, c, .push :: rest => connRun C own via R (connPush R c).1 rest
  | R, c, .relay now M :: rest => connRun C own via (relayStep C now R M).1 c rest
  | R, c, .close :: rest => connRun C own via R (connClose c) rest

theorem connStep_supported (C : Crypto) (own : List RelayAddress) (via : Transport) (now : Nat)
    (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes) :
    (connStep C own via now rand R c M).1.supported = R.supported := by
  rcases connStep_cases C own via now rand R c M with h | ⟨_, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  all_goals rw [h]
  all_goals rfl

theorem connStep_retStatus (C : Crypto) (own : List RelayAddress) (via : Transport) (now : Nat)
    (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes) (s : Suite) (N : Bytes) :
    ((connStep C own via now rand R c M).1.store s N).retStatus = (R.store s N).retStatus := by
  rcases connStep_cases C own via now rand R c M with h | ⟨_, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  all_goals rw [h]
  all_goals first | rfl | exact deleteBatch_retStatus _ _ _ _ _ _

/-- T14 (a withheld Retrieval Ack never deletes its batch; spec "A relay
    that receives no Retrieval Ack for a batch keeps its messages, and sends
    them again at the next retrieval", "The relay deletes the messages of a
    batch when it receives a Retrieval Ack with that batch number"). On a
    connection whose batches satisfy `ConnInv` (every connection from the
    empty one: `ConnInv.empty`, `ConnInv.step`, `ConnInv.push`), let the
    batch numbered `b` wait for its Ack and contain the stored message `m`.
    Whatever happens next on the connection and at the relay — Retrieval
    Acks for any other batch, pushes of further batches, new messages,
    Publishes, Retirement messages — as long as no Retrieval Ack names `b`,
    the batch keeps waiting and `m` stays stored, unless the Node Identifier
    becomes revoked (then the relay deletes all its messages). This replaces
    the round-eleven witness `Defect_skipped_ack_deletes_batch`. -/
theorem T14_withheld_batch_kept (C : Crypto) (own : List RelayAddress) (via : Transport)
    (s : Suite) (N : Bytes) (b : Nat) (ms : List Bytes) (m : Bytes) (hm : m ∈ ms) :
    ∀ (evs : List ConnEv) (R : Relay) (c : Conn), ConnInv c → c.session = some (s, N) →
      (b, ms) ∈ c.pending →
      (m ∈ (R.store s N).mail ∨ (R.store s N).retStatus = some .revoked) →
      (∀ now rand M h, ConnEv.msg now rand M ∈ evs →
        decodeMessage R.supported M ≠ some ⟨h, .retrievalAck b⟩) →
      (b, ms) ∈ (connRun C own via R c evs).2.pending ∧
      (m ∈ ((connRun C own via R c evs).1.store s N).mail ∨
       ((connRun C own via R c evs).1.store s N).retStatus = some .revoked)
  | [], R, c, _, _, hb, hmail, _ => ⟨hb, hmail⟩
  | .msg now rand M :: rest, R, c, hI, hs, hb, hmail, hno => by
    simp only [connRun]
    obtain ⟨h1, h2, h3⟩ := connStep_keeps_batch (C := C) (own := own) (via := via) (now := now)
      (rand := rand) hI hs hb (fun h => hno now rand M h (List.mem_cons_self ..)) hm
    refine T14_withheld_batch_kept C own via s N b ms m hm rest _ _ hI.step h3 h2 ?_ ?_
    · rcases hmail with hk | hr
      · exact Or.inl (h1 hk)
      · exact Or.inr (by rw [connStep_retStatus]; exact hr)
    · intro now' rand' M' h hM
      rw [connStep_supported]
      exact hno now' rand' M' h (List.mem_cons_of_mem _ hM)
  | .push :: rest, R, c, hI, hs, hb, hmail, hno => by
    simp only [connRun]
    have hb' : (b, ms) ∈ (connPush R c).1.pending := by
      simp only [connPush, hs]; split
      · exact hb
      · exact List.mem_append_left _ hb
    have hs' : (connPush R c).1.session = some (s, N) := by
      simp only [connPush, hs]; split <;> first | exact hs | rfl
    exact T14_withheld_batch_kept C own via s N b ms m hm rest _ _ hI.push hs' hb' hmail
      (fun now rand M h hM => hno now rand M h (List.mem_cons_of_mem _ hM))
  | .relay now M :: rest, R, c, hI, hs, hb, hmail, hno => by
    simp only [connRun]
    refine T14_withheld_batch_kept C own via s N b ms m hm rest _ _ hI hs hb ?_ ?_
    · rcases hmail with hk | hr
      · exact relayStep_mail_keep C now R M s N m hk
      · exact Or.inr (relayStep_revoked_stays C now R M s N hr)
    · intro now' rand M' h hM
      rw [relayStep_supported]
      exact hno now' rand M' h (List.mem_cons_of_mem _ hM)
  | .close :: rest, R, c, hI, hs, hb, hmail, hno => by
    simp only [connRun]
    exact T14_withheld_batch_kept C own via s N b ms m hm rest _ _
      ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩ hs hb hmail
      (fun now rand M h hM => hno now rand M h (List.mem_cons_of_mem _ hM))

/-! ## T14: no later batch before a withheld one -/

/-- T14 ("the relay sends a batch only after it has received the Retrieval
    Ack of the previous one"). While a batch waits for its Retrieval Ack, the
    relay pushes nothing on the connection; on a closed connection it sends
    nothing and nothing it receives there changes anything. -/
theorem T14_no_batch_while_waiting (R : Relay) (c : Conn) (hp : c.pending ≠ []) :
    connPush R c = (c, none) := by
  unfold connPush
  split
  · have : (!c.pending.isEmpty) = true := by
      cases h : c.pending with
      | nil => exact absurd h hp
      | cons _ _ => rfl
    simp [this]
  · rfl

theorem T14_closed_inert (C : Crypto) (own : List RelayAddress) (via : Transport) (now : Nat)
    (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes) (hc : c.closed = true) :
    connStep C own via now rand R c M = (R, c, none) ∧ connPush R c = (c, none) := by
  refine ⟨by simp [connStep, hc], ?_⟩
  unfold connPush
  split
  · simp [hc]
  · rfl

/-- A Sealed Message that a relay accepts for (`s`, `N`) is added at the end
    of the messages it stores for them. -/
theorem relayStep_forward_mail {C : Crypto} {now : Nat} {R : Relay} {M : Bytes} {t : Nat}
    {s : Suite} {N M' : Bytes} (hf : (relayStep C now R M).2 = some (t, s, N, .forward M')) :
    ((relayStep C now R M).1.store s N).mail = (R.store s N).mail ++ [M'] := by
  obtain ⟨rfl, rfl, hr, hp, h, sb, hd, rfl, rfl, -⟩ := T12_relay_forward_sound C now R M t s N M' hf
  simp only [relayStep, hd] at hf ⊢
  simp only [relaySealed] at hf ⊢
  split at hf
  · simp at hf
  · rename_i hc
    simp only [hc, ↓reduceIte, update_store]
    simp

/-- One relay step, for the messages stored for (`s`, `N`): unchanged, one
    message added at the end, or all deleted because `N` became revoked. -/
theorem relayStep_mail_shape (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite)
    (N : Bytes) :
    ((relayStep C now R M).1.store s N).mail = (R.store s N).mail ∨
    (∃ M', ((relayStep C now R M).1.store s N).mail = (R.store s N).mail ++ [M']) ∨
    ((relayStep C now R M).1.store s N).retStatus = some .revoked := by
  simp only [relayStep]
  split
  · simp only [relayPublish]
    split
    · exact Or.inl rfl
    · rw [update_store]; split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; exact Or.inl rfl
      · exact Or.inl rfl
  · simp only [relayAnswer]
    split
    · exact Or.inl rfl
    · simp only [relayFetch]
      split
      · split
        · split <;> (rw [update_store]; split <;> (try (rename_i hk; obtain ⟨rfl, rfl⟩ := hk)) <;>
            exact Or.inl rfl)
        · rw [update_store]; split <;> (try (rename_i hk; obtain ⟨rfl, rfl⟩ := hk)) <;>
            exact Or.inl rfl
      · rw [update_store]; split <;> (try (rename_i hk; obtain ⟨rfl, rfl⟩ := hk)) <;>
          exact Or.inl rfl
  all_goals first
    | (simp only [relayRetire]
       split
       · exact Or.inl rfl
       · split
         · exact Or.inl rfl
         · rw [update_store]; split
           · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
             split
             · rename_i hr; right; right; simp [hr]
             · exact Or.inl rfl
           · exact Or.inl rfl)
    | (simp only [relaySealed]
       split
       · exact Or.inl rfl
       · rw [update_store]
         split
         · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
           exact Or.inr (Or.inl ⟨_, rfl⟩)
         · exact Or.inl rfl)
    | exact Or.inl rfl

/-- The order of two stored messages is kept by the relay, unless `N`
    becomes revoked. -/
theorem relayRunAll_pair_kept (C : Crypto) (s : Suite) (N m m' : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay),
      (List.Sublist [m, m'] (R.store s N).mail ∨ (R.store s N).retStatus = some .revoked) →
      (List.Sublist [m, m'] ((relayRunAll C R tr).1.store s N).mail ∨
        ((relayRunAll C R tr).1.store s N).retStatus = some .revoked)
  | [], R, h => h
  | (now, M) :: rest, R, h => by
    simp only [relayRunAll]
    apply relayRunAll_pair_kept C s N m m' rest
    rcases h with h | h
    · rcases relayStep_mail_shape C now R M s N with h1 | ⟨M', h1⟩ | h1
      · exact Or.inl (h1 ▸ h)
      · exact Or.inl (h1 ▸ h.trans (List.sublist_append_left _ _))
      · exact Or.inr h1
    · exact Or.inr (relayStep_revoked_stays C now R M s N h)

/-- T14 (spec "Retrieving Stored Messages": the relay sends the stored
    messages "in the order in which it received them"; a node that withholds
    an Ack "closes the connection, so that the relay sends it no later batch
    before the messages of this one, and retrieves again on a new one").
    Let `m` be stored at the relay for (`s`, `N`) — a message of a batch
    whose Ack the node withheld, for example. In any later run of the relay
    in which it accepts a message `m'` for (`s`, `N`), at the end `m` is
    still stored before `m'` (or `N` is revoked and nothing is stored). So
    batch 0 of the next retrieval (`T14_retrieve_authentic`: every stored
    message, in order) has `m` before `m'`, and the node, which processes a
    batch in order (`RNode.runBatch`), processes `m` before `m'`: no later
    message of the same sender is accepted before `m` because of retrieval,
    and step 10 rejects none of them for that reason. Together with
    `T14_no_batch_while_waiting` and `T14_closed_inert` (no batch is pushed
    while one waits, and nothing more on a closed connection), this replaces
    the round-twelve witness `Defect_withheld_then_pushed_lost`. -/
theorem T14_earlier_before_later (C : Crypto) (s : Suite) (N m m' : Bytes) (t : Nat) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay),
      (m ∈ (R.store s N).mail ∨ (R.store s N).retStatus = some .revoked) →
      (t, s, N, RelayOutput.forward m') ∈ (relayRunAll C R tr).2 →
      (List.Sublist [m, m'] ((relayRunAll C R tr).1.store s N).mail ∨
        ((relayRunAll C R tr).1.store s N).retStatus = some .revoked)
  | [], R, _, ho => by simp [relayRunAll] at ho
  | (now, M) :: rest, R, h, ho => by
    simp only [relayRunAll, List.mem_append] at ho ⊢
    rcases ho with ho | ho
    · cases hx : (relayStep C now R M).2 with
      | none => rw [hx] at ho; cases ho
      | some x =>
        rw [hx] at ho
        simp only [Option.toList_some, List.mem_singleton] at ho
        subst ho
        apply relayRunAll_pair_kept C s N m m' rest
        rcases h with h | h
        · left
          rw [relayStep_forward_mail hx]
          exact List.Sublist.append (List.singleton_sublist.mpr h) (List.Sublist.refl _)
        · obtain ⟨-, -, hr, -⟩ := T12_relay_forward_sound C now R M t s N m' hx
          exact absurd h hr
    · apply T14_earlier_before_later C s N m m' t rest _ _ ho
      rcases h with h | h
      · exact relayStep_mail_keep C now R M s N m h
      · exact Or.inr (relayStep_revoked_stays C now R M s N h)

/-- T13 (spec "Transport": "A relay MUST reject a Fetch, a Retrieve Request
    or a Retrieve that it receives over a datagram transport that does not
    verify source addresses"). Such a Retrieve Request or Retrieve changes
    nothing and is not answered (for a Fetch: `T13_unverified_fetch_rejected`). -/
theorem T13_unverified_retrieval_rejected (C : Crypto) (own : List RelayAddress) (via : Transport)
    (hv : via.unverified = true) (now : Nat) (rand : Bytes) (R : Relay) (c : Conn) (M : Bytes)
    (h : OuterHeader) (hM : (∃ N, decodeMessage R.supported M = some ⟨h, .retrieveRequest N⟩) ∨
      ∃ b, decodeMessage R.supported M = some ⟨h, .retrieve b⟩) :
    connStep C own via now rand R c M = (R, c, none) := by
  rcases connStep_cases C own via now rand R c M with h1 | ⟨_, _, _, _, hv', _⟩ |
      ⟨_, _, _, _, hv', _⟩ | ⟨_, _, _, _, hv', _⟩ | ⟨h', k, _, _, _, _, hd, _⟩
  · exact h1
  · rw [hv] at hv'; cases hv'
  · rw [hv] at hv'; cases hv'
  · rw [hv] at hv'; cases hv'
  · rcases hM with ⟨N, hM⟩ | ⟨b, hM⟩ <;> rw [hM] at hd <;> simp at hd

/-! ## T3/T14: a batch sent again is harmless -/

/-- T3/T14 ("A Sealed Message that a node receives twice is rejected the
    second time … so sending a batch again after a lost Retrieval Ack is
    safe"). In any sequence of received byte strings — a batch followed by
    the same batch again, for example — the Inner Messages that one identity
    key accepts are pairwise different: each is accepted at most once. -/
theorem T3_batch_resend_harmless (C : Crypto) (rl : RateLimit) (s : State)
    (Ms : List (Nat × Bytes)) :
    (runTrace C rl s Ms).2.Pairwise (fun a b => a.inner ≠ b.inner) :=
  (T3_sequences_increasing (C := C) (rl := rl) s Ms).imp fun {a b} h e => by
    have := h (by rw [e])
    rw [e] at this
    exact Nat.lt_irrefl _ this

theorem RNode.runBatch_run (C : Crypto) (rl : RateLimit) (now : Nat) (src : RelayAddress) :
    ∀ (batch : List Bytes) (r : RNode),
      ((r.runBatch C rl now src batch).1, (r.runBatch C rl now src batch).2.1) =
        r.run C rl (batch.map fun M => (now, .recv src M))
  | [], r => rfl
  | M :: rest, r => by
    rw [RNode.runBatch, List.map_cons, RNode.run]
    have := RNode.runBatch_run C rl now src rest (r.step C rl now (.recv src M)).1
    rw [← this]

/-- The flag of `runBatch` is false exactly when no message of the batch was
    rejected only because of the rate limit, in the state in which the node
    processed it. -/
theorem RNode.runBatch_flag (C : Crypto) (rl : RateLimit) (now : Nat) (src : RelayAddress) :
    ∀ (batch : List Bytes) (r : RNode), (r.runBatch C rl now src batch).2.2 = false →
      ∀ pre M post, batch = pre ++ M :: post →
        (r.run C rl (pre.map fun M => (now, .recv src M))).1.rateOnly C rl now src M = false
  | [], r, _, pre, M, post, h => by cases pre <;> cases h
  | M0 :: rest, r, hf, pre, M, post, h => by
    simp only [RNode.runBatch, Bool.or_eq_false_iff] at hf
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hf.1
    | cons x pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact RNode.runBatch_flag C rl now src rest _ hf.2 pre M post h

/-- T14 (node side: "After it has processed them, the node sends a Retrieval
    Ack whose `batch` is that of the Retrieval End"; "A node SHOULD NOT send the Retrieval Ack of a
    batch in which it rejected a message only because its limit on the
    creation of new peer records was exceeded"). The node acknowledges a
    batch only with the number of its Retrieval End, when the `count` of the
    Retrieval End is the number of messages that it received in it, after
    processing every one of them, and only if it rejected none of them only
    because of its rate limit. (Statement extended in round eleven by the
    last conjunct, and in round twelve by the batch number.) -/
theorem T14_ack_after_processing (C : Crypto) (rl : RateLimit) (now : Nat) (src : RelayAddress)
    (r r' : RNode) (batch : List Bytes) (num count k : Nat) (outs : List (Nat × RRes))
    (h : nodeBatch C rl now src r batch num count = (r', outs, some k)) :
    k = num ∧ batch.length = count ∧ r' = (r.run C rl (batch.map fun M => (now, .recv src M))).1 ∧
    ∀ pre M post, batch = pre ++ M :: post →
      (r.run C rl (pre.map fun M => (now, .recv src M))).1.rateOnly C rl now src M = false := by
  simp only [nodeBatch, Prod.mk.injEq] at h
  obtain ⟨rfl, -, h3⟩ := h
  have hr := congrArg Prod.fst (RNode.runBatch_run C rl now src batch r)
  simp only at hr
  split at h3
  · rename_i hl
    simp only [Option.some.injEq] at h3
    subst h3
    exact ⟨rfl, hl.1, hr, RNode.runBatch_flag C rl now src batch r hl.2⟩
  · cases h3

/-! ## T14: a batch with a rate-limited message is retrieved again -/

theorem receiveSealedDetailed_rl_congr {C : Crypto} {rl rl' : RateLimit} {now : Nat} {s : State}
    (h : rl s now = rl' s now) (M : Bytes) :
    receiveSealedDetailed C rl now s M = receiveSealedDetailed C rl' now s M := by
  unfold receiveSealedDetailed
  simp only [h]

theorem receiveDetailed_rl_congr {C : Crypto} {rl rl' : RateLimit} {now : Nat} {s : State}
    (h : rl s now = rl' s now) (M : Bytes) :
    receiveDetailed C rl now s M = receiveDetailed C rl' now s M := by
  unfold receiveDetailed
  simp only [receiveSealedDetailed_rl_congr h]

theorem SuiteNode.recv_rl_congr {C : Crypto} {rl rl' : RateLimit} {now : Nat}
    (h : ∀ s, rl s now = rl' s now) (n : SuiteNode) (M : Bytes) :
    n.recv C rl now M = n.recv C rl' now M := by
  unfold SuiteNode.recv
  simp only [receiveDetailed_rl_congr (h _)]

theorem RNode.step_recv_rl_congr {C : Crypto} {rl rl' : RateLimit} {now : Nat}
    (h : ∀ s, rl s now = rl' s now) (r : RNode) (src : RelayAddress) (M : Bytes) :
    r.step C rl now (.recv src M) = r.step C rl' now (.recv src M) := by
  simp only [RNode.step, SuiteNode.step, SuiteNode.recv_rl_congr h]

/-- T14 ("it retrieves the batch again later, when … the others can be
    accepted"). The rate limit acts only in step 11 and only through its
    value now: at a time `now` at which the limit allows (it is not exceeded
    in any state), receiving a byte string has exactly the outcome that it
    has without a limit. A message that was rejected only because of the
    limit, retrieved again then, is accepted exactly when it is acceptable
    without a limit, and no message is rejected only because of the limit. -/
theorem T14_rate_limited_accepted_later (C : Crypto) (rl : RateLimit) (now : Nat)
    (hrl : ∀ s, rl s now = false) (r : RNode) (src : RelayAddress) (M : Bytes) :
    r.step C rl now (.recv src M) = r.step C noLimit now (.recv src M) ∧
    r.rateOnly C rl now src M = false := by
  have h : ∀ s, rl s now = noLimit s now := fun s => by rw [hrl]; rfl
  refine ⟨RNode.step_recv_rl_congr h r src M, ?_⟩
  simp only [RNode.rateOnly, RNode.step_recv_rl_congr h r src M]
  cases (r.step C noLimit now (.recv src M)).2 <;> rfl

/-- A rejected byte string changes nothing in the relay table, the Bundle
    sources and the suite, except the expiry housekeeping of time `now`. -/
theorem RNode.step_recv_reject {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode}
    {src : RelayAddress} {M : Bytes} (h : (r.step C rl now (.recv src M)).2 = none) :
    (r.step C rl now (.recv src M)).1 = { r with n := r.n.housekeep C now } ∧
    (r.n.housekeep C now).recv C rl now M = none := by
  simp only [RNode.step] at h ⊢
  cases hst : r.n.step C rl now (.recv M) with
  | mk n' o =>
    rw [hst] at h
    rcases SuiteNode.step_recv_event hst with ⟨e, rfl, -⟩ | ⟨rfl, rfl, h1⟩
    · simp at h
    · exact ⟨rfl, h1⟩

/-- T3/T14 ("it retrieves the batch again later, when the messages that it
    accepted are rejected as replays"). For the state of an identity key: a
    Sealed Message that it accepted is rejected when it receives it again,
    at any later time, and the state is then unchanged. -/
theorem T3_resent_rejected_unchanged {C : Crypto} {rl : RateLimit} {now : Nat} {s s' : State}
    {M : Bytes} {a : Accepted} (h : receiveDetailed C rl now s M = some (s', .sealed a))
    (now' : Nat) :
    receiveDetailed C rl now' s' M = none ∧ stepState C rl now' s' M = s' := by
  have h1 := T3_replay_rejected h now'
  refine ⟨h1, ?_⟩
  simp only [stepState, h1]

/-! ## T14: a removed relay is retrieved from while a sender may hold its Bundles -/

theorem KeyRelays.step_lastPub (now : Nat) (k : KeyRelays) (op : KeyRelayOp) (a : RelayAddress)
    (t : Nat) (h : k.lastPub a = some t) : ∃ t', (k.step now op).lastPub a = some t' ∧ t ≤ t' := by
  cases op with
  | publish a' =>
    simp only [KeyRelays.step]
    by_cases ha : a = a'
    · subst ha; rw [h]; exact ⟨max t now, by simp, Nat.le_max_left _ _⟩
    · exact ⟨t, by simp [ha, h], Nat.le_refl _⟩
  | add a' => simp only [KeyRelays.step]; split <;> exact ⟨t, h, Nat.le_refl _⟩
  | remove a' => exact ⟨t, h, Nat.le_refl _⟩
  | retrieve a' => exact ⟨t, h, Nat.le_refl _⟩

theorem KeyRelays.run_lastPub :
    ∀ (ops : List (Nat × KeyRelayOp)) (k : KeyRelays) (a : RelayAddress) (t : Nat),
      k.lastPub a = some t → ∃ t', (k.run ops).lastPub a = some t' ∧ t ≤ t'
  | [], k, a, t, h => ⟨t, h, Nat.le_refl _⟩
  | (now, op) :: rest, k, a, t, h => by
    obtain ⟨t1, h1, ht1⟩ := k.step_lastPub now op a t h
    obtain ⟨t2, h2, ht2⟩ := KeyRelays.run_lastPub rest _ a t1 h1
    exact ⟨t2, h2, by omega⟩

/-- T14 (spec "Relays of a Node": "MUST continue to retrieve from a relay
    that it removed from its relay list until 30 days after it last published
    prekeys there, since senders can hold Bundles from that relay until
    then"). In any run of the relay list of an identity key — publishing,
    adding and removing relays in any order — if the key published at relay
    `a` at time `t` a Prekey Record with `not_after ≤ t + 30 days` (every
    valid one, `validRecord`), then at every later time `now` before that
    `not_after`, while a sender can still use a Bundle with it, `a` is among
    the relays from which the node must retrieve, whether it is still in the
    relay list or not. -/
theorem T14_removed_relay_retrieved (pre post : List (Nat × KeyRelayOp)) (k : KeyRelays)
    (a : RelayAddress) (t notAfter now : Nat) (hb : notAfter ≤ t + thirtyDays)
    (hnow : now < notAfter) :
    (k.run (pre ++ (t, .publish a) :: post)).mustRetrieve now a = true := by
  have hrun : ∀ (l1 l2 : List (Nat × KeyRelayOp)) (k : KeyRelays),
      k.run (l1 ++ l2) = (k.run l1).run l2 := by
    intro l1 l2
    induction l1 with
    | nil => intro k; rfl
    | cons x l ih => intro k; obtain ⟨n, o⟩ := x; exact ih _
  rw [hrun]
  have h1 : ∃ t1, (((k.run pre).step t (.publish a)).lastPub a) = some t1 ∧ t ≤ t1 := by
    simp only [KeyRelays.step, ↓reduceIte]
    cases (k.run pre).lastPub a with
    | none => exact ⟨t, rfl, Nat.le_refl _⟩
    | some t0 => exact ⟨_, rfl, Nat.le_max_right _ _⟩
  obtain ⟨t1, h1, ht1⟩ := h1
  obtain ⟨t2, h2, ht2⟩ := KeyRelays.run_lastPub post _ a t1 h1
  simp only [KeyRelays.run] at h2 ⊢
  simp only [KeyRelays.mustRetrieve, h2, Bool.or_eq_true, decide_eq_true_eq]
  right
  omega

/-- T14 ("MUST continue to retrieve from a relay that it removed from its
    relay list until 30 days after it last published prekeys there, and at
    least once after that moment"). A relay at which the key last published
    at `t` stays among the relays from which it must retrieve, at any time,
    as long as no retrieval there happened at or after `t + 30 days`. -/
theorem T14_removed_relay_retrieved_once_after (k : KeyRelays) (a : RelayAddress) (t now : Nat)
    (hp : k.lastPub a = some t) (hr : ∀ u, k.lastRet a = some u → u < t + thirtyDays) :
    k.mustRetrieve now a = true := by
  simp only [KeyRelays.mustRetrieve, hp, Bool.or_eq_true]
  right
  cases h : k.lastRet a with
  | none => simp
  | some u =>
    have := hr u h
    simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Nat.not_le]
    exact Or.inr this

/-- After a retrieval at or after `t + 30 days`, a removed relay at which
    the key last published at `t` is no longer one at which it must
    retrieve. -/
theorem T14_removed_relay_released (k : KeyRelays) (a : RelayAddress) (t u now : Nat)
    (hl : k.list.contains a = false) (hp : k.lastPub a = some t) (hr : k.lastRet a = some u)
    (hu : t + thirtyDays ≤ u) (hn : t + thirtyDays ≤ now) :
    k.mustRetrieve now a = false := by
  simp only [KeyRelays.mustRetrieve, hl, hp, hr, Bool.false_or]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, Bool.not_eq_false',
    decide_eq_true_eq]
  exact ⟨hn, hu⟩

/-! ## T14: the successor of a Rotation is fetchable at the relays of `N` -/

/-- T14 ("when it accepts a Rotation for `N` whose successor is verified and
    has no relay list for the successor, the relay list of `N`, as the relay
    list of the successor, without a `sequence`"). When the suite accepts a
    Rotation for `N` (received directly or in a Retirement Notice) whose
    successor `S` of the same suite is verified, the node holds the relay
    list `l` of `N` and none for `S`: afterwards the relay table holds `l`
    for `S` without a sequence, and a Fetch for `S` to any relay of `l` is
    sent there whenever the suite sends it. This replaces the round-ten
    witness `Defect_successor_not_fetchable`. -/
theorem T14_successor_fetchable {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode}
    {src : RelayAddress} {M N S X : Bytes} {n' : SuiteNode} {e : Event} {l : List RelayAddress}
    {q : Option Nat}
    (hst : r.n.step C rl now (.recv M) = (n', some (.event e)))
    (hrot : rotationOf (r.n.suiteView C).suite M e = some (N, S, X))
    (hv : successorVerifiedIn C (r.n.suiteView C) X = true)
    (hS : r.table S = none) (hN : r.table N = some (l, q)) :
    (r.step C rl now (.recv src M)).1.table S = some (l, none) ∧
    ∀ dst ∈ l, ∀ now' n'' o,
      (r.step C rl now (.recv src M)).1.n.step C rl now' (.fetch S) = (n'', some o) →
      (r.step C rl now (.recv src M)).1.step C rl now' (.fetch S dst) =
        ({ (r.step C rl now (.recv src M)).1 with n := n'' }, some (.toRelay dst o)) := by
  have ht : (r.step C rl now (.recv src M)).1.table S = some (l, none) := by
    simp only [RNode.step, hst, RelayTable.onEvent, rotationOf_relayListOf hrot, hrot, hv, hS,
      and_self, ↓reduceIte, hN, RelayTable.set]
  refine ⟨ht, fun dst hd now' n'' o ho => ?_⟩
  generalize (r.step C rl now (.recv src M)).1 = r1 at ht ho ⊢
  simp only [RNode.step, ht, List.contains_iff_mem, hd, ↓reduceIte, ho]

/-- T14 ("A node that did not support `new_suite` when it accepted a
    Rotation MAY verify the successor later … This changes no state other
    than the relay table: if the successor is then verified, the node … if
    it has no relay list for the successor, records that of `N` for it").
    When the node verifies later, from the copy `M`, the successor `S` (of
    the suite of the node) of the Rotation recorded for `N`, holds the relay
    list `l` of `N` and none for `S`: the step changes only the relay table,
    which then holds `l` for `S` without a sequence, sends nothing, and a
    Fetch for `S` to any relay of `l` is sent there whenever the suite sends
    it. -/
theorem T14_successor_fetchable_later {C : Crypto} {rl : RateLimit} {now : Nat} {r : RNode}
    {M N S hh : Bytes} {ns : Nat} {l : List RelayAddress} {q : Option Nat}
    (hv : verifyLater C (r.n.suiteView C) M = some N)
    (hr : r.n.retired N = some (.rotated ns S hh)) (hns : ns = r.n.suite.toByte)
    (hS : r.table S = none) (hN : r.table N = some (l, q)) :
    r.step C rl now (.verifyLater M) = ({ r with table := r.table.set S (l, none) }, none) ∧
    (r.step C rl now (.verifyLater M)).1.table S = some (l, none) ∧
    ∀ dst ∈ l, ∀ now' n'' o,
      (r.step C rl now (.verifyLater M)).1.n.step C rl now' (.fetch S) = (n'', some o) →
      (r.step C rl now (.verifyLater M)).1.step C rl now' (.fetch S dst) =
        ({ (r.step C rl now (.verifyLater M)).1 with n := n'' }, some (.toRelay dst o)) := by
  have hst : r.step C rl now (.verifyLater M) = ({ r with table := r.table.set S (l, none) }, none) := by
    simp only [RNode.step, hv, hr, hns, hS, and_self, ↓reduceIte, hN]
  refine ⟨hst, by rw [hst]; simp [RelayTable.set], fun dst hd now' n'' o ho => ?_⟩
  have ht : (r.step C rl now (.verifyLater M)).1.table S = some (l, none) := by
    rw [hst]; simp [RelayTable.set]
  generalize (r.step C rl now (.verifyLater M)).1 = r1 at ht ho ⊢
  simp only [RNode.step, ht, List.contains_iff_mem, hd, ↓reduceIte, ho]

/-! ## T7/T14: a message to a one-time prekey is retrieved in time -/

/-- T7/T14 (spec "Prekeys": "MUST delete the private key of a one-time
    prekey … no later than two days after the prekey's `not_after`; the two
    days allow for a message sent just before `not_after` to be retrieved
    and for clock differences"; "Retrieving Stored Messages": "A node SHOULD
    retrieve from each of its relays at least once a day"). Let a key hold
    the private key of a one-time prekey `p`. A sender encrypts to `p` at
    time `te` of its clock, with `te < not_after` (step 2 of "Sending a
    Sealed Message"); the message is stored at the relay at time `ts` of the
    node's clock, with `ts ≤ te + d`, where `d ≤ 1 day` bounds how far the
    sender's clock is behind the node's plus the time in transit; the node
    retrieves at `tr` with `ts ≤ tr < ts + 1 day` (it retrieves at least once
    a day). Then, unless the key was retired so long ago that every prekey
    private key of it is due for deletion (`prekeysDue`, 30 days after the
    first Retirement message), the node still holds the private key of `p`
    when it processes the message at `tr`, after its deletions due at `tr`.
    It may have deleted it earlier only by accepting a message encrypted to
    it (step 12). -/
theorem T7_one_time_held_at_retrieval (s : State) (p : Prekey) (hp : p ∈ s.prekeys)
    (hk : p.kind ≠ 1) (te ts tr d : Nat) (hsend : te < p.notAfter) (hclock : ts ≤ te + d)
    (hd : d ≤ oneDay) (hdaily : tr < ts + oneDay) (hdue : s.prekeysDue tr = false) :
    p ∈ (housekeep tr s).prekeys := by
  simp only [housekeep, hdue, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_filter.mpr ⟨hp, ?_⟩
  simp only [hk, ↓reduceIte, decide_eq_true_eq]
  simp only [oneDay, twoDays] at *
  omega

/-- Limit (spec "Retiring One's Own Identity Key": "MUST delete every prekey
    private key of that identity no later than 30 days after it first sent a
    Retirement message for that key"; "Retrieving Stored Messages" restricts
    its once-a-day claim to "a key that is not retired"). The two days of
    grace do not extend that deadline: once it is due, the key holds no prekey private key,
    whatever their `not_after`. A message to a one-time prekey of a retired
    key whose `not_after` is less than two days before that deadline, sent
    by a peer that has not yet learned of the retirement just before
    `not_after` and retrieved a day later, cannot be decrypted. -/
theorem Limit_retired_one_time_lost (now : Nat) (s : State) (o : OwnRet)
    (ho : s.own = some o) (hdue : o.since + thirtyDays ≤ now) :
    (housekeep now s).prekeys = [] := by
  simp [housekeep, State.prekeysDue, ho, hdue]

/-! ## T14: one relay keeps the order of the messages -/

/-- The Sealed Message of an output that the relay stores for (`s`, `N`). -/
def fwdTo (s : Suite) (N : Bytes) : Nat × Suite × Bytes × RelayOutput → Option Bytes
  | (_, s', N', .forward M) => if s' = s ∧ N' = N then some M else none
  | _ => none

theorem relayStep_mail (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (s : Suite) (N : Bytes) :
    List.Sublist ((relayStep C now R M).1.store s N).mail
      ((R.store s N).mail ++ ((relayStep C now R M).2.bind (fwdTo s N)).toList) := by
  simp only [relayStep]
  split
  · simp only [relayPublish]
    split
    · simp
    · rw [update_store]; split
      · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; simp
      · simp
  · simp only [relayAnswer]
    split
    · simp
    · simp only [relayFetch]
      split
      · split
        · split <;> (rw [update_store]; split <;> simp_all)
        · rw [update_store]; split <;> simp_all
      · rw [update_store]; split <;> simp_all
  · simp only [relayRetire]
    split
    · simp
    · split
      · simp
      · rw [update_store]; split
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; split <;> simp
        · simp
  · simp only [relayRetire]
    split
    · simp
    · split
      · simp
      · rw [update_store]; split
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk; split <;> simp
        · simp
  · simp only [relaySealed]
    split
    · simp
    · rw [update_store]
      split
      · rename_i hk
        obtain ⟨rfl, rfl⟩ := hk
        simp [fwdTo]
      · rename_i hk
        simp only [Option.map_some, Option.bind_some, fwdTo]
        split
        · rename_i hk'; exact absurd ⟨hk'.1.symm, hk'.2.symm⟩ hk
        · simp
  · simp

/-- T14 ("the relay sends the Sealed Messages that it stores for that Node
    Identifier, in the order in which it received them"; "A node SHOULD send
    all its messages to `N` through the same relay"). In any run of a relay,
    the Sealed Messages that it stores for (`s`, `N`) are, in order, a
    sublist of those it stored before followed by those it accepted for
    (`s`, `N`) in the run, in the order in which it received them: a relay
    never reorders the messages of one recipient. With `connStep`, which
    sends the stored messages as one batch, and `connPush`, which sends the
    stored messages not yet in a batch, in the stored order, messages sent
    through one relay are retrieved in the order in which they were stored
    (and in the order sent, when they arrive in that order), so the loss of
    `Limit_relays_reorder_loss` does not happen. -/
theorem T14_one_relay_in_order (C : Crypto) (s : Suite) (N : Bytes) :
    ∀ (tr : List (Nat × Bytes)) (R : Relay),
      List.Sublist ((relayRunAll C R tr).1.store s N).mail
        ((R.store s N).mail ++ (relayRunAll C R tr).2.filterMap (fwdTo s N))
  | [], R => by simp [relayRunAll]
  | (now, M) :: rest, R => by
    simp only [relayRunAll, List.filterMap_append]
    have h1 := T14_one_relay_in_order C s N rest (relayStep C now R M).1
    have h2 := relayStep_mail C now R M s N
    have h3 : ((relayStep C now R M).2.toList.filterMap (fwdTo s N)) =
        ((relayStep C now R M).2.bind (fwdTo s N)).toList := by
      cases (relayStep C now R M).2 with
      | none => rfl
      | some x => simp only [Option.toList_some, List.filterMap_cons, List.filterMap_nil,
          Option.bind_some]; cases fwdTo s N x <;> rfl
    rw [h3, ← List.append_assoc]
    exact h1.trans (h2.append_right _)

/-- A batch pushed on a connection keeps the stored order. -/
theorem T14_push_in_order (R : Relay) (c c' : Conn) (msgs : List Bytes) (j k : Nat) (s : Suite)
    (N : Bytes) (hs : c.session = some (s, N)) (h : connPush R c = (c', some (.batch msgs j k))) :
    List.Sublist msgs (R.store s N).mail := by
  simp only [connPush, hs] at h
  split at h
  · cases h
  · simp only [Prod.mk.injEq, Option.some.injEq, ConnOut.batch.injEq] at h
    obtain ⟨-, rfl, -, -⟩ := h
    exact List.filter_sublist

/-! ## T4/T14: delivery through a relay -/

/-- An accepted Sealed Message decodes as a PQSM message, for any party that
    supports its suite. -/
theorem Accepts.decode {C : Crypto} {rl : RateLimit} {now : Nat} {s : State} {M : Bytes}
    {a : Accepted} (hA : Accepts C rl now s M a) :
    decodeMessage (fun _ => true) M = some ⟨a.header, .sealed a.body⟩ ∧ a.header.suite = s.suite := by
  obtain ⟨hwh, hM⟩ := (headerCodec (· == s.suite)).sound _ _ _ hA.hdr
  obtain ⟨hwb, hb⟩ := Codec.decodeFull_sound _ hA.sb
  have hsu : a.header.suite = s.suite := by
    rw [headerCodec_wf] at hwh; simpa using hwh.2.2.1
  have hty := hA.sealed
  refine ⟨?_, hsu⟩
  have hw : WfMessage (fun _ => true) ⟨a.header, .sealed a.body⟩ := by
    simp only [WfMessage, messageCodec, Codec.iso, Codec.seq, Codec.exact]
    refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
    · rw [headerCodec_wf] at hwh ⊢; exact ⟨hwh.1, hwh.2.1, rfl, hwh.2.2.2⟩
    · simp only [hty, bodyCodec, Codec.iso]; rw [hsu]; exact ⟨hwb, trivial⟩
    · simp only [hty, bodyCodec, Codec.iso]; rw [hsu, hb]; exact hA.blen
  have := T1_message_decode_encode _ _ hw
  rw [← this]
  congr 1
  rw [hM]
  simp only [encodeMessage, messageCodec, Codec.iso, Codec.seq, Codec.exact, hty, bodyCodec]
  rw [hsu, hb]
  rfl

theorem retrieveCodec_enc_length (s : Suite) (b : RetrieveBody) (h : (retrieveCodec s).wf b) :
    ((retrieveCodec s).enc b).length = Nik s + 4 + b.relay.host.length + Nsig s := by
  obtain ⟨ik, ⟨tr, po, ho⟩, sg⟩ := b
  simp only [retrieveCodec, relayAddressCodec, Codec.iso, Codec.seq, Codec.bytes, Codec.uint,
    List.length_append, encodeBE_length] at h ⊢
  rw [h.1.1, h.1.2.2]
  omega

/-- The Retrieve of an honest identity key decodes, at a relay that supports
    its suite. -/
theorem retrieveMessage_decode {C : Crypto} (hC : C.Correct) (s : Suite) (r : Bytes)
    (addr : RelayAddress) (hwa : relayAddressCodec.wf addr) (ch : Bytes) (sup : Suite → Bool)
    (hs : sup s = true) :
    decodeMessage sup (retrieveMessage C s (C.sigKeyGen s r).1 (C.sigKeyGen s r).2 addr ch) =
      some ⟨⟨0x01, .retrieve, s, 0x00,
        ((retrieveCodec s).enc (retrieveBody C s (C.sigKeyGen s r).1 (C.sigKeyGen s r).2 addr ch)).length⟩,
        .retrieve (retrieveBody C s (C.sigKeyGen s r).1 (C.sigKeyGen s r).2 addr ch)⟩ := by
  have hwb : (retrieveCodec s).wf (retrieveBody C s (C.sigKeyGen s r).1 (C.sigKeyGen s r).2 addr ch) := by
    simp only [retrieveCodec, retrieveBody, Codec.iso, Codec.seq, Codec.bytes]
    exact ⟨⟨hC.ik_length s r, hwa, hC.sig_length s r _⟩, trivial⟩
  have hl := retrieveCodec_enc_length s _ hwb
  have hhost : addr.host.length < 256 := by
    obtain ⟨tr, po, ho⟩ := addr
    simp only [relayAddressCodec, Codec.iso, Codec.seq, Codec.uint, Codec.bytes] at hwa
    simp only
    have := hwa.1.2.2.1
    have e := hwa.1.2.2.2
    omega
  apply T1_message_decode_encode
  simp only [WfMessage, messageCodec, Codec.iso, Codec.seq, Codec.exact]
  refine ⟨⟨?_, ⟨hwb, rfl⟩, rfl⟩, trivial⟩
  rw [headerCodec_wf]
  refine ⟨rfl, rfl, hs, ?_⟩
  rw [hl]
  simp only [retrieveBody]
  cases s <;> simp [Nik, Nsig, Suite.sizes] <;> omega

/-- T4 over a relay (delivery completeness). An honest sender builds a
    Sealed Message for an honest recipient (`HonestSetup`, as in
    `T4_completeness`) and sends it to a relay that supports the suite, at
    which the recipient published in the last 30 days and is not revoked.
    Then: the relay stores the message unmodified; when the recipient
    retrieves there — a Retrieve signed with its identity key over the
    relay's challenge (sent on this connection less than 60 seconds before
    for its Node Identifier) and over one of the relay's own addresses —
    the relay hands out a batch that contains the message; and the recipient
    accepts it, delivering the sender's Node Identifier, the content type and
    the content. Hypotheses: `Crypto.Correct` only. -/
theorem T4_delivery_through_relay {C : Crypto} (hC : C.Correct) {snd rcv : State} {p : Prekey}
    {ctype : Nat} {content : Bytes} (rand : Bytes) (rl : RateLimit) (now now' : Nat)
    (H : HonestSetup C snd rcv p ctype content)
    (hrate : (rcv.peers (snd.ownId C)).isSome = true ∨ rl rcv now' = false)
    (rk : Bytes) (hsk : rcv.ikSk = (C.sigKeyGen rcv.suite rk).1)
    (hpk : rcv.ikPk = (C.sigKeyGen rcv.suite rk).2)
    (R : Relay) (hsup : R.supported rcv.suite = true)
    (hr : (R.store rcv.suite (rcv.ownId C)).retStatus ≠ some .revoked)
    (hp : (R.store rcv.suite (rcv.ownId C)).publishedRecently now = true)
    (own : List RelayAddress) (addr : RelayAddress) (haddr : addr ∈ own)
    (hwa : relayAddressCodec.wf addr) (c : Conn) (hcl : c.closed = false) (ch : Bytes) (t : Nat)
    (hch : c.chal = some (rcv.suite, rcv.ownId C, ch, t)) (ht : now' < t + challengeWindow)
    (rand' : Bytes) :
    let M := (buildSealed C snd (rcv.ownId C) p.kind p.prekeyId p.pk ctype content rand).2
    (relayStep C now R M).2 = some (now, rcv.suite, rcv.ownId C, .forward M) ∧
    ∃ c' msgs, connStep C own .stream now' rand' (relayStep C now R M).1 c
        (retrieveMessage C rcv.suite rcv.ikSk rcv.ikPk addr ch) =
        ((relayStep C now R M).1, c', some (.batch msgs 0 msgs.length)) ∧ M ∈ msgs ∧
      ∃ rcv', receive C rl now' rcv M = some (rcv', .delivered ⟨snd.ownId C, ctype, content⟩) := by
  intro M
  have hdet := T4_completeness_detailed C hC rand rl now' H hrate
  obtain ⟨hA, -⟩ := receive_iff.mp hdet
  obtain ⟨hdec, hsu⟩ := Accepts.decode hA
  have hb := hA.rcv
  generalize (honestAccepted C snd rcv p ctype content rand).header = hdr at hdec hsu
  generalize (honestAccepted C snd rcv p ctype content rand).body = body at hdec hb
  have hdecR : decodeMessage R.supported M = some ⟨hdr, .sealed body⟩ :=
    (decodeMessage_iff _ _ _).mpr ⟨hdec, by rw [hsu]; exact hsup⟩
  obtain ⟨h1, h2⟩ := T12_relay_forwards C now R M _ _ hdecR (by rw [hsu, hb]; exact hr)
    (by rw [hsu, hb]; exact hp)
  rw [hsu, hb] at h1 h2
  refine ⟨h1, ?_⟩
  have hstep : (relayStep C now R M).1 = (relaySealed now R hdr.suite body.receiver M).1 := by
    simp only [relayStep, hdecR]
  have hr1 : ((relayStep C now R M).1.store rcv.suite (rcv.ownId C)).retStatus ≠ some .revoked := by
    rw [hstep, (relaySealed_entry (now := now) R hdr.suite body.receiver M rcv.suite
      (rcv.ownId C)).1]
    exact hr
  have hsup1 : (relayStep C now R M).1.supported rcv.suite = true := by
    rw [relayStep_supported]; exact hsup
  have hdec2 := retrieveMessage_decode hC rcv.suite rk addr hwa ch _ hsup1
  rw [← hsk, ← hpk] at hdec2
  have hok : retrieveOk C own now' (relayStep C now R M).1 rcv.suite
      (retrieveBody C rcv.suite rcv.ikSk rcv.ikPk addr ch) c.chal = true := by
    rw [retrieveOk_iff]
    refine ⟨rcv.ownId C, ch, t, hch, ht, rfl, haddr, hr1, ?_⟩
    simp only [retrieveBody, State.ownId]
    rw [hsk, hpk]
    exact hC.verify_sign _ _ _
  refine ⟨Conn.mk none (some (rcv.suite, nodeId C rcv.suite rcv.ikPk))
      [(0, ((relayStep C now R M).1.store rcv.suite (nodeId C rcv.suite rcv.ikPk)).mail)]
      ((relayStep C now R M).1.store rcv.suite (nodeId C rcv.suite rcv.ikPk)).mail 1
      c.closed,
    ((relayStep C now R M).1.store rcv.suite (nodeId C rcv.suite rcv.ikPk)).mail, ?_, ?_, ?_⟩
  · simp only [connStep, hcl, hdec2, Transport.unverified, Bool.false_eq_true, ↓reduceIte, hok]
    rfl
  · show M ∈ ((relayStep C now R M).1.store rcv.suite (nodeId C rcv.suite rcv.ikPk)).mail
    rw [show nodeId C rcv.suite rcv.ikPk = rcv.ownId C from rfl, h2]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact T4_completeness C hC rand rl now' H hrate

end Pqsm
