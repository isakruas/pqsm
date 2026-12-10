/-
  T11: message exchanges (spec "Message Exchanges"), as theorems about the
  response function `respond` of `Pqsm/Owner.lean`.
-/
import Pqsm.Theorems.Owner

namespace Pqsm

variable {C : Crypto} {rl : RateLimit}

/-- T11 (spec "MUST NOT send any response to a rejected message"). -/
theorem T11_no_answer_to_rejected (C : Crypto) (app : App) (M : Bytes) :
    respond C app M none = none := rfl

/-- T11. A Bundle and a Retirement message (type 0x05 or 0x06) are not
    answered. -/
theorem T11_no_answer_to_bundle_or_retirement (C : Crypto) (app : App) (M N : Bytes)
    (b : BundleBody) (st : RetStatus) :
    respond C app M (some (.bundle N b)) = none ∧
    respond C app M (some (.retirement N st)) = none := ⟨rfl, rfl⟩

/-- T11 (spec "Nodes MUST NOT acknowledge an Acknowledgment or a Retirement
    Notice"). An accepted Acknowledgment or Retirement Notice gets no answer of
    any kind. -/
theorem T11_no_answer_to_ack_or_notice (C : Crypto) (app : App) (M : Bytes) (a : Accepted)
    (h : a.inner.contentType = 2 ∨ a.inner.contentType = 4) :
    respond C app M (some (.sealed a)) = none := by
  rcases h with h | h <;> simp [respond, h]

/-- T11 (spec "A node SHOULD answer a Data Request with a Data message whose
    `data_id` is the requested identifier, or with an Acknowledgment with
    status Not Found"). An accepted Data Request is always answered, to its
    sender: with a Data message whose content starts with the requested
    identifier, or with an Acknowledgment whose `acked_sequence` is the
    `sequence` of the request, whose `message_hash` is the SHA-256 of the
    received Sealed Message, and whose status is Not Found (0x02). -/
theorem T11_request_answered (C : Crypto) (app : App) (M : Bytes) (a : Accepted)
    (h : a.inner.contentType = 3) :
    (∃ payload, app.lookup a.inner.content = some payload ∧
      respond C app M (some (.sealed a))
        = some (a.inner.sender, 1, a.inner.content ++ payload)) ∨
    (app.lookup a.inner.content = none ∧
      respond C app M (some (.sealed a))
        = some (a.inner.sender, 2, ackContent a.inner.sequence (C.sha256 M) 2)) := by
  cases hl : app.lookup a.inner.content with
  | some payload => exact Or.inl ⟨payload, rfl, by simp [respond, h, hl]⟩
  | none => exact Or.inr ⟨rfl, by simp [respond, h, hl]⟩

/-- T11 (spec "A node MAY answer an accepted Data message with an
    Acknowledgment"). An accepted Data message gets no answer, or an
    Acknowledgment to its sender whose `acked_sequence` and `message_hash` are
    those of the answered message and whose status is Success (0x00) or
    Processing Error (0x01). -/
theorem T11_data_answer (C : Crypto) (app : App) (M : Bytes) (a : Accepted)
    (h : a.inner.contentType = 1) :
    respond C app M (some (.sealed a)) = none ∨
    ∃ st, st ≤ 1 ∧ respond C app M (some (.sealed a))
      = some (a.inner.sender, 2, ackContent a.inner.sequence (C.sha256 M) st) := by
  cases hk : app.ack a.inner.content with
  | none => exact Or.inl (by simp [respond, h, hk])
  | some ok =>
    refine Or.inr ⟨if ok then 0 else 1, by split <;> omega, ?_⟩
    simp [respond, h, hk]

/-- T11 (every answer). Whatever a node answers, it answers to the `sender` of
    an accepted Inner Message, which is a Data Request (answered with Data
    starting with the requested identifier, or with Not Found) or a Data
    message (answered with an Acknowledgment, Success or Processing Error); the
    Acknowledgment names the `sequence` of the answered message and the SHA-256
    of the Sealed Message that carried it. -/
theorem T11_answer_sound (C : Crypto) (app : App) (M : Bytes) (o : Option Event) (N : Bytes)
    (ct : Nat) (c : Bytes) (h : respond C app M o = some (N, ct, c)) :
    ∃ a, o = some (.sealed a) ∧ N = a.inner.sender ∧
      ((a.inner.contentType = 3 ∧
          ((ct = 1 ∧ ∃ payload, c = a.inner.content ++ payload) ∨
           (ct = 2 ∧ c = ackContent a.inner.sequence (C.sha256 M) 2))) ∨
       (a.inner.contentType = 1 ∧ ct = 2 ∧
          ∃ st, st ≤ 1 ∧ c = ackContent a.inner.sequence (C.sha256 M) st)) := by
  cases o with
  | none => cases h
  | some e =>
    cases e with
    | bundle N' b => cases h
    | retirement N' st => cases h
    | sealed a =>
      refine ⟨a, rfl, ?_⟩
      by_cases h3 : a.inner.contentType = 3
      · rcases T11_request_answered C app M a h3 with ⟨p, -, hr⟩ | ⟨-, hr⟩
        · rw [hr] at h; cases h
          exact ⟨rfl, Or.inl ⟨h3, Or.inl ⟨rfl, p, rfl⟩⟩⟩
        · rw [hr] at h; cases h
          exact ⟨rfl, Or.inl ⟨h3, Or.inr ⟨rfl, rfl⟩⟩⟩
      · by_cases h1 : a.inner.contentType = 1
        · rcases T11_data_answer C app M a h1 with hr | ⟨st, hst, hr⟩
          · rw [hr] at h; cases h
          · rw [hr] at h; cases h
            exact ⟨rfl, Or.inr ⟨h1, rfl, st, hst, rfl⟩⟩
        · simp [respond, h3, h1] at h

/-- What step 7 guarantees about an accepted Inner Message. -/
theorem parseInner_some {s : Suite} {pt : Bytes} {m : InnerMessage}
    (h : parseInner s pt = some m) :
    contentLengthOk m.contentType m.contentLength = true ∧ m.sequence < 256 ^ 8 ∧
    m.content.length = m.contentLength := by
  unfold parseInner at h
  simp only [bind, Option.bind_eq_some_iff, check_eq_some, pure, Option.some.injEq] at h
  obtain ⟨_, -, r, hr, _, -, _, -, _, h3, _, -, he⟩ := h
  subst he
  obtain ⟨hw, -⟩ := (innerFieldsCodec s).sound _ _ _ hr
  simp only [innerFieldsCodec, Codec.iso, Codec.seq, Codec.uint, Codec.bytes] at hw
  exact ⟨h3, hw.1.2.2.2.1, hw.1.2.2.2.2.2.1⟩

/-- T11 (the answers are well-formed contents). For a message that the node
    accepted: the Data answer to a Data Request parses as a Data content whose
    `data_id` is the requested identifier, and every Acknowledgment parses as
    an Acknowledgment content with the `acked_sequence`, `message_hash` and
    status stated above. Uses `Crypto.Correct` for the size of SHA-256 only. -/
theorem T11_answer_wellformed (hC : C.Correct) {now : Nat} {s s' : State} {M : Bytes}
    {a : Accepted} (h : receiveDetailed C rl now s M = some (s', .sealed a)) :
    (a.inner.contentType = 3 → ∀ payload : Bytes,
      decodeContent 1 (a.inner.content ++ payload) = some (.data a.inner.content payload)) ∧
    (∀ st, st ≤ 2 →
      decodeContent 2 (ackContent a.inner.sequence (C.sha256 M) st)
        = some (.ack a.inner.sequence (C.sha256 M) st)) := by
  obtain ⟨hA, -⟩ := receive_iff.mp (receiveDetailed_sealed_iff.mp h)
  obtain ⟨hcl, hsq, hlen⟩ := parseInner_some hA.inner
  constructor
  · intro h3 payload
    rw [h3] at hcl
    have h32 : a.inner.content.length = 32 := by
      rw [hlen]; simpa [contentLengthOk] using hcl
    have hl : (a.inner.content ++ payload).length = 32 + payload.length := by simp [h32]
    unfold decodeContent
    rw [hl]
    unfold contentCodec
    split
    · exact Codec.decodeFull_enc _ (Content.data a.inner.content payload)
        ⟨⟨h32, by show payload.length = 32 + payload.length - 32; omega⟩, rfl⟩
    · rename_i hn
      exact absurd ⟨rfl, Nat.le_add_right _ _⟩ hn
  · intro st hst
    have hl : (ackContent a.inner.sequence (C.sha256 M) st).length = 41 := by
      simp [ackContent, u64, u8, hC.sha256_length]
    unfold decodeContent
    rw [hl]
    unfold contentCodec
    split
    · rename_i hp
      exact absurd hp.1 (by decide)
    · split
      · exact Codec.decodeFull_enc _ (Content.ack a.inner.sequence (C.sha256 M) st)
          ⟨⟨hsq, hC.sha256_length _, by show st < 256 ^ 1; omega⟩, rfl⟩
      · rename_i hn
        exact absurd ⟨rfl, rfl⟩ hn

end Pqsm
