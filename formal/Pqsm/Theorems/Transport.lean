/-
  T13: transport (spec "Transport"). Stream framing splits back uniquely; a
  datagram carries exactly one message; a relay rejects a Fetch received over
  a datagram transport that does not verify source addresses, and a Fetch is
  the only message that a relay answers. No cryptographic hypothesis.
-/
import Pqsm.Transport
import Pqsm.Theorems.RelayRetirement

namespace Pqsm

/-! ## Stream framing -/

theorem frame_eq (M : Bytes) : frameCodec.enc M = u32 M.length ++ M := rfl

theorem frame_length (M : Bytes) : (frameCodec.enc M).length = 4 + M.length := by
  rw [frame_eq]; simp [u32]

theorem frameCodec_wf (M : Bytes) : frameCodec.wf M ↔ M.length < 256 ^ 4 :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, rfl⟩, rfl⟩⟩

/-- T13 (stream, one message). A reader that sees a framed message followed by
    anything splits off exactly that message and keeps the rest. -/
theorem T13_frame_split (M r : Bytes) (h : M.length < 256 ^ 4) :
    frameCodec.dec (frameCodec.enc M ++ r) = some (M, r) :=
  frameCodec.roundtrip M r ((frameCodec_wf M).mpr h)

/-- T13 (stream, one message, converse). Whatever a reader splits off is a
    message of less than 2^32 = 256^4 bytes whose frame is the prefix that was read. -/
theorem T13_frame_sound (b M r : Bytes) (h : frameCodec.dec b = some (M, r)) :
    M.length < 256 ^ 4 ∧ b = frameCodec.enc M ++ r := by
  obtain ⟨hw, he⟩ := frameCodec.sound b M r h
  exact ⟨(frameCodec_wf M).mp hw, he⟩

theorem encodeStream_length_ge : ∀ Ms : List Bytes, Ms.length ≤ (encodeStream Ms).length
  | [] => Nat.le_refl _
  | M :: Ms => by
    have := encodeStream_length_ge Ms
    simp only [encodeStream, List.length_append, frame_length, List.length_cons]
    omega

theorem unframe_cons (fuel : Nat) (M r : Bytes) (h : M.length < 256 ^ 4) :
    unframe (fuel + 1) (frameCodec.enc M ++ r) = (unframe fuel r).map (M :: ·) := by
  have hne : frameCodec.enc M ++ r ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_append, frame_length] at this
    simp at this
  rw [unframe]
  simp only [hne, ↓reduceIte, T13_frame_split M r h]

theorem unframe_encodeStream : ∀ (Ms : List Bytes) (fuel : Nat), Ms.length ≤ fuel →
    (∀ M ∈ Ms, M.length < 256 ^ 4) → unframe fuel (encodeStream Ms) = some Ms
  | [], fuel, _, _ => by cases fuel <;> simp [unframe, encodeStream]
  | M :: Ms, 0, h, _ => by simp at h
  | M :: Ms, fuel + 1, h, hl => by
    rw [encodeStream, unframe_cons fuel M _ (hl M (List.mem_cons_self ..)),
      unframe_encodeStream Ms fuel (by simpa using h)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    rfl

/-- T13 (stream framing, round trip). A concatenation of framed messages, each
    of less than 2^32 = 256^4 bytes, splits back into the same messages. -/
theorem T13_stream_roundtrip (Ms : List Bytes) (h : ∀ M ∈ Ms, M.length < 256 ^ 4) :
    decodeStream (encodeStream Ms) = some Ms :=
  unframe_encodeStream Ms _ (encodeStream_length_ge Ms) h

theorem unframe_sound : ∀ (fuel : Nat) (b : Bytes) (Ms : List Bytes),
    unframe fuel b = some Ms → encodeStream Ms = b ∧ ∀ M ∈ Ms, M.length < 256 ^ 4
  | 0, b, Ms, h => by
    simp only [unframe] at h
    split at h
    · cases h; subst b; exact ⟨rfl, by simp⟩
    · cases h
  | fuel + 1, b, Ms, h => by
    simp only [unframe] at h
    split at h
    · cases h; subst b; exact ⟨rfl, by simp⟩
    · split at h
      · rename_i M r hd
        cases hu : unframe fuel r with
        | none => rw [hu] at h; cases h
        | some Ms' =>
          rw [hu] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨e, hl⟩ := unframe_sound fuel r Ms' hu
          obtain ⟨hM, hb⟩ := T13_frame_sound b M r hd
          refine ⟨by rw [hb, ← e]; rfl, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hM
          · exact hl x hx
      · cases h

/-- T13 (stream framing, uniqueness). Whatever a byte string splits into, it is
    exactly the concatenation of the frames of those messages: the split is the
    only one, nothing is skipped and nothing is left over. -/
theorem T13_stream_sound (b : Bytes) (Ms : List Bytes) (h : decodeStream b = some Ms) :
    encodeStream Ms = b ∧ ∀ M ∈ Ms, M.length < 256 ^ 4 :=
  unframe_sound _ b Ms h

/-- T13 (stream framing, injectivity). Two sequences of messages (each of less
    than 2^32 bytes) that give the same bytes on the stream are the same
    sequence. -/
theorem T13_stream_injective (Ms Ms' : List Bytes) (h : ∀ M ∈ Ms, M.length < 256 ^ 4)
    (h' : ∀ M ∈ Ms', M.length < 256 ^ 4) (e : encodeStream Ms = encodeStream Ms') : Ms = Ms' := by
  have a := T13_stream_roundtrip Ms h
  rw [e, T13_stream_roundtrip Ms' h'] at a
  exact (Option.some.inj a).symm

/-- T13 (stream then message parsing). Every PQSM message that is accepted with
    a `body_length` below 2^32 - 8 can be framed, and a stream of such messages
    splits back into them. (`body_length` is a `uint32`, so only a message
    whose `body_length` is at least 2^32 - 8 cannot be framed; the spec
    requires accepting only up to 65535.) -/
theorem T13_message_frames (sup : Suite → Bool) (M : Bytes) (m : PqsmMessage)
    (h : decodeMessage sup M = some m) (hl : m.header.bodyLength < 256 ^ 4 - 8) (r : Bytes) :
    frameCodec.dec (frameCodec.enc M ++ r) = some (M, r) := by
  have := (T1_header_checks sup M m h).2.2.2
  exact T13_frame_split M r (by omega)

/-! ## Datagrams -/

/-- T13 (datagram). A datagram that is accepted is exactly the encoding of one
    message: no framing, no trailing bytes. -/
theorem T13_datagram_exact (sup : Suite → Bool) (D : Bytes) (m : PqsmMessage)
    (h : decodeDatagram sup D = some m) : encodeMessage m = D :=
  (T1_message_encode_decode sup D m h).2

/-- T13 (datagram, exactly one message). A datagram that starts with a complete
    PQSM message and is accepted contains nothing else: two messages in one
    datagram are rejected. -/
theorem T13_datagram_one_message (sup sup' : Suite → Bool) (M1 M2 : Bytes) (m m1 : PqsmMessage)
    (h : decodeDatagram sup (M1 ++ M2) = some m) (h1 : decodeMessage sup' M1 = some m1) :
    M2 = [] := by
  obtain ⟨body, hd, hbl, -⟩ := decodeMessage_header (sup' := fun _ => true) h rfl
  obtain ⟨body1, hd1, hbl1, -⟩ := decodeMessage_header (sup' := fun _ => true) h1 rfl
  obtain ⟨w1, e1⟩ := (headerCodec fun _ => true).sound _ _ _ hd1
  have hd1' := (headerCodec fun _ => true).roundtrip m1.header (body1 ++ M2) w1
  rw [← List.append_assoc, ← e1, hd] at hd1'
  simp only [Option.some.injEq, Prod.mk.injEq] at hd1'
  obtain ⟨hh, hb⟩ := hd1'
  have : body.length = body1.length + M2.length := by rw [hb]; simp
  rw [hbl, hh, ← hbl1] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- "a message that does not fit in one datagram MUST be sent over a stream
    transport". -/
theorem T13_large_message_stream (maxDatagram : Nat) (verified : Bool) (M : Bytes)
    (h : maxDatagram < M.length) : sendVia maxDatagram verified M = .stream := by
  simp [sendVia, Nat.not_le.mpr h]

/-- The sizes quoted in "Transport": a Fetch is 40 bytes. -/
theorem T13_fetch_size (sup : Suite → Bool) (M : Bytes) (h : OuterHeader) (f : FetchBody)
    (hd : decodeMessage sup M = some ⟨h, .fetch f⟩) : M.length = 40 := by
  have := (T1_header_checks sup M _ hd).2.2.2
  have := T1_fetch_body_length sup M h f hd
  simp only at *; omega

/-- The sizes quoted in "Transport": a Bundle is between 1334 and 11197 bytes. -/
theorem T13_bundle_size (sup : Suite → Bool) (M : Bytes) (h : OuterHeader) (bb : BundleBody)
    (hd : decodeMessage sup M = some ⟨h, .bundle bb⟩) : 1334 ≤ M.length ∧ M.length ≤ 11197 := by
  have h1 := (T1_header_checks sup M _ hd).2.2.2
  obtain ⟨h2, h3⟩ := T1_bundle_body_length sup M h bb hd
  simp only at h1
  rw [h1, h3]
  have hc : bb.hasOneTimePrekey = 0 ∨ bb.hasOneTimePrekey = 1 := by omega
  cases hs : h.suite <;> rcases hc with hc | hc <;> simp [hc, Nik, Npk, Nsig, Suite.sizes]

/-- The sizes quoted in "Transport" and in "Motivation": a Sealed Message is
    at least 1322 bytes for suite 0x01 and 6583 bytes for suite 0x02
    (`8 + 37 + Nenc + Nt + 45 + Nik + Nsig`). -/
theorem T13_sealed_size (sup : Suite → Bool) (M : Bytes) (h : OuterHeader) (sb : SealedBody)
    (hd : decodeMessage sup M = some ⟨h, .sealed sb⟩) :
    (h.suite = .s01 → 1322 ≤ M.length) ∧ (h.suite = .s02 → 6583 ≤ M.length) := by
  have h1 := (T1_header_checks sup M _ hd).2.2.2
  have h2 := (T1_sealed_body_length sup M h sb hd).1
  simp only at h1
  constructor <;> intro hs <;>
    simp [hs, minSealedBodyLength, Nik, Nsig, Nenc, Nt, Suite.sizes] at h2 <;> omega

/-- The sizes of the Retirement messages: a Revocation is at most 5365 bytes;
    a Rotation is `8 + Nik + 33 + Nsig` bytes plus the length of `successor`. -/
theorem T13_retirement_message_size (sup : Suite → Bool) (M : Bytes) (h : OuterHeader) :
    (∀ rb, decodeMessage sup M = some ⟨h, .revocation rb⟩ → M.length ≤ 5365) ∧
    (∀ rb, decodeMessage sup M = some ⟨h, .rotation rb⟩ →
      M.length = 8 + Nik h.suite + 33 + Nsig h.suite + rb.successor.length) := by
  constructor
  · intro rb hd
    have l := (T1_header_checks sup M _ hd).2.2.2
    have b := (T1_revocation_body_length sup M h rb hd).1
    simp only at l
    cases hs : h.suite <;> simp [hs, Nik, Nsig, Suite.sizes] at b <;> omega
  · intro rb hd
    have l := (T1_header_checks sup M _ hd).2.2.2
    obtain ⟨b1, -, -, -, -, b2⟩ := T1_rotation_body_length sup M h rb hd
    simp only at l
    omega

/-- T13 (condition 2 of the validity of a Rotation bounds its size; spec "The
    limit of 16384 bytes bounds the size of a Rotation for a receiver that does
    not support `new_suite`"). A valid Retirement message is at most 21782
    bytes (8 + 1984 + 33 + 3373 + 16384), for every receiver, whichever suites
    it supports and whatever `new_suite` is. -/
theorem T13_valid_retirement_size {C : Crypto} {sup : Suite → Bool} {X : Suite} {M N : Bytes}
    {c : RetClaim} (hp : parseRetirement C sup X M = some (N, c)) : M.length ≤ 21782 := by
  obtain ⟨msg, hd, -, hc⟩ := parseRetirement_some.mp hp
  obtain ⟨hdr, body⟩ := msg
  rcases retClaim_some hc with ⟨b, hb, -⟩ | ⟨b, hb, hv, -⟩
  · simp only at hb
    subst hb
    have := (T13_retirement_message_size sup M hdr).1 b hd
    omega
  · simp only at hb
    subst hb
    simp only [validRotation, Bool.and_eq_true, maxSuccessor] at hv
    have e := (T13_retirement_message_size sup M hdr).2 b hd
    have hle : b.successor.length ≤ 16384 := of_decide_eq_true hv.1.2
    cases hs : hdr.suite <;> simp [hs, Nik, Nsig, Suite.sizes] at e <;> omega

/-- T13 (spec "Transport": "its answer is a Bundle of 1334 to 11197 bytes or
    Retirement messages of up to 43564 bytes"). The Retirement messages that a
    relay stores for a retired Node Identifier, which are its answer to a
    Fetch, have at most 43564 bytes in total (two Rotations of 21782 bytes),
    not counting the length prefix of a stream transport. -/
theorem T13_retirement_answer_size {C : Crypto} {sup : Suite → Bool} {X : Suite} {N : Bytes}
    {st : RetStatus} {msgs : List Bytes} (hE : Evidence C sup X N (some st) msgs) :
    (msgs.map List.length).sum ≤ 43564 := by
  cases st with
  | rotated ns nn hh =>
    obtain ⟨M, rfl, hp⟩ := hE
    have := T13_valid_retirement_size hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | revoked =>
    rcases hE with ⟨M, rfl, hp⟩ | ⟨M1, M2, ns, nn, hh, ns', nn', hh', rfl, hp1, hp2, -⟩
    · have := T13_valid_retirement_size hp
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have h1 := T13_valid_retirement_size hp1
      have h2 := T13_valid_retirement_size hp2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

/-- The bound 43564 is reached: a Rotation of suite 0x02 with a `successor` of
    16384 bytes has 21782 bytes, and two of them 43564. The registered suites
    satisfy "The sum `Nik + Nsig` of a suite MUST NOT exceed 16384" (96 and
    5357), so the `successor` of every suite fits condition 2. -/
theorem T13_retirement_numbers :
    8 + Nik .s02 + 33 + Nsig .s02 + maxSuccessor = 21782 ∧ 2 * 21782 = 43564 ∧
    Nik .s01 + Nsig .s01 = 96 ∧ Nik .s02 + Nsig .s02 = 5357 ∧
    ∀ S, Nik S + Nsig S ≤ maxSuccessor := by
  refine ⟨by decide, by decide, by decide, by decide, fun S => by cases S <;> decide⟩

/-- Every valid Retirement message is one that implementations MUST accept
    ("Implementations MUST accept messages with a `body_length` up to 65535
    bytes"): the `body_length` of a Rotation with a `successor` of 16384 bytes
    is at most 65535, and so is the `body_length` of a Sealed Message that
    carries such a Rotation in a Retirement Notice
    (`37 + Nenc + (45 + Nik + content_length + Nsig) + Nt`; 28357 for suite
    0x02). -/
theorem T13_retirement_within_accepted_size :
    (∀ S, Nik S + 33 + Nsig S + maxSuccessor ≤ 65535) ∧
    (∀ S, 37 + Nenc S + (45 + Nik S + (8 + Nik S + 33 + Nsig S + maxSuccessor) + Nsig S) + Nt S
      ≤ 65535) ∧
    37 + Nenc .s02 + (45 + Nik .s02 + 21782 + Nsig .s02) + Nt .s02 = 28357 := by
  refine ⟨fun S => by cases S <;> decide, fun S => by cases S <;> decide, by decide⟩

/-- A Rotation whose successor is verified by some receiver has a `successor`
    of the size of a Successor structure, and is at most 10755 bytes
    (8 + 1984 + 33 + 3373 + 1984 + 3373). -/
theorem T13_verified_rotation_size {C : Crypto} {sup sup' : Suite → Bool} {X : Suite}
    {M : Bytes} {h : OuterHeader} {rb : RotationBody}
    (hd : decodeMessage sup M = some ⟨h, .rotation rb⟩)
    (hv : successorVerified C sup' X rb = true) : M.length ≤ 10755 := by
  obtain ⟨S, sc, -, -, hsc, -⟩ := successorVerified_some hv
  have e := (T13_retirement_message_size sup M h).2 rb hd
  have hl := ((T1_successor S sc rb.successor).2 hsc).2.2.2
  cases hs : h.suite <;> cases S <;> simp [hs, Nik, Nsig, Suite.sizes] at e hl <;> omega

/-! ## The relay rule of "Transport" -/

theorem isFetch_iff (sup : Suite → Bool) (M : Bytes) :
    isFetch sup M = true ↔ ∃ h f, decodeMessage sup M = some ⟨h, .fetch f⟩ := by
  unfold isFetch
  split
  · rename_i h f hd; exact ⟨fun _ => ⟨h, f, hd⟩, fun _ => rfl⟩
  · rename_i hn
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨h, f, hd⟩
    exact absurd hd (hn h f)

/-- T13 (relay; spec "A relay MUST reject a Fetch that it receives over a
    datagram transport that does not verify source addresses"). Such a Fetch is
    not answered and changes nothing in the relay: no Bundle, no Retirement
    messages, and no one-time prekey is consumed. -/
theorem T13_unverified_fetch_rejected (C : Crypto) (now : Nat) (R : Relay) (M : Bytes)
    (h : OuterHeader) (f : FetchBody) (hd : decodeMessage R.supported M = some ⟨h, .fetch f⟩) :
    relayRecv C (.datagram false) now R M = (R, none) := by
  have : isFetch R.supported M = true := (isFetch_iff _ _).mpr ⟨h, f, hd⟩
  simp [relayRecv, Transport.unverified, this]

/-- T13 (relay; spec "the other messages can be sent in datagrams"). A message
    that is not a Fetch is processed in the same way over every transport, and
    so is every message over a stream or over a datagram transport that
    verifies source addresses. -/
theorem T13_other_messages_any_transport (C : Crypto) (via : Transport) (now : Nat) (R : Relay)
    (M : Bytes) (h : via.unverified = false ∨ isFetch R.supported M = false) :
    relayRecv C via now R M = relayStep C now R M := by
  rcases h with h | h <;> simp [relayRecv, h]

/-- An output that is not a forwarded Sealed Message: an answer, sent back to
    where the message came from. -/
def RelayOutput.isAnswer : RelayOutput → Bool
  | .forward _ => false
  | _ => true

theorem relayStep_answer (C : Crypto) (now : Nat) (R : Relay) (M : Bytes) (t : Nat) (s : Suite)
    (n : Bytes) (o : RelayOutput) (ho : (relayStep C now R M).2 = some (t, s, n, o))
    (ha : o.isAnswer = true) :
    t = now ∧ ∃ h f, decodeMessage R.supported M = some ⟨h, .fetch f⟩ ∧ h.suite = s ∧
      f.nodeId = n := by
  simp only [relayStep] at ho
  split at ho
  · cases ho
  · rename_i h f hd
    cases hr : (relayAnswer now R h.suite f.nodeId).2 with
    | none => rw [hr] at ho; cases ho
    | some b =>
      rw [hr] at ho
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      exact ⟨rfl, h, f, hd, rfl, rfl⟩
  · cases ho
  · cases ho
  · rename_i h sb _
    unfold relaySealed at ho
    simp only at ho
    split at ho
    · cases ho
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨-, -, -, rfl⟩ := ho
      cases ha
  · cases ho

/-- T13 (relay; spec "A Fetch is the only PQSM message that is answered").
    Whatever a relay sends back (a Bundle or Retirement messages) is the answer
    to a Fetch for that suite and Node Identifier, received at that time over a
    stream or over a datagram transport that verifies source addresses. The
    only other thing a relay sends is a Sealed Message that it forwards
    (`T12_relay_forward_sound`). -/
theorem T13_only_fetch_answered (C : Crypto) (via : Transport) (now : Nat) (R : Relay) (M : Bytes)
    (t : Nat) (s : Suite) (n : Bytes) (o : RelayOutput)
    (ho : (relayRecv C via now R M).2 = some (t, s, n, o)) (ha : o.isAnswer = true) :
    via.unverified = false ∧ t = now ∧
    ∃ h f, decodeMessage R.supported M = some ⟨h, .fetch f⟩ ∧ h.suite = s ∧ f.nodeId = n := by
  unfold relayRecv at ho
  split at ho
  · cases ho
  · rename_i hc
    obtain ⟨h1, h, f, hd, h2, h3⟩ := relayStep_answer C now R M t s n o ho ha
    refine ⟨?_, h1, h, f, hd, h2, h3⟩
    cases hu : via.unverified with
    | false => rfl
    | true =>
      exact absurd (by simp [hu, (isFetch_iff _ _).mpr ⟨h, f, hd⟩]) hc

theorem relayRecv_supported (C : Crypto) (via : Transport) (now : Nat) (R : Relay) (M : Bytes) :
    (relayRecv C via now R M).1.supported = R.supported := by
  unfold relayRecv; split
  · rfl
  · exact relayStep_supported C now R M

/-- The events of a run without the Fetches received over a datagram transport
    that does not verify source addresses. -/
def dropUnverifiedFetches (sup : Suite → Bool) (evs : List RelayEvent) : List RelayEvent :=
  evs.filter fun
    | .msg via _ M => !(via.unverified && isFetch sup M)
    | .forget _ _ => true

/-- T13 (relay, over a run). In any run of a relay (messages over any
    transports, and forgetting), the Fetches received over a datagram transport
    that does not verify source addresses have no effect at all: the final
    state and everything the relay sends are the same as in the run without
    them. In particular none is answered and none consumes a one-time prekey. -/
theorem T13_run_unverified_fetches_ignored (C : Crypto) : ∀ (evs : List RelayEvent) (R : Relay),
    relayRunE C R evs = relayRunE C R (dropUnverifiedFetches R.supported evs)
  | [], _ => rfl
  | .forget now sel :: evs, R => by
    have ih := T13_run_unverified_fetches_ignored C evs (relayForget now sel R)
    simp only [dropUnverifiedFetches, List.filter_cons, ↓reduceIte, relayRunE] at ih ⊢
    exact ih
  | .msg via now M :: evs, R => by
    have ih := T13_run_unverified_fetches_ignored C evs (relayRecv C via now R M).1
    rw [relayRecv_supported] at ih
    simp only [dropUnverifiedFetches, List.filter_cons] at ih ⊢
    by_cases hc : (via.unverified && isFetch R.supported M) = true
    · have hr : relayRecv C via now R M = (R, none) := by simp [relayRecv, hc]
      rw [hr] at ih
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, relayRunE, hr,
        Option.toList_none, List.nil_append]
      exact ih
    · simp only [hc, Bool.not_false, ↓reduceIte, relayRunE]
      rw [ih]

/-- T13 (relay, over a run). In any run, everything the relay sends back is the
    answer to a Fetch event of the run that was not received over a datagram
    transport that does not verify source addresses. -/
theorem T13_run_only_fetch_answered (C : Crypto) : ∀ (evs : List RelayEvent) (R : Relay),
    ∀ x ∈ (relayRunE C R evs).2, x.2.2.2.isAnswer = true →
      ∃ via M, RelayEvent.msg via x.1 M ∈ evs ∧ via.unverified = false ∧
        ∃ h f, decodeMessage R.supported M = some ⟨h, .fetch f⟩ ∧ h.suite = x.2.1 ∧
          f.nodeId = x.2.2.1
  | [], _, x, hx, _ => by simp [relayRunE] at hx
  | .forget now sel :: evs, R, x, hx, ha => by
    simp only [relayRunE] at hx
    obtain ⟨via, M, hm, hr⟩ := T13_run_only_fetch_answered C evs (relayForget now sel R) x hx ha
    exact ⟨via, M, List.mem_cons_of_mem _ hm, hr⟩
  | .msg via now M :: evs, R, x, hx, ha => by
    simp only [relayRunE, List.mem_append, Option.mem_toList] at hx
    rcases hx with hx | hx
    · obtain ⟨t, s, n, o⟩ := x
      obtain ⟨h1, rfl, h2⟩ := T13_only_fetch_answered C via now R M t s n o hx ha
      exact ⟨via, M, List.mem_cons_self .., h1, h2⟩
    · obtain ⟨via', M', hm, hu, hr⟩ :=
        T13_run_only_fetch_answered C evs (relayRecv C via now R M).1 x hx ha
      rw [relayRecv_supported] at hr
      exact ⟨via', M', List.mem_cons_of_mem _ hm, hu, hr⟩

end Pqsm
