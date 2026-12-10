/-
  A small verified codec library. Every codec carries a well-formedness
  predicate and two proofs:
  * `roundtrip`: decoding the encoding of a well-formed value (followed by any
    suffix) returns that value and the suffix;
  * `sound`: anything the decoder returns is well-formed and is exactly the
    encoding of the consumed prefix.
  Together they give unique parsing (T1) for every structure built from them.
-/
import Pqsm.Bytes

set_option linter.unusedVariables false

namespace Pqsm

structure Codec (α : Type) where
  enc : α → Bytes
  dec : Bytes → Option (α × Bytes)
  wf : α → Prop
  roundtrip : ∀ a r, wf a → dec (enc a ++ r) = some (a, r)
  sound : ∀ b a r, dec b = some (a, r) → wf a ∧ b = enc a ++ r

namespace Codec

/-- Exactly `n` opaque bytes. -/
def bytes (n : Nat) : Codec Bytes where
  enc x := x
  dec b := takeN n b
  wf x := x.length = n
  roundtrip a r h := takeN_append r h
  sound b a r h := takeN_some h

/-- A big-endian unsigned integer on `k` bytes. -/
def uint (k : Nat) : Codec Nat where
  enc n := encodeBE k n
  dec b := match takeN k b with
    | some (x, r) => some (decodeBE x, r)
    | none => none
  wf n := n < 256 ^ k
  roundtrip a r h := by
    simp only [takeN_append r (encodeBE_length k a), decodeBE_encodeBE, Nat.mod_eq_of_lt h]
  sound b a r h := by
    split at h
    · rename_i x r' hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hl, rfl⟩ := takeN_some hx
      refine ⟨hl ▸ decodeBE_lt x, ?_⟩
      rw [← hl, encodeBE_decodeBE]
    · cases h

/-- Encodes nothing; the only well-formed value is `v`. -/
def const {α : Type} (v : α) : Codec α where
  enc _ := []
  dec b := some (v, b)
  wf a := a = v
  roundtrip a r h := by subst h; rfl
  sound b a r h := by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- Always fails; nothing is well-formed. -/
def fail {α : Type} [Inhabited α] : Codec α where
  enc _ := []
  dec _ := none
  wf _ := False
  roundtrip _ _ h := h.elim
  sound _ _ _ h := by cases h

/-- Dependent sequencing: the codec of the second component may depend on the
    value of the first (e.g. `content[content_length]`). -/
def seq {α β : Type} (c : Codec α) (f : α → Codec β) : Codec (α × β) where
  enc p := c.enc p.1 ++ (f p.1).enc p.2
  dec b := match c.dec b with
    | none => none
    | some (a, r) => match (f a).dec r with
      | none => none
      | some (x, r') => some ((a, x), r')
  wf p := c.wf p.1 ∧ (f p.1).wf p.2
  roundtrip p r h := by
    simp only [List.append_assoc, c.roundtrip _ _ h.1, (f p.1).roundtrip _ _ h.2]
  sound b p r h := by
    split at h
    · cases h
    · rename_i a r1 h1
      split at h
      · cases h
      · rename_i x r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w1, e1⟩ := c.sound _ _ _ h1
        obtain ⟨w2, e2⟩ := (f a).sound _ _ _ h2
        exact ⟨⟨w1, w2⟩, by simp [e1, e2]⟩

/-- Restrict a codec to values satisfying a Boolean constraint. -/
def filter {α : Type} (c : Codec α) (p : α → Bool) : Codec α where
  enc := c.enc
  dec b := match c.dec b with
    | some (a, r) => if p a then some (a, r) else none
    | none => none
  wf a := c.wf a ∧ p a = true
  roundtrip a r h := by simp [c.roundtrip a r h.1, h.2]
  sound b a r h := by
    split at h
    · rename_i a' r' h1
      split at h
      · rename_i hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨(c.sound _ _ _ h1).1, hp⟩, (c.sound _ _ _ h1).2⟩
      · cases h
    · cases h

/-- Transport a codec along a map with a left inverse on well-formed values. -/
def iso {α β : Type} (c : Codec α) (to : α → β) (fro : β → α)
    (h : ∀ a, c.wf a → fro (to a) = a) : Codec β where
  enc b := c.enc (fro b)
  dec b := match c.dec b with
    | some (a, r) => some (to a, r)
    | none => none
  wf b := c.wf (fro b) ∧ to (fro b) = b
  roundtrip b r hw := by
    simp only [c.roundtrip _ r hw.1, hw.2]
  sound b x r hd := by
    split at hd
    · rename_i a r' h1
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      obtain ⟨w, e⟩ := c.sound _ _ _ h1
      rw [h a w]; exact ⟨⟨w, rfl⟩, e⟩
    · cases hd

/-- Run `c` on exactly the next `n` bytes, which it must consume entirely. -/
def exact {α : Type} (n : Nat) (c : Codec α) : Codec α where
  enc := c.enc
  dec b := match takeN n b with
    | none => none
    | some (x, r) => match c.dec x with
      | some (a, []) => some (a, r)
      | _ => none
  wf a := c.wf a ∧ (c.enc a).length = n
  roundtrip a r h := by
    have := c.roundtrip a [] h.1
    simp only [List.append_nil] at this
    simp only [takeN_append r h.2, this]
  sound b a r h := by
    split at h
    · cases h
    · rename_i x r' hx
      split at h
      · rename_i a' h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w, e⟩ := c.sound _ _ _ h1
        obtain ⟨hl, rfl⟩ := takeN_some hx
        simp only [List.append_nil] at e
        subst e
        exact ⟨⟨w, hl⟩, rfl⟩
      · cases h

/-- Exactly `n` consecutive elements. -/
def list {α : Type} [Inhabited α] (c : Codec α) : Nat → Codec (List α)
  | 0 => const []
  | n + 1 => iso (seq c (fun _ => list c n)) (fun p => p.1 :: p.2)
      (fun l => match l with | a :: t => (a, t) | [] => (default, []))
      (by intro p _; rfl)

/-- Decode a complete byte string: no trailing bytes are allowed. -/
def decodeFull {α : Type} (c : Codec α) (b : Bytes) : Option α :=
  match c.dec b with
  | some (a, []) => some a
  | _ => none

theorem decodeFull_enc {α : Type} (c : Codec α) (a : α) (h : c.wf a) :
    decodeFull c (c.enc a) = some a := by
  have := c.roundtrip a [] h
  simp only [List.append_nil] at this
  simp [decodeFull, this]

theorem decodeFull_sound {α : Type} (c : Codec α) {b : Bytes} {a : α}
    (h : decodeFull c b = some a) : c.wf a ∧ c.enc a = b := by
  unfold decodeFull at h
  split at h
  · rename_i a' h1
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨w, e⟩ := c.sound _ _ _ h1
    simp only [List.append_nil] at e
    exact ⟨w, e.symm⟩
  · cases h

end Codec

end Pqsm
