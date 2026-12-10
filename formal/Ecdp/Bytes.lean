/-
  Byte strings and big-endian unsigned integers
  (spec: "Conventions and Definitions": uint8/16/32/64 in network byte order).
-/
namespace Ecdp

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- `uintN` big-endian encoding of `n` on `k` bytes (most significant byte first). -/
def encodeBE : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: encodeBE k n

/-- Big-endian decoding of a byte string to a natural number. -/
def decodeBE : Bytes → Nat
  | [] => 0
  | b :: l => b.toNat * 256 ^ l.length + decodeBE l

def u8 (n : Nat) : Bytes := encodeBE 1 n
def u16 (n : Nat) : Bytes := encodeBE 2 n
def u32 (n : Nat) : Bytes := encodeBE 4 n
def u64 (n : Nat) : Bytes := encodeBE 8 n

/-- ASCII encoding of a string literal, without terminator. -/
def ascii (s : String) : Bytes := s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- `ZERO_ID`: 32 zero bytes. -/
def zeroId : Bytes := List.replicate 32 0

/-- Split off the first `n` bytes, if there are at least `n`. -/
def takeN (n : Nat) (b : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ b.length then some (b.take n, b.drop n) else none

@[simp] theorem encodeBE_length (k n : Nat) : (encodeBE k n).length = k := by
  induction k <;> simp [encodeBE, *]

theorem decodeBE_lt (l : Bytes) : decodeBE l < 256 ^ l.length := by
  induction l with
  | nil => simp [decodeBE]
  | cons b l ih =>
    simp only [decodeBE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have : b.toNat * 256 ^ l.length + decodeBE l < (b.toNat + 1) * 256 ^ l.length := by
      rw [Nat.add_mul]; omega
    have h2 : (b.toNat + 1) * 256 ^ l.length ≤ 256 * 256 ^ l.length :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.mul_comm (256 ^ l.length)]; omega

theorem decodeBE_encodeBE (k n : Nat) : decodeBE (encodeBE k n) = n % 256 ^ k := by
  induction k with
  | zero => simp [encodeBE, decodeBE, Nat.mod_one]
  | succ k ih =>
    simp only [encodeBE, decodeBE, encodeBE_length, ih, UInt8.toNat_ofNat']
    have : (2:Nat) ^ 8 = 256 := by decide
    rw [this, Nat.pow_succ, Nat.mod_mul, Nat.mod_mod]
    rw [Nat.mul_comm (256 ^ k), Nat.add_comm]

theorem decodeBE_inj : ∀ (l l' : Bytes), l.length = l'.length →
    decodeBE l = decodeBE l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hl, hd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [decodeBE] at hd
    have h1 := decodeBE_lt l
    have h2 := decodeBE_lt l'
    rw [← hl] at h2 hd
    have hp : 256 ^ l.length > 0 := Nat.pow_pos (by decide)
    have e1 : (256 ^ l.length * b.toNat + decodeBE l) / 256 ^ l.length = b.toNat := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt h1]; simp
    have e2 : (256 ^ l.length * b'.toNat + decodeBE l') / 256 ^ l.length = b'.toNat := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt h2]; simp
    have hb : b.toNat = b'.toNat := by
      rw [← e1, ← e2, Nat.mul_comm _ b.toNat, Nat.mul_comm _ b'.toNat, hd]
    have hb' : b = b' := UInt8.toNat_inj.mp hb
    subst hb'
    have : decodeBE l = decodeBE l' := by omega
    rw [decodeBE_inj l l' hl this]

theorem encodeBE_decodeBE (l : Bytes) : encodeBE l.length (decodeBE l) = l := by
  apply decodeBE_inj
  · simp
  · rw [decodeBE_encodeBE, Nat.mod_eq_of_lt (decodeBE_lt l)]

theorem takeN_append {n : Nat} {x : Bytes} (r : Bytes) (h : x.length = n) :
    takeN n (x ++ r) = some (x, r) := by
  subst h; simp [takeN]

theorem takeN_some {n : Nat} {b x r : Bytes} (h : takeN n b = some (x, r)) :
    x.length = n ∧ b = x ++ r := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp; omega, (List.take_append_drop n b).symm⟩
  · cases h

end Ecdp
