import LaminarRadix

/- A bounded rank is a little-endian word below an exclusive limit. -/

namespace NPFormal.OrdinalBits

open LaminarRadix

def width (count : Nat) : Nat :=
  if count ≤ 1 then 0 else (count - 1).log2 + 1

theorem width_le_iff (count n : Nat) : width count ≤ n ↔ count ≤ 2^n := by
  by_cases small : count ≤ 1
  · simp only [width, ite_eq_left small, Nat.zero_le, true_iff]
    have power := Nat.two_pow_pos n
    omega
  · have nz : count - 1 ≠ 0 := by omega
    simp only [width, ite_eq_right small]
    constructor
    · intro bound
      have fit := (Nat.log2_lt nz).mp (show (count - 1).log2 < n by omega)
      omega
    · intro fit
      have bound := (Nat.log2_lt nz).mpr (show count - 1 < 2^n by omega)
      omega

theorem fits (count : Nat) : count ≤ 2^width count :=
  (width_le_iff _ _).mp (Nat.le_refl _)

theorem strict_width {count factor n : Nat} (positive : 0 < count) (strict : 1 < factor)
    (fit : factor * count ≤ 2^n) : width count + 1 ≤ n := by
  have twice : 2 * count ≤ factor * count := Nat.mul_le_mul_right count strict
  cases n with
  | zero => simp at fit; omega
  | succ k =>
    have bound : count ≤ 2^k := by
      rw [Nat.pow_succ] at fit
      omega
    exact Nat.succ_le_succ ((width_le_iff _ _).mpr bound)

abbrev Words (n count : Nat) := {w : Fin n → Bool // packSum w < count}

def wordCode (n count : Nat) (fit : count ≤ 2^n) : WitnessEquiv (Fin count) (Words n count) where
  encode rank :=
    let wide : Fin (2^n) := ⟨rank.val, Nat.lt_of_lt_of_le rank.isLt fit⟩
    ⟨(packedFreeCode n).decode wide, by
      change ((packedFreeCode n).encode ((packedFreeCode n).decode wide)).val < count
      rw [WitnessEquiv.encode_decode]
      exact rank.isLt⟩
  decode word := ⟨packSum word.val, word.property⟩
  decode_encode rank := by
    apply Fin.ext
    change ((packedFreeCode n).encode ((packedFreeCode n).decode
      ⟨rank.val, Nat.lt_of_lt_of_le rank.isLt fit⟩)).val = rank.val
    rw [WitnessEquiv.encode_decode]
  encode_decode word := by
    apply Subtype.ext
    change (packedFreeCode n).decode ((packedFreeCode n).encode word.val) = word.val
    exact (packedFreeCode n).decode_encode word.val

theorem wordCode_encode_bit {n count : Nat} (fit : count ≤ 2^n) (rank : Fin count)
    (i : Fin n) : ((wordCode n count fit).encode rank).val i = rank.val.testBit i.val := rfl

end NPFormal.OrdinalBits
