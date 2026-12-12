import OrdinalBits

/- Ordinary Boolean words and variable complementation for binary ILP ranks. -/

namespace NPFormal.RankedILPWords

open LaminarRadix

def bits (n value : Nat) : Fin n → Bool := fun i => value.testBit i.val

theorem pack_bits {n value : Nat} (fit : value < 2 ^ n) : packSum (bits n value) = value := by
  have inv := (packedFreeCode n).encode_decode ⟨value, fit⟩
  exact congrArg Fin.val inv

theorem ones_value (n : Nat) : wordValue n (fun _ => true) = 2^n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2^n + wordValue n (fun _ => true) = 2^(n+1) - 1
    rw [ih, Nat.pow_succ]
    have positive := Nat.two_pow_pos n
    omega

theorem pack_ones (n : Nat) : packSum (fun _ : Fin n => true) = 2^n - 1 := by
  rw [packSum_eq_wordValue, ones_value]

theorem pack_below_ones {n : Nat} (word : Fin n → Bool) :
    packSum word < 2^n - 1 ↔ ∃ i, word i = false := by
  constructor
  · intro below
    apply Classical.byContradiction
    intro none
    have all : word = (fun _ => true) := by
      funext i
      cases h : word i
      · exact (none ⟨i, h⟩).elim
      · rfl
    rw [all, pack_ones] at below
    exact (Nat.lt_irrefl _) below
  · rintro ⟨i, zero⟩
    have fits := ((packedFreeCode n).encode word).isLt
    change packSum word < 2^n at fits
    apply Nat.lt_of_le_of_ne (by omega)
    intro equal
    have codes : (packedFreeCode n).encode word = (packedFreeCode n).encode (fun _ => true) := by
      apply Fin.ext
      change packSum word = packSum (fun _ : Fin n => true)
      rw [equal, pack_ones]
    have words : word = (fun _ => true) := by
      simpa only [WitnessEquiv.decode_encode] using congrArg (packedFreeCode n).decode codes
    rw [words] at zero
    cases zero

end NPFormal.RankedILPWords
