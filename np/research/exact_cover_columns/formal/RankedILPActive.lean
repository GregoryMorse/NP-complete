import RankedILPWords
import NPFormal.BooleanSwitch
import NPFormal.CountCubes

/- A single positive radix on its active Boolean coordinates. -/

namespace NPFormal.RankedILPActive

open LaminarRadix RankedILPWords BinaryILP

def place {n : Nat} (i : Fin n) : Int := Int.ofNat (2^i.val)

private theorem cast_total {A : Type} (xs : List A) (f : A → Nat) :
    IntegerSums.total xs (fun i => Int.ofNat (f i)) = Int.ofNat ((xs.map f).sum) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    change Int.ofNat (f i) + IntegerSums.total rest (fun j => Int.ofNat (f j)) = _
    rw [ih]
    rfl

theorem binary_dot {n : Nat} (w : Fin n → Bool) :
    IntegerSums.dot (List.finRange n) place w = Int.ofNat (packSum w) := by
  have summand : ∀ i ∈ List.finRange n,
      place i * IntegerSums.bit (w i) = Int.ofNat (if w i then 2^i.val else 0) := by
    intro i _
    cases h : w i <;> simp [IntegerSums.bit, place, h]
  exact (IntegerSums.total_congr _ _ _ summand).trans (cast_total _ _)

private theorem not_full_iff {n : Nat} (w : Fin n → Bool) :
    ((List.finRange n).filter w).length < n ↔ ∃ i, w i = false := by
  constructor
  · intro length
    apply Classical.byContradiction
    intro none
    have all : ∀ i, w i = true := by
      intro i
      cases h : w i
      · exact (none ⟨i, h⟩).elim
      · rfl
    rw [List.filter_eq_self.mpr (fun i _ => all i), List.length_finRange] at length
    exact (Nat.lt_irrefl _) length
  · rintro ⟨i, h⟩
    have outside : i ∈ (List.finRange n).filter (fun j => !w j) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simp [h]⟩
    have omitted := List.length_pos_of_mem outside
    have split := CountCubes.filter_complement (List.finRange n) w
    rw [List.length_finRange] at split
    omega

abbrev width (d : Nat) := OrdinalBits.width d

def baseRows (d : Nat) : List (Row (width d)) :=
  if d = 1 then []
  else if d = 2^(width d) - 1 then [⟨fun _ => 1, Int.ofNat (width d) - 1⟩]
  else [⟨place, Int.ofNat (d-1)⟩]

def base (d : Nat) : Instance := pack (width d) (baseRows d)

def mask (d : Nat) : Fin (width d) → Bool :=
  if d = 2^(width d) - 1 then fun _ => true else bits (width d) (d-1)

def emit (d : Nat) : Instance := BooleanSwitch.output (base d) (mask d)

theorem base_semantics (d : Nat) (positive : 0 < d) (word : Fin (width d) → Bool) :
    accepts (base d) word ↔ packSum word < d := by
  change (baseRows d).all (fun r => decide (r.lhs word ≤ r.rhs)) = true ↔ _
  by_cases one : d = 1
  · subst d
    have cap := ((packedFreeCode (width 1)).encode word).isLt
    change packSum word < 1 at cap
    simp [baseRows, cap]
  · by_cases mersenne : d = 2^(width d) - 1
    · rw [baseRows, ite_eq_right one, ite_eq_left mersenne]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      change IntegerSums.dot (List.finRange (width d)) (fun _ => 1) word ≤
        Int.ofNat (width d) - 1 ↔ packSum word < d
      rw [IntegerSums.dot_constant, Int.one_mul]
      simp only [Int.ofNat_eq_natCast]
      have size : (((List.finRange (width d)).filter word).length : Int) ≤ (width d : Int) - 1 ↔
          ((List.finRange (width d)).filter word).length < width d := by omega
      rw [size, not_full_iff]
      simpa only [← mersenne] using (pack_below_ones word).symm
    · rw [baseRows, ite_eq_right one, ite_eq_right mersenne]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      change IntegerSums.dot (List.finRange (width d)) place word ≤ Int.ofNat (d-1) ↔ packSum word < d
      rw [binary_dot]
      simp only [Int.ofNat_eq_natCast]
      omega

def code (d : Nat) (positive : 0 < d) : WitnessEquiv (Fin d) (Solutions problem (emit d)) :=
  let link : WitnessEquiv (OrdinalBits.Words (width d) d) (Solutions problem (base d)) :=
    (WitnessEquiv.refl (Fin (width d) → Bool)).restrict _ _
      (fun word => (base_semantics d positive word).symm)
  ((OrdinalBits.wordCode (width d) d (OrdinalBits.fits d)).trans link).trans
    (BooleanSwitch.witnesses (base d) (mask d))

theorem rows_format (d : Nat) (positive : 0 < d) :
    (emit d).rows = if d = 1 then []
      else if d = 2^(width d)-1 then [⟨fun _ => -1, -1⟩]
      else [⟨BooleanSwitch.switchedCoefficient place (bits (width d) (d-1)), 0⟩] := by
  by_cases one : d = 1
  · simp [emit, BooleanSwitch.output, base, baseRows, pack, one]
  · by_cases mersenne : d = 2^(width d) - 1
    · have value : IntegerSums.dot (List.finRange (width d)) (fun _ => 1) (fun _ => true) =
          Int.ofNat (width d) := by
        rw [IntegerSums.dot_constant, List.filter_eq_self.mpr (fun _ _ => rfl),
          List.length_finRange, Int.one_mul] <;> simp only [Int.ofNat_eq_natCast]
      have rhs : Int.ofNat (width d) - 1 - Int.ofNat (width d) = -1 := by omega
      simp [emit, BooleanSwitch.output, base, baseRows, pack, mask, BooleanSwitch.switchedRow,
        Row.lhs, one, ite_eq_left mersenne, value] <;> exact ⟨rfl, rhs⟩
    · have fits := OrdinalBits.fits d
      change d ≤ 2^(width d) at fits
      have cap : d - 1 < 2^(width d) := by omega
      have value := binary_dot (bits (width d) (d-1))
      rw [pack_bits cap] at value
      simp [emit, BooleanSwitch.output, base, baseRows, pack, mask,
        BooleanSwitch.switchedRow, Row.lhs, one, mersenne, value]

end NPFormal.RankedILPActive
