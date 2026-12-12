import RankedILPInterval
import RankedILPFields
import ILPActiveColumns

/- Size bounds for arbitrary dense binary ILPs with the same exact count. -/

namespace NPFormal.RankedILPMinimum

open BinaryILP RankedILPInterval CountRecoverySearch

theorem positive_parameters (free odd : Nat) (positive : 0 < odd) :
    (positiveLayout free odd).n = free + OrdinalBits.width odd ∧
      (positiveLayout free odd).rows.length = (if odd = 1 then 0 else 1) ∧
      nonzeros (positiveLayout free odd) = OrdinalBits.width odd ∧
      (positiveLayout free odd).coefficientBits = RankedILPFields.coefficientWidth odd ∧
      (positiveLayout free odd).rhsBits = 1 ∧
      payload (positiveLayout free odd) =
        (if odd = 1 then 0 else (free + OrdinalBits.width odd) * RankedILPFields.coefficientWidth odd + 1) := by
  have rows : (positiveLayout free odd).rows.length = if odd = 1 then 0 else 1 := by
    simpa [positiveLayout, ILPFreePrefix.prepend] using RankedILPFields.row_count odd positive
  have nz : nonzeros (positiveLayout free odd) = OrdinalBits.width odd :=
    (ILPFreePrefix.prepend_nonzeros _ _).trans (RankedILPFields.active_nonzeros odd positive)
  have field : (positiveLayout free odd).coefficientBits = RankedILPFields.coefficientWidth odd :=
    RankedILPFields.coefficient_bits odd positive
  have rhs : (positiveLayout free odd).rhsBits = 1 := RankedILPFields.rhs_bits odd positive
  refine ⟨rfl, rows, nz, field, rhs, ?_⟩
  unfold payload
  rw [rows, field, rhs]
  change (free + OrdinalBits.width odd) * _ * RankedILPFields.coefficientWidth odd + _ = _
  by_cases one : odd = 1 <;> simp [one]

private theorem odd_coprime_two {d : Nat} (odd : d % 2 = 1) : Nat.Coprime d 2 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm d 2, Nat.gcd_rec 2 d, odd] <;> decide

theorem nonzero_lower (p : Instance) (odd : Nat) (parity : odd % 2 = 1)
    (positive : 0 < ILPCountBounds.models p) (divides : odd ∣ ILPCountBounds.models p) :
    OrdinalBits.width odd ≤ nonzeros p := by
  let reduced := ILPActiveColumns.projected (ILPCountBounds.truth p) (ILPActiveColumns.live p)
  have split := ILPActiveColumns.supported_models p
  have activeDiv : odd ∣ CountCubes.count reduced :=
    ((odd_coprime_two parity).pow_right _).dvd_of_dvd_mul_right (split ▸ divides)
  have activePos : 0 < CountCubes.count reduced := by
    apply Nat.pos_of_ne_zero
    intro empty
    change CountCubes.count (ILPActiveColumns.projected (ILPCountBounds.truth p) (ILPActiveColumns.live p)) = 0 at empty
    rw [split, empty, Nat.zero_mul] at positive
    exact (Nat.lt_irrefl _) positive
  have enough := Nat.le_of_dvd activePos activeDiv
  have fit := Nat.le_trans enough (CountCubes.count_le reduced)
  exact Nat.le_trans ((OrdinalBits.width_le_iff _ _).mpr fit) (ILPActiveColumns.active_le_nonzeros p)

theorem row_needed (p : Instance) (odd : Nat) (large : 1 < odd) (parity : odd % 2 = 1)
    (divides : odd ∣ ILPCountBounds.models p) : 1 ≤ p.rows.length := by
  apply Nat.pos_of_ne_zero
  intro empty
  have none : p.rows = [] := List.length_eq_zero_iff.mp empty
  have full : ILPCountBounds.models p = 2^p.n := by
    have all : ILPCountBounds.truth p = fun _ => true := by funext w; simp [ILPCountBounds.truth, none]
    rw [ILPCountBounds.models, all]
    change ((CanonicalColumns.columns p.n).values.filter (fun _ => true)).length = _
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), CanonicalColumns.columns_length]
  obtain ⟨q, count⟩ := full ▸ divides
  have one := ILPCountBounds.odd_factor_power odd q p.n parity count.symm
  omega

theorem core_minimum (count : Nat) (p : Instance) (same : ILPCountBounds.models p = count) :
    (emit count).n ≤ p.n ∧ (emit count).rows.length ≤ p.rows.length ∧
      nonzeros (emit count) ≤ nonzeros p ∧ (emit count).rhsBits ≤ p.rhsBits := by
  by_cases positive : 0 < count
  · let parts := splitTwos count
    have spec := splitTwos_spec count positive
    have oddPositive : 0 < parts.2 := by
      change 0 < (splitTwos count).2
      have parity := spec.2
      omega
    have dims := positive_parameters parts.1 parts.2 oddPositive
    have divides : parts.2 ∣ ILPCountBounds.models p :=
      ⟨2^parts.1, same.trans (spec.1.trans (Nat.mul_comm _ _))⟩
    refine ⟨variable_minimum count p same, ?_, ?_, ?_⟩
    · rw [emit, ite_eq_left positive, dims.2.1]
      by_cases one : parts.2 = 1
      · simp [one, parts]
      · have large : 1 < parts.2 := Nat.lt_of_le_of_ne oddPositive (Ne.symm one)
        simpa [one, parts] using (row_needed p parts.2 large spec.2 divides)
    · rw [emit, ite_eq_left positive, dims.2.2.1]
      exact nonzero_lower p _ spec.2 (same ▸ positive) divides
    · rw [emit, ite_eq_left positive, dims.2.2.2.2.1]
      exact p.rhsPositive
  · have zero : count = 0 := by omega
    rw [zero] at same ⊢
    change falseInstance.n ≤ p.n ∧ falseInstance.rows.length ≤ p.rows.length ∧
      nonzeros falseInstance ≤ nonzeros p ∧ falseInstance.rhsBits ≤ p.rhsBits
    have empty : ∀ w, ¬accepts p w := by
      intro w yes
      have complete := (ILPCountBounds.modelEnumeration p).complete (⟨w, yes⟩ : Solutions problem p)
      have found := List.length_pos_of_mem complete
      rw [ILPCountBounds.modelEnumeration_length, same] at found
      exact (Nat.lt_irrefl _) found
    have lower := false_format_minimum p empty
    exact ⟨lower.1, lower.2.1, lower.2.2.1, lower.2.2.2.2.1⟩

theorem dense_minimum_with_one_bit (count : Nat) (p : Instance) (same : ILPCountBounds.models p = count)
    (oneBit : (emit count).coefficientBits = 1) : ILPCosts.Below (emit count) p := by
  obtain ⟨n, m, nz, rhs⟩ := core_minimum count p same
  have coefficient : (emit count).coefficientBits ≤ p.coefficientBits := by
    rw [oneBit]
    exact p.coefficientPositive
  refine ⟨n, m, nz, coefficient, rhs, ?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul n m) coefficient) (Nat.mul_le_mul m rhs)

end NPFormal.RankedILPMinimum
