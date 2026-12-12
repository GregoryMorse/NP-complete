import NPFormal.UnitElimination

/- Size bounds for finite CNFs whose model count is a positive multiple of 21. -/

namespace NPFormal.Count21CNFBounds

open GadgetSubstitution CountCubes SupportCompression

def PositiveMultiple (models : Nat) : Prop := 0 < models ∧ 21 ∣ models

theorem positive_multiple_iff (models : Nat) :
    PositiveMultiple models ↔ ∃ q, 0 < q ∧ models = 21 * q := by
  constructor
  · rintro ⟨positive, q, eq⟩
    exact ⟨q, by omega, eq⟩
  · rintro ⟨q, positive, eq⟩
    exact ⟨by omega, q, eq⟩

private theorem coprime_free (k : Nat) : Nat.Coprime 21 (2 ^ k) :=
  (by decide : Nat.Coprime 21 2).pow_right k

theorem cancel_free {models k : Nat} (h : PositiveMultiple (models * 2 ^ k)) :
    PositiveMultiple models := by
  refine ⟨Nat.pos_of_ne_zero ?_, (coprime_free k).dvd_of_dvd_mul_right h.2⟩
  intro eq
  simp [eq] at h
  exact (Nat.not_lt_zero 0) h.1

theorem not_power_two (k : Nat) : ¬ PositiveMultiple (2 ^ k) := by
  intro h
  have d := Nat.dvd_gcd (Nat.dvd_refl 21) h.2
  rw [(coprime_free k).gcd_eq_one] at d
  exact (by decide : ¬ 21 ∣ 1) d

theorem count_empty (n : Nat) : count (evaluate .cnf ([] : Formula (Fin n))) = 2 ^ n := by
  change (((CanonicalColumns.columns n).values).filter (fun _ => true)).length = 2 ^ n
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), CanonicalColumns.columns_length]

theorem variables_minimum {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) : 5 ≤ n := by
  obtain ⟨q, positive, eq⟩ := (positive_multiple_iff _).mp h
  have cap := count_le (evaluate .cnf rows)
  apply Classical.byContradiction
  intro small
  have bound : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem strict_variables_minimum {n q : Nat} (rows : Formula (Fin n)) (strict : 1 < q)
    (h : count (evaluate .cnf rows) = 21 * q) : 6 ≤ n := by
  have cap := count_le (evaluate .cnf rows)
  apply Classical.byContradiction
  intro small
  have bound : 2 ^ n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem occurs_nonempty {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) : 0 < size (occurs rows) :=
  nonempty_support rows (Nat.ne_of_gt h.1) (fun equal => not_power_two n (equal ▸ h))

theorem compressed_multiple {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) :
    PositiveMultiple (count (evaluate .cnf (compress (occurs rows) (occurs_nonempty rows h) rows))) :=
  cancel_free (count_factor (occurs rows) (occurs_nonempty rows h) rows (all_used rows) ▸ h)

theorem active_variables_minimum {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) : 5 ≤ size (occurs rows) :=
  variables_minimum _ (compressed_multiple rows h)

theorem literals_minimum {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) : 5 ≤ (rows.map List.length).sum :=
  Nat.le_trans (active_variables_minimum rows h) (size_le_literals rows)

theorem rows_nonempty {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) : 0 < rows.length := by
  cases rows with
  | nil => exact False.elim (not_power_two n (count_empty n ▸ h))
  | cons row rest => simp

theorem singleton_evaluation {n : Nat} (row : List (Signed (Fin n))) :
    evaluate .cnf [row] = CNFCubes.clause row := by
  funext a
  simp [evaluate, CNFCubes.clause]

theorem singleton_count {n : Nat} (row : List (Signed (Fin n)))
    (h : PositiveMultiple (count (evaluate .cnf [row]))) :
    count (evaluate .cnf [row]) =
      (2 ^ CNFCubes.support row - 1) * 2 ^ (n - CNFCubes.support row) := by
  rw [singleton_evaluation] at h ⊢
  have complement := count_complement (CNFCubes.clause row)
  rcases CNFCubes.rejected_count row with none | fixed
  · have full : count (CNFCubes.clause row) = 2 ^ n := by omega
    exact False.elim (not_power_two n (full ▸ h))
  · have support := CNFCubes.support_le_domain row
    have power : 2 ^ n = 2 ^ CNFCubes.support row * 2 ^ (n - CNFCubes.support row) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [Nat.sub_mul, Nat.one_mul]
    omega

private theorem small_mersenne {k : Nat} (positive : 0 < 2 ^ k - 1)
    (divides : 21 ∣ 2 ^ k - 1) : 6 ≤ k := by
  apply Classical.byContradiction
  intro small
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ 0 < 2 ^ 0 - 1) positive
  all_goals obtain ⟨q, model_eq⟩ := divides; omega

theorem singleton_support_minimum {n : Nat} (row : List (Signed (Fin n)))
    (h : PositiveMultiple (count (evaluate .cnf [row]))) : 6 ≤ CNFCubes.support row := by
  have reduced : PositiveMultiple ((2 ^ CNFCubes.support row - 1) * 2 ^ (n - CNFCubes.support row)) :=
    singleton_count row h ▸ h
  have h := cancel_free reduced
  exact small_mersenne h.1 h.2

theorem singleton_models_minimum {n : Nat} (row : List (Signed (Fin n)))
    (h : PositiveMultiple (count (evaluate .cnf [row]))) : 63 ≤ count (evaluate .cnf [row]) := by
  have power : 2 ^ 6 ≤ 2 ^ CNFCubes.support row :=
    Nat.pow_le_pow_right (by decide) (singleton_support_minimum row h)
  rw [singleton_count row h]
  calc
    63 ≤ 2 ^ CNFCubes.support row - 1 := by omega
    _ ≤ (2 ^ CNFCubes.support row - 1) * 2 ^ (n - CNFCubes.support row) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

end NPFormal.Count21CNFBounds
