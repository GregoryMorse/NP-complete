import Count21CNFBinary
import Count21CNFDensity

namespace NPFormal.Count21CNFFrontier

open GadgetSubstitution CountCubes Count21CNFBounds

def maxWidth {V : Type} : Formula V → Nat
  | [] => 0
  | row :: rest => max row.length (maxWidth rest)

theorem row_le_width {V : Type} (rows : Formula V) (row : List (Signed V)) (member : row ∈ rows) :
    row.length ≤ maxWidth rows := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih inTail) (Nat.le_max_right _ _)

structure Footprint where
  variables : Nat
  clauses : Nat
  literals : Nat
  width : Nat
  deriving DecidableEq

def footprint {n : Nat} (rows : Formula (Fin n)) : Footprint :=
  ⟨n, rows.length, (rows.map List.length).sum, maxWidth rows⟩

def noLarger (first second : Footprint) : Prop :=
  first.variables ≤ second.variables ∧ first.clauses ≤ second.clauses ∧
    first.literals ≤ second.literals ∧ first.width ≤ second.width

instance (a b : Footprint) : Decidable (noLarger a b) := by unfold noLarger; infer_instance

def compact : Formula (Fin 5) :=
  [[⟨1,false⟩, ⟨0,false⟩], [⟨4,false⟩, ⟨3,false⟩, ⟨2,false⟩]]

def binary : Formula (Fin 6) :=
  [[⟨0,true⟩, ⟨1,true⟩], [⟨0,true⟩, ⟨2,true⟩], [⟨1,false⟩, ⟨3,true⟩], [⟨4,true⟩, ⟨5,true⟩]]

def division : Formula (Fin 6) :=
  [[⟨5,false⟩, ⟨4,false⟩, ⟨3,false⟩, ⟨2,false⟩, ⟨1,false⟩, ⟨0,false⟩]]

theorem compact_size : footprint compact = ⟨5,2,5,3⟩ := rfl
theorem binary_size : footprint binary = ⟨6,4,8,2⟩ := rfl
theorem division_size : footprint division = ⟨6,1,6,6⟩ := rfl

theorem compact_models : count (evaluate .cnf compact) = 21 := by decide +kernel
theorem binary_models : count (evaluate .cnf binary) = 21 := by decide +kernel
theorem division_models : count (evaluate .cnf division) = 21 * 3 := by decide +kernel

theorem pairwise_incomparable :
    ¬ noLarger (footprint compact) (footprint binary) ∧
    ¬ noLarger (footprint binary) (footprint compact) ∧
    ¬ noLarger (footprint compact) (footprint division) ∧
    ¬ noLarger (footprint division) (footprint compact) ∧
    ¬ noLarger (footprint binary) (footprint division) ∧
    ¬ noLarger (footprint division) (footprint binary) := by decide +kernel

private theorem binary_smaller {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : maxWidth rows ≤ 2) :
    noLarger (footprint binary) (footprint rows) := by
  have binaryWidth row member := Nat.le_trans (row_le_width rows row member) width
  rw [binary_size]
  exact ⟨Count21CNFDensity.binary_variables_minimum rows h binaryWidth,
    Count21CNFBinary.clauses_minimum rows h binaryWidth,
    Count21CNFBinary.literals_minimum rows h binaryWidth,
    Count21CNFBinary.width_minimum rows h (row_le_width rows)⟩

private theorem compact_smaller {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : 3 ≤ maxWidth rows)
    (clauses : 2 ≤ rows.length) : noLarger (footprint compact) (footprint rows) := by
  rw [compact_size]
  exact ⟨variables_minimum rows h, clauses, literals_minimum rows h, width⟩

private theorem singleton_shape {n : Nat} (rows : Formula (Fin n))
    (positive : PositiveMultiple (count (evaluate .cnf rows))) (few : rows.length < 2) :
    ∃ row, rows = [row] := by
  have someRows := rows_nonempty rows positive
  cases rows with
  | nil => simp at someRows
  | cons row rest =>
    have empty : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at few
      omega
    exact ⟨row, by rw [empty]⟩

theorem exact_frontier {n : Nat} (rows : Formula (Fin n))
    (models : count (evaluate .cnf rows) = 21) :
    noLarger (footprint compact) (footprint rows) ∨ noLarger (footprint binary) (footprint rows) := by
  have positive : PositiveMultiple (count (evaluate .cnf rows)) :=
    (positive_multiple_iff _).mpr ⟨1, by decide, by simpa using models⟩
  by_cases width : maxWidth rows ≤ 2
  · exact Or.inr (binary_smaller rows positive width)
  · apply Or.inl
    apply compact_smaller rows positive (by omega)
    apply Classical.byContradiction
    intro few
    obtain ⟨row, rfl⟩ := singleton_shape rows positive (by omega)
    have bound := singleton_models_minimum row positive
    omega

theorem recovery_frontier {n : Nat} (rows : Formula (Fin n))
    (models : PositiveMultiple (count (evaluate .cnf rows))) :
    noLarger (footprint compact) (footprint rows) ∨ noLarger (footprint binary) (footprint rows) ∨
      noLarger (footprint division) (footprint rows) := by
  by_cases width : maxWidth rows ≤ 2
  · exact Or.inr (Or.inl (binary_smaller rows models width))
  · by_cases clauses : 2 ≤ rows.length
    · exact Or.inl (compact_smaller rows models (by omega) clauses)
    · obtain ⟨row, rfl⟩ := singleton_shape rows models (by omega)
      have lower := singleton_support_minimum row models
      have variables := CNFCubes.support_le_domain row
      have occurrences := CNFCubes.support_le row
      have rawWidth := row_le_width [row] row (by simp)
      apply Or.inr
      apply Or.inr
      rw [division_size]
      exact ⟨Nat.le_trans lower variables, Nat.le_refl 1, by simpa [footprint] using Nat.le_trans lower occurrences,
        Nat.le_trans lower (Nat.le_trans occurrences rawWidth)⟩

theorem width_three_recovery {n : Nat} (rows : Formula (Fin n))
    (models : PositiveMultiple (count (evaluate .cnf rows))) (width : maxWidth rows ≤ 3) :
    noLarger (footprint compact) (footprint rows) ∨ noLarger (footprint binary) (footprint rows) := by
  rcases recovery_frontier rows models with compact | binary | division
  · exact Or.inl compact
  · exact Or.inr binary
  · have impossible : 6 ≤ maxWidth rows := division.2.2.2
    omega

end NPFormal.Count21CNFFrontier
