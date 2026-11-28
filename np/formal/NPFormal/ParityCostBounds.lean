import NPFormal.ParitySlices
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ParityCostBounds
open GadgetSubstitution ParityRelations ParitySlices CNFSlices FiniteRegions

theorem slice_clause_lower {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) (tight : total rows=4*2^h) :
    ∀ tag,4≤(slice tag rows).length := by
  intro tag
  apply ParityRelations.clause_lower (slice tag rows)
    (fun w accepted => correct.1 w tag ((slice_semantics tag rows width correct w) ▸ accepted))
  apply (count_positive (evaluate .cnf (slice tag rows))).mp
  rw [saturation rows width correct tight tag]
  decide

theorem sum_lower {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) (tight : total rows=4*2^h) :
    4*2^h≤mass rows hits := by
  have lower := mass_le (CanonicalColumns.columns h).values (fun _ => 4)
    (fun tag => (slice tag rows).length) (fun tag _ => slice_clause_lower rows width correct tight tag)
  rw [mass_const,CanonicalColumns.columns_length,slice_length_sum] at lower
  exact lower

theorem short_hits_zero {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) (tight : total rows=4*2^h)
    (row : List (Signed (Sum (Fin 4) (Fin h)))) (member : row∈rows) (short : row.length≤2) : hits row=0 := by
  have never : (fun tag => retained tag row)=(fun _ => false) := by
    funext tag
    cases kept : retained tag row with
    | false => rfl
    | true =>
      have large := no_short_rows (slice tag rows) (CNFSlices.width tag rows 2 width)
        (fun w accepted => correct.1 w tag ((slice_semantics tag rows width correct w) ▸ accepted))
        (by rw [saturation rows width correct tight tag];exact Nat.le_refl 4) (boundaryRow row) (slice_member tag rows row member kept)
      have small := boundary_width row 1 short (Bool.and_eq_true_iff.mp kept).1
      omega
  simp only [hits,never,CountCubes.count_false]

theorem cost_budget {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) (tight : total rows=4*2^h)
    (half : Nat) (halves : ∀ i : Fin h,∀ sign : Bool,
      CountCubes.count (fun tag : Fin h → Bool => !(tag i == sign))=half) :
    4*2^h≤half*rows.length ∧ 12*2^h≤half*(rows.map List.length).sum := by
  have lower := sum_lower rows width correct tight
  have upper := mass_le_const rows hits half (fun row _ => hits_bound row half halves)
  have clauseBound := Nat.le_trans lower upper
  have perRow : ∀ row∈rows,3*hits row≤half*row.length := by
    intro row member
    by_cases long : 3≤row.length
    · have first := Nat.mul_le_mul_left 3 (hits_bound row half halves)
      have later := Nat.mul_le_mul_left half long
      exact Nat.le_trans first (by simpa only [Nat.mul_comm] using later)
    · rw [short_hits_zero rows width correct tight row member (by omega),Nat.mul_zero]
      exact Nat.zero_le _
  have summed := mass_le rows (fun row => 3*hits row) (fun row => half*row.length) perRow
  rw [mass_mul,mass_mul] at summed
  have occurrenceBound := Nat.le_trans (Nat.mul_le_mul_left 3 lower) summed
  exact ⟨clauseBound,by simpa only [← Nat.mul_assoc,mass] using occurrenceBound⟩

/-- Minimum-variable decision and exact interfaces share the same size bound. -/
theorem one_helper (rows : Formula (Sum (Fin 4) (Fin 1)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) :
    8≤rows.length ∧ 24≤(rows.map List.length).sum := by
  have lower := total_lower rows correct
  have upper := total_capacity rows width correct
  have tight : total rows=4*2^1 := by omega
  simpa using cost_budget rows width correct tight 1 halves_one

/-- Every strict positive uniform multiplier at two helpers is forced to two. -/
theorem two_helpers (rows : Formula (Sum (Fin 4) (Fin 2)))
    (width : ∀ row∈rows,row.length≤3) (q : Nat) (strict : 2≤q) (uniform : Uniform rows q) :
    q=2 ∧ 8≤rows.length ∧ 24≤(rows.map List.length).sum := by
  have correct := uniform_correct rows q (by omega) uniform
  have capacity := uniform_capacity rows width q (by omega) uniform
  have factor : q=2 := by omega
  have tight : total rows=4*2^2 := by rw [total_uniform rows q uniform,factor]
  have bounds := cost_budget rows width correct tight 2 halves_two
  exact ⟨factor,by omega,by omega⟩

end NPFormal.ParityCostBounds
