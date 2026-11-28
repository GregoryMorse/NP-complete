import NPFormal.OR4CoreBounds
import NPFormal.PrivateUnit
import NPFormal.CoreCapacity
import NPFormal.LayoutCosts
set_option linter.unusedSimpArgs false
namespace NPFormal.OR4Occurrence
open GadgetSubstitution OR4Bounds

theorem uniform_residual (h q : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h q rows) (v : Fin h) (b : Bool) (unit : [⟨Sum.inr v,b⟩] ∈ rows) :
    Uniform h (q*2) (UnitElimination.residual (Sum.inr v) b rows) := by
  refine ⟨UnitElimination.width (Sum.inr v) b rows valid.1,?_⟩
  intro x
  have factor := PrivateUnit.count_factor rows v b unit x
  change count h (UnitElimination.residual (Sum.inr v) b rows) x=count h rows x*2 at factor
  rw [factor,valid.2 x]
  cases hs : source x <;> simp [hs]

theorem no_empty (h q : Nat) (positive : 0<q) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h q rows) : [] ∉ rows := by
  intro empty
  obtain ⟨y,hy⟩ := (OR4CoreBounds.zero_hot h rows (OR4CoreBounds.uniform_decision h q positive rows valid)).2 0
  have bad := List.all_eq_true.mp hy [] empty
  simp [RetainedCores.hotHolds,RetainedCores.value,rowTruth] at bad

theorem unitfree_occurrences (h q : Nat) (positive : 0<q) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h q rows) (noUnit : ¬∃ lit, [lit] ∈ rows) :
    10≤(rows.map List.length).sum := by
  have noEmpty := no_empty h q positive rows valid
  have each : ∀ row ∈ rows, 2≤row.length := by
    intro row hr
    cases row with
    | nil => exact (noEmpty hr).elim
    | cons lit tail =>
      cases tail with
      | nil => exact (noUnit ⟨lit,hr⟩).elim
      | cons other tail => simp
  have lower := CNFCubes.literals_lower rows each
  by_cases large : 5≤rows.length
  · omega
  have number := OR4CoreBounds.uniform_clause_minimum h q positive rows valid
  have four : rows.length=4 := by omega
  let core := RetainedCores.finiteCore rows
  obtain ⟨sub,minimal,vc⟩ := RetainedCores.finite_core_correct rows
    (OR4CoreBounds.zero_hot h rows (OR4CoreBounds.uniform_decision h q positive rows valid))
  have width : ∀ row ∈ core, row.length≤3 := fun row hr => valid.1 row (sub.subset hr)
  have size := RetainedCores.decision_bounds core vc width (by decide : 3<4)
  have proper := OR4CoreBounds.uniform_core_proper h q positive rows valid
  change core.length<rows.length at proper
  have cases : core.length=2 ∨ core.length=3 := by omega
  have slack := LayoutCosts.sublist_slack List.length 2 sub each
  change (core.map List.length).sum+2*rows.length≤(rows.map List.length).sum+2*core.length at slack
  rcases cases with two | three
  · have cost : 6≤(core.map List.length).sum := size.2.2
    omega
  · have helpers := CoreCapacity.retained_helpers_two core minimal (by omega)
    have budget := RetainedCores.literal_budget core minimal vc
    omega

/-- Private units strictly reduce occurrences and double every positive
    fiber, so the induction stays inside the same counted interface. -/
theorem uniform_occurrence_minimum (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) :
    10≤(rows.map List.length).sum := by
  have aux : ∀ cost, ∀ h q, 0<q → ∀ rows : Formula (Sum (Fin 4) (Fin h)),
      Uniform h q rows → (rows.map List.length).sum=cost → 10≤cost := by
    intro cost
    induction cost using Nat.strongRecOn with
    | ind cost ih =>
      intro h q positive rows valid size
      classical
      by_cases unit : ∃ lit, [lit] ∈ rows
      · obtain ⟨⟨var,b⟩,member⟩ := unit
        cases var with
        | inl i =>
          exact False.elim (PrivateUnit.boundary_unit_impossible (by decide : 2≤4) rows
            (OR4CoreBounds.zero_hot h rows (OR4CoreBounds.uniform_decision h q positive rows valid)) i b member)
        | inr v =>
          let residual := UnitElimination.residual (Sum.inr v) b rows
          have preserved := uniform_residual h q rows valid v b member
          have decrease := UnitElimination.literals_decrease (⟨Sum.inr v,b⟩ : Signed (Sum (Fin 4) (Fin h))) rows member
          change (residual.map List.length).sum+1≤(rows.map List.length).sum at decrease
          have smaller : (residual.map List.length).sum<cost := by omega
          have bound := ih _ smaller h (q*2) (Nat.mul_pos positive (by decide)) residual preserved rfl
          omega
      · have bound := unitfree_occurrences h q positive rows valid unit
        omega
  exact aux _ h q positive rows valid rfl

theorem uniform_size_bounds (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) :
    5≤4+h ∧ 4≤rows.length ∧ 10≤(rows.map List.length).sum := by
  have helpers := minimum_helpers h q rows positive valid
  exact ⟨by omega,OR4CoreBounds.uniform_clause_minimum h q positive rows valid,
    uniform_occurrence_minimum h q positive rows valid⟩

theorem exact_size_optimum (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h 1 rows) : 5≤4+h ∧ 4≤rows.length ∧ 10≤(rows.map List.length).sum :=
  uniform_size_bounds h 1 (by decide) rows valid

theorem strict_size_optimum (h q : Nat) (strict : 1<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) :
    6≤4+h ∧ 4≤rows.length ∧ 10≤(rows.map List.length).sum := by
  have helpers := minimum_strict_helpers h q rows strict valid
  have bound := uniform_size_bounds h q (by omega) rows valid
  exact ⟨by omega,bound.2⟩

end NPFormal.OR4Occurrence
