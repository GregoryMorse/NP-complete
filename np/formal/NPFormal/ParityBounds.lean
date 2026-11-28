import NPFormal.ParitySumCell
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ParityBounds
open GadgetSubstitution MajorityClosure ParityRelations FiniteCNFSlices

abbrev Valid (h q : Nat) (rows : Formula (Fin (4+h))) : Prop := Counted Even rows (retain 4 h) q

def Decision {h : Nat} (rows : Formula (Fin (4+h))) : Prop :=
  ∀ w,Even w ↔ Projected rows (retain 4 h) w

theorem split_width {h : Nat} (rows : Formula (Fin (4+h))) (width : ∀ row∈rows,row.length≤3) :
    ∀ row∈split rows,row.length≤3 := substitution_width _ rows 3 width

theorem decision_correct {h : Nat} (rows : Formula (Fin (4+h))) (correct : Decision rows) :
    ParitySlices.Correct (split rows) := by
  constructor
  · intro w tag accepted
    apply (correct w).mpr
    refine ⟨Fin.addCases w tag,(split_truth rows w tag) ▸ accepted,?_⟩
    funext i
    simp [MajorityClosure.project,retain]
  · intro w even
    obtain ⟨target,accepted,same⟩ := (correct w).mp even
    refine ⟨fun i => target (Fin.natAdd 4 i),?_⟩
    rw [split_truth,restore_source target w same]
    exact accepted

theorem counted_uniform {h q : Nat} (rows : Formula (Fin (4+h))) (valid : Valid h q rows) :
    ParitySlices.Uniform (split rows) q := by
  intro w
  change CountCubes.count (fun tag => evaluate .cnf (split rows) (Sum.elim w tag))=_
  rw [← fiber_count]
  by_cases even : Even w
  · simpa only [even,ite_true] using valid.1 w even
  · simpa only [even,ite_false] using valid.2 w even

theorem decision_width_lower {h : Nat} (rows : Formula (Fin (4+h))) (correct : Decision rows) :
    ∃ row∈rows,3≤row.length := MajorityClosure.width_lower Even not_closed rows (retain 4 h) correct

theorem counted_width_lower {h q : Nat} (rows : Formula (Fin (4+h))) (positive : 0<q) (valid : Valid h q rows) :
    ∃ row∈rows,3≤row.length := MajorityClosure.counted_width_lower Even not_closed rows (retain 4 h) q positive valid

theorem multiplier_capacity {h q : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (positive : 0<q) (valid : Valid h q rows) : 2*q≤2^h :=
  ParitySlices.uniform_capacity (split rows) (split_width rows width) q positive (counted_uniform rows valid)

theorem decision_helper_lower {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Decision rows) : 1≤h :=
  ParitySlices.decision_helper_lower (split rows) (split_width rows width) (decision_correct rows correct)

theorem helper_lower {h q : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (positive : 0<q) (valid : Valid h q rows) : 1≤h :=
  decision_helper_lower rows width (counted_projected Even rows (retain 4 h) q positive valid)

theorem strict_helper_lower {h q : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (strict : 2≤q) (valid : Valid h q rows) : 2≤h :=
  ParitySlices.strict_helper_lower (split rows) (split_width rows width) q strict (counted_uniform rows valid)

theorem decision_pareto {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Decision rows) (budget : 4+h≤5) :
    4+h=5 ∧ 8≤rows.length ∧ 24≤(rows.map List.length).sum := by
  have lower := decision_helper_lower rows width correct
  have one : h=1 := by omega
  subst h
  have bounds := ParityCostBounds.one_helper (split rows) (split_width rows width) (decision_correct rows correct)
  have sizes := split_parameters rows
  rw [sizes.1,sizes.2] at bounds
  exact ⟨rfl,bounds⟩

theorem exact_pareto {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (valid : Valid h 1 rows) (budget : 4+h≤5) :
    4+h=5 ∧ 8≤rows.length ∧ 24≤(rows.map List.length).sum :=
  decision_pareto rows width (counted_projected Even rows (retain 4 h) 1 (by decide) valid) budget

theorem strict_pareto {h q : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (strict : 2≤q) (valid : Valid h q rows) (budget : 4+h≤6) :
    4+h=6 ∧ q=2 ∧ 8≤rows.length ∧ 24≤(rows.map List.length).sum := by
  have lower := strict_helper_lower rows width strict valid
  have two : h=2 := by omega
  subst h
  have bounds := ParityCostBounds.two_helpers (split rows) (split_width rows width) q strict (counted_uniform rows valid)
  have sizes := split_parameters rows
  rw [sizes.1,sizes.2] at bounds
  exact ⟨rfl,bounds⟩

def construction : Formula (Fin 5) := flatten ParitySumCell.construction
def strictConstruction : Formula (Fin 6) := flatten ParitySumCell.strictConstruction

theorem construction_width : ∀ row∈construction,row.length≤3 :=
  substitution_width _ ParitySumCell.construction 3 ParitySumCell.width

theorem construction_valid : Valid 1 1 construction := by
  constructor
  · intro w even
    rw [construction,flat_fiber_count]
    simpa [ParitySlices.completions,even] using ParitySumCell.uniform w
  · intro w odd
    rw [construction,flat_fiber_count]
    simpa [ParitySlices.completions,odd] using ParitySumCell.uniform w

theorem strict_valid : Valid 2 2 strictConstruction := by
  constructor
  · intro w even
    rw [strictConstruction,flat_fiber_count]
    simpa [ParitySlices.completions,even] using ParitySumCell.strict_uniform w
  · intro w odd
    rw [strictConstruction,flat_fiber_count]
    simpa [ParitySlices.completions,odd] using ParitySumCell.strict_uniform w

theorem construction_parameters : construction.length=8 ∧ (construction.map List.length).sum=24 := ⟨rfl,rfl⟩

theorem strict_construction_parameters : strictConstruction.length=8 ∧
    (strictConstruction.map List.length).sum=24 := ⟨rfl,rfl⟩

theorem strict_construction_width : ∀ row∈strictConstruction,row.length≤3 :=
  substitution_width _ ParitySumCell.strictConstruction 3
    (substitution_width _ ParitySumCell.construction 3 ParitySumCell.width)

theorem exact_optimal_at_minimum {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (valid : Valid h 1 rows) (budget : 4+h≤5) :
    5≤4+h ∧ construction.length≤rows.length ∧
      (construction.map List.length).sum≤(rows.map List.length).sum := by
  have lower := exact_pareto rows width valid budget
  change 5≤4+h ∧ 8≤rows.length ∧ 24≤(rows.map List.length).sum
  exact ⟨by omega,lower.2⟩

theorem strict_optimal_at_minimum {h q : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row∈rows,row.length≤3) (strict : 2≤q) (valid : Valid h q rows) (budget : 4+h≤6) :
    6≤4+h ∧ strictConstruction.length≤rows.length ∧
      (strictConstruction.map List.length).sum≤(rows.map List.length).sum := by
  have lower := strict_pareto rows width strict valid budget
  change 6≤4+h ∧ 8≤rows.length ∧ 24≤(rows.map List.length).sum
  exact ⟨by omega,lower.2.2⟩

theorem minimum_decision_counted (rows : Formula (Fin 5)) (width : ∀ row∈rows,row.length≤3)
    (correct : Decision (h:=1) rows) : Valid 1 1 rows := by
  have uniform := ParitySlices.minimum_decision_exact (split (b:=4) (h:=1) rows)
    (split_width (h:=1) rows width) (decision_correct (h:=1) rows correct)
  constructor
  · intro w even
    rw [fiber_count (b:=4) (h:=1) rows w]
    simpa [ParitySlices.completions,even] using uniform w
  · intro w odd
    rw [fiber_count (b:=4) (h:=1) rows w]
    simpa [ParitySlices.completions,odd] using uniform w

end NPFormal.ParityBounds
