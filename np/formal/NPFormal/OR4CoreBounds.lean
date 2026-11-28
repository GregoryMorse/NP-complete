import NPFormal.OR4Bounds
import NPFormal.RetainedCores
import NPFormal.UniformPorts
import NPFormal.OR4CoreGeometry
set_option linter.unusedSimpArgs false
namespace NPFormal.OR4CoreBounds
open GadgetSubstitution OR4Bounds

def Decision (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h))) : Prop :=
  (∀ row ∈ rows, row.length≤3) ∧ ∀ a, (0<count h rows a) ↔ source a=true

theorem zero_hot (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Decision h rows) : RetainedCores.ZeroHot rows := by
  constructor
  · intro y
    have emptyCount : count h rows (fun _ => false)=0 := by
      have no : ¬0<count h rows (fun _ => false) := by
        intro h
        have yes := (valid.2 _).mp h
        simp [source] at yes
      omega
    have empty : ((CanonicalColumns.columns h).values.filter
        (fun y => evaluate .cnf rows (Sum.elim (fun _ => false) y)))=[] :=
      List.length_eq_zero_iff.mp emptyCount
    have no : evaluate .cnf rows (Sum.elim (fun _ => false) y)≠true := by
      intro yes
      have member : y ∈ (CanonicalColumns.columns h).values.filter
          (fun y => evaluate .cnf rows (Sum.elim (fun _ => false) y)) :=
        List.mem_filter.mpr ⟨(CanonicalColumns.columns h).complete y,yes⟩
      rw [empty] at member
      simp at member
    simpa [MinimalCores.accepts,RetainedCores.zeroHolds,RetainedCores.value,evaluate] using no
  · intro j
    have pos := (valid.2 (fun i => i==j)).mpr (source_hot j)
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos pos
    have accepted := (List.mem_filter.mp hy).2
    exact ⟨y,accepted⟩

theorem uniform_decision (h q : Nat) (positive : 0<q) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h q rows) : Decision h rows := by
  refine ⟨valid.1,?_⟩
  intro a
  rw [valid.2 a]
  cases hs : source a <;> simp [hs,positive]

/-- Matching lower coordinates for every decision-only retained-port OR4
    implementation, with any finite number of helpers. -/
theorem decision_size_optimum (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Decision h rows) :
    5≤4+h ∧ 2≤rows.length ∧ 6≤(rows.map List.length).sum := by
  have bound := RetainedCores.decision_bounds rows (zero_hot h rows valid) valid.1 (by decide : 3<4)
  exact ⟨by omega,bound.2⟩

theorem decision_checked : (CanonicalColumns.columns 4).values.all (fun a =>
    decide ((0<count 1 decisionRows a) ↔ source a=true))=true := by decide +kernel

theorem decision_valid : Decision 1 decisionRows := by
  refine ⟨by decide,?_⟩
  intro a
  exact of_decide_eq_true (List.all_eq_true.mp decision_checked a ((CanonicalColumns.columns 4).complete a))

theorem decision_parameters : decisionRows.length=2 ∧ (decisionRows.map List.length).sum=6 := by decide

/-- Every positive uniform construction has a minimal zero-core satisfying
    the two-active-helper bound whenever it has at most three clauses. -/
theorem uniform_small_core (h q : Nat) (positive : 0<q) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h q rows) (few : rows.length≤3) :
    ∃ core, core.Sublist rows ∧ MinimalCores.Minimal RetainedCores.zeroHolds core ∧
      RetainedCores.ZeroHot core ∧ RetainedCores.helperCount core≤2 := by
  let core := RetainedCores.finiteCore rows
  obtain ⟨sub,minimal,vc⟩ := RetainedCores.finite_core_correct rows
    (zero_hot h rows (uniform_decision h q positive rows valid))
  have width : ∀ row ∈ core, row.length≤3 := fun row hr => valid.1 row (sub.subset hr)
  have short : core.length≤3 := Nat.le_trans sub.length_le few
  exact ⟨core,sub,minimal,vc,RetainedCores.or4_three_core_helpers core minimal vc width short⟩

theorem uniform_nonnegative_impossible (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows)
    (nonnegative : UniformPorts.Nonnegative rows) : False := by
  apply UniformPorts.no_uniform rows (by decide : 3<4) valid.1 positive nonnegative
  · intro y
    simpa [MinimalCores.accepts,RetainedCores.zeroHolds,RetainedCores.value,evaluate] using
      (zero_hot h rows (uniform_decision h q positive rows valid)).1 y
  · change count h rows (fun _ => true)=q
    simpa [source] using valid.2 (fun _ => true)
  · intro j
    change count h rows (fun i => i==j)=q
    simpa [source_hot] using valid.2 (fun i => i==j)

theorem uniform_not_minimal (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) :
    ¬MinimalCores.Minimal RetainedCores.zeroHolds rows := by
  intro minimal
  exact uniform_nonnegative_impossible h q positive rows valid (UniformPorts.core_nonnegative rows minimal)

theorem uniform_negative_port (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) :
    ∃ row ∈ rows, ∃ lit ∈ row, ∃ j : Fin 4, lit.var=Sum.inl j ∧ lit.positive=false := by
  classical
  apply Classical.byContradiction
  intro no
  apply uniform_nonnegative_impossible h q positive rows valid
  intro row hr lit hl j var
  cases hp : lit.positive with
  | true => rfl
  | false => exact False.elim (no ⟨row,hr,lit,hl,j,var,hp⟩)

theorem uniform_core_proper (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) :
    (RetainedCores.finiteCore rows).length<rows.length := by
  obtain ⟨sub,minimal,_⟩ := RetainedCores.finite_core_correct rows
    (zero_hot h rows (uniform_decision h q positive rows valid))
  have no : (RetainedCores.finiteCore rows).length≠rows.length := by
    intro size
    have same := sub.eq_of_length size
    exact uniform_not_minimal h q positive rows valid (same ▸ minimal)
  have le := sub.length_le
  omega

theorem uniform_three_core_shape (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) (few : rows.length≤3) :
    (RetainedCores.finiteCore rows).length=2 ∧ RetainedCores.helperCount (RetainedCores.finiteCore rows)=1 ∧
      ((RetainedCores.finiteCore rows).map List.length).sum=6 := by
  obtain ⟨sub,minimal,vc⟩ := RetainedCores.finite_core_correct rows
    (zero_hot h rows (uniform_decision h q positive rows valid))
  have width : ∀ row ∈ RetainedCores.finiteCore rows, row.length≤3 := fun row hr => valid.1 row (sub.subset hr)
  have hp := RetainedCores.core_helper_positive _ minimal vc width (by decide : 3<4)
  have budget := RetainedCores.literal_budget _ minimal vc
  have slots := SupportCompression.literals_le_width _ width
  have proper := uniform_core_proper h q positive rows valid
  omega

theorem almost_source : ∀ j : Fin 4, source (fun i => i != j)=true := by decide +kernel

/-- The full all-helper four-clause minimum for every positive uniform
    count factor, without normalizing helper variables or enumerating cores. -/
theorem uniform_clause_minimum (h q : Nat) (positive : 0<q)
    (rows : Formula (Sum (Fin 4) (Fin h))) (valid : Uniform h q rows) : 4≤rows.length := by
  classical
  apply Nat.le_of_not_gt
  intro few
  have small : rows.length≤3 := by omega
  let core := RetainedCores.finiteCore rows
  obtain ⟨sub,minimal,vc⟩ := RetainedCores.finite_core_correct rows
    (zero_hot h rows (uniform_decision h q positive rows valid))
  have shape := uniform_three_core_shape h q positive rows valid small
  have proper := uniform_core_proper h q positive rows valid
  obtain ⟨front,extra,back,coreEq,rowsEq⟩ := MinimalCores.one_extra sub (by omega)
  obtain ⟨row,hr,lit,hl,j,var,sign⟩ := uniform_negative_port h q positive rows valid
  have outside : row ∉ core := by
    intro member
    have yes := RetainedCores.no_negative_port core minimal row member lit hl j var
    rw [sign] at yes
    contradiction
  have same : row=extra := by
    have membership : row ∈ front ∨ row=extra ∨ row ∈ back := by simpa [rowsEq] using hr
    rcases membership with left | eq | right
    · exact False.elim (outside (by simp [core,coreEq,left]))
    · exact eq
    · exact False.elim (outside (by simp [core,coreEq,right]))
  have all (y : Fin h → Bool) : evaluate .cnf rows (Sum.elim (fun i => i != j) y)=true := by
    have coreSat := OR4CoreGeometry.almost_full core minimal vc shape.1
      (fun r hm => valid.1 r (sub.subset hm)) j y
    apply List.all_eq_true.mpr
    intro r member
    have membership : r ∈ front ∨ r=extra ∨ r ∈ back := by simpa [rowsEq] using member
    rcases membership with left | eq | right
    · exact List.all_eq_true.mp coreSat r (by simp [core,coreEq,left])
    · subst r
      apply List.any_eq_true.mpr
      refine ⟨lit.eval (Sum.elim (fun i => i != j) y),List.mem_map.mpr ⟨lit,same ▸ hl,rfl⟩,?_⟩
      simp [Signed.eval,var,sign]
    · exact List.all_eq_true.mp coreSat r (by simp [core,coreEq,right])
  have capacity : count h rows (fun i => i != j)=2^h := by
    unfold count
    rw [List.filter_eq_self.mpr (fun y _ => all y),CanonicalColumns.columns_length]
  have uniform : count h rows (fun i => i != j)=q := by simpa [almost_source] using valid.2 (fun i => i != j)
  have factor : q=2^h := uniform.symm.trans capacity
  apply WidthObstruction.full_capacity_impossible 4 h 3 (by decide) rows valid.1 (zero_rejected h q rows valid)
  intro j
  change count h rows (fun i => i==j)=2^h
  simpa [source_hot,factor] using valid.2 (fun i => i==j)

end NPFormal.OR4CoreBounds
