import FixedPathArcCounts

set_option autoImplicit false

namespace NPFormal.FixedPathArcFrontier

open HamiltonianBounds FixedPathArcMask

def keep (dropDirect : Bool) (g : FixedCyclePaths.Instance) (u v : Fin g.graph.n) : Bool :=
  decide (Kept dropDirect g u v)

def retained (dropDirect : Bool) (g : FixedCyclePaths.Instance) : List (Fin g.graph.n × Fin g.graph.n) :=
  (arcs g.graph.adjacent).filter (fun (u,v) => keep dropDirect g u v)

theorem arc_filter {n : Nat} (a mask : Fin n → Fin n → Bool) :
    arcs (fun u v => a u v && mask u v) = (arcs a).filter (fun (u,v) => mask u v) := by
  simp only [arcs,List.filter_flatMap,List.filter_map,Function.comp_def,List.filter_filter]
  congr 1
  funext u
  congr 1
  congr 1
  funext v
  cases mask u v <;> simp

private theorem trim_eq (dropDirect : Bool) (g : FixedCyclePaths.Instance) :
    trim dropDirect g = fun u v => g.graph.adjacent u v && keep dropDirect g u v := by
  funext u v
  by_cases retained : Kept dropDirect g u v <;> simp [trim,keep,retained]

theorem trim_arcs (dropDirect : Bool) (g : FixedCyclePaths.Instance) :
    arcs (trim dropDirect g) = retained dropDirect g := by
  rw [trim_eq,arc_filter]
  rfl

theorem arc_count (dropDirect : Bool) (g : FixedCyclePaths.Instance) :
    (arcs (FixedPathCycle.target dropDirect g).adjacent).length =
      if FixedPathCycle.emptyCase g then 0 else (retained dropDirect g).length+2 := by
  by_cases empty : FixedPathCycle.emptyCase g
  · rw [ite_eq_left empty,FixedPathCycle.target,ite_eq_left empty]
    rfl
  · rw [ite_eq_right empty,FixedPathCycle.target,ite_eq_right empty,FixedPathArcCounts.attached_count,trim_arcs]

private theorem member_arc {n : Nat} (a : Fin n → Fin n → Bool) (e : Fin n × Fin n)
    (member : e ∈ arcs a) : e.1 ≠ e.2 ∧ a e.1 e.2 = true := by
  rcases List.mem_flatMap.mp member with ⟨u,_,row⟩
  rcases List.mem_map.mp row with ⟨v,present,rfl⟩
  have pair := Bool.and_eq_true_iff.mp (List.mem_filter.mp present).2
  exact ⟨bne_iff_ne.mp pair.1,pair.2⟩

private theorem compare_filter {A : Type} (xs : List A) (a b : A → Bool)
    (covers : ∀ x ∈ xs, a x = true → b x = true) :
    (xs.filter a).length ≤ (xs.filter b).length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have smaller := ih (fun y present => covers y (List.mem_cons_of_mem _ present))
    cases decided : a x <;> cases kept : b x
    · simpa [decided,kept] using smaller
    · simp [decided,kept]
      omega
    · have impossible := covers x (by simp) decided
      rw [kept] at impossible
      contradiction
    · simp [decided,kept]
      exact smaller

/-- In the fixed-label fresh-vertex class, every uniform decision-complete
mask keeps the certified surviving arcs on every input. -/
theorem arc_minimum (g : FixedCyclePaths.Instance) (large : 1 < g.graph.n)
    (apart : g.start ≠ g.finish) (mask : Fin g.graph.n → Fin g.graph.n → Bool)
    (complete : FixedPathArcMinimum.DecisionComplete g mask) :
    (arcs (FixedPathCycle.target true g).adjacent).length ≤
      (arcs (FixedPathArcMinimum.masked g g.graph.adjacent mask).adjacent).length := by
  have possible : ¬ FixedPathCycle.emptyCase g := fun bad => apart bad.2
  rw [arc_count,ite_eq_right possible,FixedPathArcMinimum.masked,FixedPathArcCounts.attached_count,arc_filter]
  apply Nat.add_le_add_right
  exact compare_filter (arcs g.graph.adjacent) _ _ (by
    rintro ⟨u,v⟩ present selected
    have noLoop := (member_arc g.graph.adjacent (u,v) present).1
    exact FixedPathArcMinimum.retained_forced g large apart mask complete u v noLoop
      (of_decide_eq_true selected))

end NPFormal.FixedPathArcFrontier
