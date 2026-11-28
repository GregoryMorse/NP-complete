import NPFormal.Numeric.PositiveSubsetOrder
import NPFormal.Numeric.MaskColumns
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.LowTargetCounts
open PartitionCore

theorem count_injection {n c : Nat} (predicate : (Fin n → Bool) → Bool)
    (color : {w : Fin n → Bool // predicate w=true} → Fin c)
    (injective : ∀ u v,color u=color v → u=v) : CountCubes.count predicate≤c := by
  let inputs := FiniteModels.filterEnumeration (MaskColumns.columns n) predicate
  have unique : (inputs.values.map color).Nodup := by
    apply List.pairwise_map.mpr
    apply inputs.nodup.imp
    intro u v different same
    exact different (injective u v same)
  have bound := unique.length_le_of_subset (l₂:=List.finRange c) (by intro i _;exact List.mem_finRange i)
  have length := PartitionCore.count_of_equiv predicate (WitnessEquiv.refl _) inputs
  have size : inputs.values.length≤c := by
    simpa only [List.length_map,List.length_finRange] using bound
  rw [← length] at size
  exact size

theorem zero_forces_false {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i)
    (w : Fin n → Bool) (accepted : weight a w=0) : w=fun _ => false := by
  by_cases equal : w=fun _ => false
  · exact equal
  · have strict := PositiveSubsetOrder.weight_lt a positive (fun _ => false) w
      (fun _ bad => by cases bad) (Ne.symm equal)
    rw [ZeroSound.false_weight,accepted] at strict
    omega

theorem count_zero {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i) :
    CountCubes.count (fun w => decide (weight a w=0))≤1 := by
  apply count_injection _ (fun _ => (0 : Fin 1))
  intro u v _
  apply Subtype.ext
  exact (zero_forces_false a positive u.val (of_decide_eq_true u.property)).trans
    (zero_forces_false a positive v.val (of_decide_eq_true v.property)).symm

theorem selected_exists {n : Nat} (a : Fin n → Nat) (w : Fin n → Bool) (accepted : weight a w=1) :
    ∃ i,w i=true := by
  apply Classical.byContradiction
  intro none
  have allFalse : w=fun _ => false := by
    funext i
    cases flag : w i
    · rfl
    · exact False.elim (none ⟨i,flag⟩)
  rw [allFalse,ZeroSound.false_weight] at accepted
  omega

def atom {n : Nat} (i : Fin n) : Fin n → Bool := fun j => decide (j=i)

theorem selected_unique {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i)
    (w : Fin n → Bool) (accepted : weight a w=1) (i : Fin n) (selected : w i=true) : w=atom i := by
  by_cases same : w=atom i
  · exact same
  · have subset : ∀ j,atom i j=true → w j=true := by
      intro j take
      have equal : j=i := of_decide_eq_true take
      subst j
      exact selected
    have nonempty : (fun _ : Fin n => false)≠atom i := by
      intro equal
      have bad := congrFun equal i
      simp [atom] at bad
    have lower := PositiveSubsetOrder.weight_lt a positive (fun _ => false) (atom i)
      (fun _ bad => by cases bad) nonempty
    have upper := PositiveSubsetOrder.weight_lt a positive (atom i) w subset (Ne.symm same)
    rw [ZeroSound.false_weight] at lower
    rw [accepted] at upper
    omega

theorem count_one {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i) :
    CountCubes.count (fun w => decide (weight a w=1))≤n := by
  classical
  let pick (w : {v : Fin n → Bool // decide (weight a v=1)=true}) : Fin n :=
    Classical.choose (selected_exists a w.val (of_decide_eq_true w.property))
  have chosen (w : {v : Fin n → Bool // decide (weight a v=1)=true}) : w.val (pick w)=true :=
    Classical.choose_spec (selected_exists a w.val (of_decide_eq_true w.property))
  have unique (w : {v : Fin n → Bool // decide (weight a v=1)=true}) : w.val=atom (pick w) :=
    selected_unique a positive w.val (of_decide_eq_true w.property) (pick w) (chosen w)
  apply count_injection _ pick
  intro u v equal
  apply Subtype.ext
  exact (unique u).trans ((congrArg (fun i : Fin n => atom i) equal).trans (unique v).symm)

end NPFormal.LowTargetCounts
