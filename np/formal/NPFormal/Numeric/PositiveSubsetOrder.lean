import NPFormal.Numeric.ZeroSound
import NPFormal.Numeric.AnchorPartition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveSubsetOrder
open PartitionCore

theorem weight_succ {n : Nat} (a : Fin (n+1) → Nat) (w : Fin (n+1) → Bool) :
    weight a w=(if w 0 then a 0 else 0)+weight (fun i : Fin n => a i.succ) (fun i => w i.succ) := by
  simp [weight,LinearPairs.naturalValue,List.finRange_succ,List.map_map,Function.comp_def]

theorem weight_le {n : Nat} (a : Fin n → Nat) (u v : Fin n → Bool)
    (subset : ∀ i,u i=true → v i=true) : weight a u≤weight a v := by
  induction n with
  | zero => simp [weight,LinearPairs.naturalValue]
  | succ n ih =>
    have tail := ih (fun i => a i.succ) (fun i => u i.succ) (fun i => v i.succ)
      (fun i => subset i.succ)
    rw [weight_succ,weight_succ]
    cases first : u 0 <;> cases last : v 0 <;>
      simp only [first,last,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,Nat.add_zero]
    all_goals try omega
    have bad := subset 0 first
    simp [last] at bad

theorem weight_lt {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i)
    (u v : Fin n → Bool) (subset : ∀ i,u i=true → v i=true) (different : u≠v) :
    weight a u<weight a v := by
  induction n with
  | zero =>
    exact False.elim (different (by funext i;exact Fin.elim0 i))
  | succ n ih =>
    by_cases head : u 0=v 0
    · have tails : (fun i : Fin n => u i.succ)≠(fun i => v i.succ) := by
        intro equal
        apply different
        funext i
        exact Fin.cases head (fun j => congrFun equal j) i
      have strict := ih (fun i => a i.succ) (fun i => positive i.succ)
        (fun i => u i.succ) (fun i => v i.succ) (fun i => subset i.succ) tails
      rw [weight_succ,weight_succ,head]
      omega
    · have headSubset := subset 0
      have flags : u 0=false ∧ v 0=true := by
        cases first : u 0 <;> cases last : v 0 <;> simp_all
      have tail := weight_le (fun i : Fin n => a i.succ) (fun i => u i.succ) (fun i => v i.succ)
        (fun i => subset i.succ)
      have firstPositive := positive 0
      rw [weight_succ,weight_succ,flags.1,flags.2]
      simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add]
      omega

theorem count_lt_of_false {n : Nat} (predicate : (Fin n → Bool) → Bool) (w : Fin n → Bool)
    (bad : predicate w=false) : CountCubes.count predicate<2^n := by
  have member : w∈(CanonicalColumns.columns n).values.filter (fun u => !predicate u) :=
    List.mem_filter.mpr ⟨(CanonicalColumns.columns n).complete w,by simp [bad]⟩
  have positive := List.length_pos_of_mem member
  have balance := CountCubes.count_complement predicate
  change 0<CountCubes.count (fun u => !predicate u) at positive
  omega

theorem mass_positive {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i) (nonempty : 0<n) :
    0<mass a := by
  let i : Fin n := ⟨0,nonempty⟩
  have lower := positive i
  have bound : a i≤mass a := AnchorPartition.member_le_sum _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  omega

theorem count_not_full {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i) (nonempty : 0<n) (target : Nat) :
    CountCubes.count (fun w => decide (weight a w=target))<2^n := by
  by_cases zero : target=0
  · apply count_lt_of_false _ (fun _ => true)
    have total := mass_positive a positive nonempty
    simp [AnchorCore.all_selected,zero,Nat.ne_of_gt total]
  · apply count_lt_of_false _ (fun _ => false)
    simp [ZeroSound.false_weight,Ne.symm zero]

end NPFormal.PositiveSubsetOrder
