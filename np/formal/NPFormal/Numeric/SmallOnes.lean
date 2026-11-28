import NPFormal.Numeric.SumFields
import NPFormal.Numeric.BooleanBranches
import NPFormal.Numeric.PositiveSubsetOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace NPFormal.SmallOnes
open PartitionCore NumericILP

theorem selected_bound {n : Nat} (w : Fin n → Bool) : weight (fun _ => 1) w≤n := by
  have bound := PartitionSum.bounded_sum (List.finRange n) (fun i => if w i then 1 else 0) 1
    (by intro i _;split <;> omega)
  change ((List.finRange n).map (fun i => if w i then 1 else 0)).sum≤n
  simpa only [List.length_finRange,Nat.mul_one] using bound

theorem target_bound (n target : Nat)
    (many : 0<CountCubes.count (fun w : Fin n → Bool => decide (weight (fun _ => 1) w=target))) : target≤n := by
  by_cases fits : target≤n
  · exact fits
  · have zero := (BooleanBranches.count_zero_iff
      (fun w : Fin n → Bool => decide (weight (fun _ => 1) w=target))).mpr (by
        intro w good
        have equal := of_decide_eq_true good
        have bound := selected_bound w
        omega)
    omega

def binomial : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,target+1 => binomial n (target+1)+binomial n target

theorem binomial_zero (n : Nat) : binomial n 0=1 := by cases n <;> rfl

theorem head_false {n : Nat} (w : Fin n → Bool) :
    weight (fun _ : Fin (n+1) => 1) (Fin.cases false w)=weight (fun _ => 1) w := by
  rw [PositiveSubsetOrder.weight_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,ite_false,Nat.zero_add]

theorem head_true {n : Nat} (w : Fin n → Bool) :
    weight (fun _ : Fin (n+1) => 1) (Fin.cases true w)=1+weight (fun _ => 1) w := by
  rw [PositiveSubsetOrder.weight_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,ite_true]

theorem count_binomial (n target : Nat) :
    CountCubes.count (fun w : Fin n → Bool => decide (weight (fun _ => 1) w=target))=binomial n target := by
  induction n generalizing target with
  | zero =>
    cases target with
    | zero => decide
    | succ target => simp [CountCubes.count,CanonicalColumns.columns,weight,LinearPairs.naturalValue,binomial]
  | succ n ih =>
    rw [BooleanBranches.count_head]
    have first : (fun w : Fin n → Bool => decide (weight (fun _ => 1) (Fin.cases false w)=target))=
        (fun w => decide (weight (fun _ => 1) w=target)) := by
      funext w
      rw [head_false]
    rw [first]
    cases target with
    | zero =>
      have last : (fun w : Fin n → Bool => decide (weight (fun _ => 1) (Fin.cases true w)=0))=
          (fun _ => false) := by
        funext w
        rw [head_true]
        simp
      rw [last,CountCubes.count_false,ih 0,binomial_zero,binomial_zero]
    | succ target =>
      have last : (fun w : Fin n → Bool => decide (weight (fun _ => 1) (Fin.cases true w)=target+1))=
          (fun w => decide (weight (fun _ => 1) w=target)) := by
        funext w
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        rw [head_true]
        omega
      rw [last,ih (target+1),ih target]
      rfl

theorem small_binomials_not_multiple : ∀ n : Fin 8,∀ target : Fin (n.val+1),
    binomial n.val target.val%8≠0 := by decide

theorem small_counts_not_multiple (n : Fin 8) (target : Fin (n.val+1)) :
    CountCubes.count (fun w : Fin n.val → Bool => decide (weight (fun _ => 1) w=target.val))%8≠0 := by
  rw [count_binomial]
  exact small_binomials_not_multiple n target

theorem unit_items (p : SumInstance) (positive : ∀ i,0<p.items i) (one : p.itemBits=1) :
    p.items=fun _ => 1 := by
  funext i
  have fit := p.itemsFit i
  rw [one] at fit
  change p.items i<2 at fit
  have lower := positive i
  omega

theorem item_field_minimum (p : SumInstance) (positive : ∀ i,0<p.items i) (small : p.n<8)
    (q : Nat) (qPositive : 0<q) (counted : CountCubes.count (sumTruth p)=8*q) : 2≤p.itemBits := by
  by_cases large : 2≤p.itemBits
  · exact large
  · have one : p.itemBits=1 := by have := p.itemBitsPositive;omega
    have items := unit_items p positive one
    have asOnes : CountCubes.count (sumTruth p)=
        CountCubes.count (fun w : Fin p.n → Bool => decide (weight (fun _ => 1) w=p.target)) := by
      change CountCubes.count (fun w => decide (weight p.items w=p.target))=_
      rw [items]
    have many : 0<CountCubes.count (fun w : Fin p.n → Bool => decide (weight (fun _ => 1) w=p.target)) := by
      rw [← asOnes,counted]
      exact Nat.mul_pos (by decide) qPositive
    have target := target_bound p.n p.target many
    have forbidden := small_counts_not_multiple ⟨p.n,small⟩ ⟨p.target,by change p.target<p.n+1;omega⟩
    have identity := congrArg (fun count => count%8) (counted.symm.trans asOnes)
    have zero : (8*q)%8=0 := by simp
    exact False.elim (forbidden (identity.symm.trans zero))

end NPFormal.SmallOnes
