import NPFormal.Numeric.LowTargetCounts
import NPFormal.Numeric.SmallOnes
import NPFormal.Numeric.SpernerFour
import NPFormal.Numeric.FreeThreeOneHot
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.FreeThreeFrontier
open PartitionCore NumericILP

theorem target_field_minimum (p : SumInstance) (positive : ∀ i,0<p.items i) (small : p.n<8)
    (many : 8≤CountCubes.count (sumTruth p)) : 2≤p.targetBits := by
  by_cases large : 2≤p.targetBits
  · exact large
  · have one : p.targetBits=1 := by have := p.targetBitsPositive;omega
    have fit := p.targetFits
    rw [one] at fit
    change p.target<2 at fit
    have cases : p.target=0 ∨ p.target=1 := by omega
    change 8≤CountCubes.count (fun w => decide (weight p.items w=p.target)) at many
    rcases cases with zero | unit
    · simp only [zero] at many
      have bound := LowTargetCounts.count_zero p.items positive
      omega
    · simp only [unit] at many
      have bound := LowTargetCounts.count_one p.items positive
      omega

def Dominates (n itemBits targetBits : Nat) (p : SumInstance) : Prop :=
  n≤p.n ∧ itemBits≤p.itemBits ∧ targetBits≤p.targetBits ∧ n*itemBits+targetBits≤SumFields.payload p

/-- No coefficient, target, helper or decoder cap occurs in this frontier. -/
theorem frontier_cover (p : SumInstance) (positive : ∀ i,0<p.items i) (q : Nat) (qPositive : 0<q)
    (counted : CountCubes.count (sumTruth p)=8*q) : Dominates 5 2 2 p ∨ Dominates 8 1 1 p := by
  by_cases small : p.n<8
  · have dimensions := SpernerFour.uniform_item_minimum p positive q qPositive counted
    have items := SmallOnes.item_field_minimum p positive small q qPositive counted
    have many : 8≤CountCubes.count (sumTruth p) := by
      rw [counted]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt qPositive)
    have target := target_field_minimum p positive small many
    exact Or.inl ⟨dimensions,items,target,Nat.add_le_add (Nat.mul_le_mul dimensions items) target⟩
  · have dimensions : 8≤p.n := by omega
    have items : 1≤p.itemBits := p.itemBitsPositive
    have target : 1≤p.targetBits := p.targetBitsPositive
    exact Or.inr ⟨dimensions,items,target,Nat.add_le_add (Nat.mul_le_mul dimensions items) target⟩

theorem five_attains : FreeThree.output.n=5 ∧ FreeThree.output.itemBits=2 ∧
    FreeThree.output.targetBits=2 ∧ SumFields.payload FreeThree.output=12 ∧
    CountCubes.count (sumTruth FreeThree.output)=8 :=
  ⟨FreeThree.parameters.1,FreeThree.parameters.2.2.1,FreeThree.parameters.2.2.2.1,
    FreeThree.parameters.2.2.2.2,FreeThree.count_eight⟩

theorem one_hot_attains : FreeThreeOneHot.output.n=8 ∧ FreeThreeOneHot.output.itemBits=1 ∧
    FreeThreeOneHot.output.targetBits=1 ∧ SumFields.payload FreeThreeOneHot.output=9 ∧
    CountCubes.count (sumTruth FreeThreeOneHot.output)=8 :=
  ⟨FreeThreeOneHot.parameters.1,FreeThreeOneHot.parameters.2.2.1,FreeThreeOneHot.parameters.2.2.2.1,
    FreeThreeOneHot.parameters.2.2.2.2,FreeThreeOneHot.count_eight⟩

theorem five_not_one_hot : ¬(5≤8 ∧ 2≤1 ∧ 2≤1) := by decide

theorem one_hot_not_five : ¬(8≤5 ∧ 1≤2 ∧ 1≤2) := by decide

end NPFormal.FreeThreeFrontier
