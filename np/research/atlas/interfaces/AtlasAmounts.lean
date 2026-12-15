import AtlasScale
import AtlasPairs
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasAmounts
open AtlasScale NumericILP PartitionCore

def sumRow (p : SumInstance) : Row p.n := ⟨p.items,p.target⟩
def partitionRow (p : PartitionSum.Instance) : Row p.n := ⟨p.items,0⟩
def weights (p : KnapsackInstance) : Row p.n := ⟨p.weights,p.capacity⟩
def profits (p : KnapsackInstance) : Row p.n := ⟨p.profits,p.goal⟩

def sum (p : SumInstance) : SumInstance :=
  let r := reduce (sumRow p)
  ⟨p.n,r.a,r.b,bits r,BinaryWidths.width r.b,UnsignedFields.positive _,
    BinaryWidths.positive _,fit r,BinaryWidths.fits _⟩

def partition (p : PartitionSum.Instance) : PartitionSum.Instance :=
  let r := reduce (partitionRow p)
  ⟨p.n,r.a,bits r,UnsignedFields.positive _,fit r,fun i => by
    have eq : divisor (partitionRow p) * r.a i = p.items i :=
      congrArg (fun t => t.a i) (recover (partitionRow p))
    have pos := p.itemsPositive i
    by_cases zero : r.a i = 0
    · rw [zero,Nat.mul_zero] at eq
      omega
    · omega⟩

def knapsack (p : KnapsackInstance) : KnapsackInstance :=
  let a := reduce (weights p)
  let b := reduce (profits p)
  ⟨p.n,a.a,b.a,a.b,b.b,bits a,bits b,BinaryWidths.width a.b,BinaryWidths.width b.b,
    UnsignedFields.positive _,UnsignedFields.positive _,BinaryWidths.positive _,
    BinaryWidths.positive _,fit a,fit b,BinaryWidths.fits _,BinaryWidths.fits _⟩

theorem sum_valid (p : SumInstance) (w : Fin p.n → Bool) :
    sumTruth (sum p) w = true ↔ sumTruth p w = true := by
  let r := sumRow p
  simp only [sumTruth,decide_eq_true_eq]
  change weight (reduce r).a w = (reduce r).b ↔ weight r.a w = r.b
  rw [← weight_eq r w,← bound_eq r]
  exact ⟨congrArg (fun v => divisor r * v),Nat.eq_of_mul_eq_mul_left (positive r)⟩

theorem partition_valid (p : PartitionSum.Instance) (w : Fin p.n → Bool) :
    truth (partition p).items w = true ↔ truth p.items w = true := by
  let r := partitionRow p
  simp only [truth,Bool.and_eq_true,raw,decide_eq_true_eq]
  apply and_congr_right
  intro _
  have mass_eq : divisor r * mass (reduce r).a = mass r.a := by
    rw [← ArithmeticScale.mass_scaled]
    exact congrArg (fun t => mass t.a) (recover r)
  change 2 * weight (reduce r).a w = mass (reduce r).a ↔ 2 * weight r.a w = mass r.a
  rw [← weight_eq r w,← mass_eq,Nat.mul_left_comm 2 (divisor r)]
  exact ⟨congrArg (fun v => divisor r * v),Nat.eq_of_mul_eq_mul_left (positive r)⟩

theorem knapsack_valid (p : KnapsackInstance) (w : Fin p.n → Bool) :
    knapsackTruth (knapsack p) w = true ↔ knapsackTruth p w = true := by
  let r := weights p
  let s := profits p
  simp only [knapsackTruth,decide_eq_true_eq]
  change (weight (reduce r).a w ≤ (reduce r).b ∧ (reduce s).b ≤ weight (reduce s).a w) ↔
    weight r.a w ≤ r.b ∧ s.b ≤ weight s.a w
  rw [← weight_eq r w,← bound_eq r,← weight_eq s w,← bound_eq s,
      Nat.mul_le_mul_left_iff (positive r),Nat.mul_le_mul_left_iff (positive s)]

def sumMap : ParsimoniousReduction sumProblem sumProblem :=
  ⟨sum,fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (sum_valid p w).symm)⟩

def partitionMap : ParsimoniousReduction PartitionSum.problem PartitionSum.problem :=
  ⟨partition,fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (partition_valid p w).symm)⟩

def knapsackMap : ParsimoniousReduction knapsackProblem knapsackProblem :=
  ⟨knapsack,fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (knapsack_valid p w).symm)⟩

def toSum := PartitionPacked.reduction.trans sumMap
def toPartition := PartitionPolicy.reduction.trans partitionMap
def toKnapsack := (PartitionPacked.reduction.trans sumToKnapsackReduction).trans knapsackMap

/-- A competitor can choose its own legal widths, including padding. -/
structure Fields {n : Nat} (r : Row n) where
  row : Row n
  same : SameRay r row
  items : Nat
  bound : Nat
  itemPos : 0 < items
  boundPos : 0 < bound
  fitItems : ∀ i, row.a i < 2 ^ items
  fitBound : row.b < 2 ^ bound

theorem widths {n : Nat} {r : Row n} (f : Fields r) :
    bits (reduce r) ≤ f.items ∧ BinaryWidths.width (reduce r).b ≤ f.bound :=
  minimum _ _ f.same _ _ f.itemPos f.boundPos f.fitItems f.fitBound

theorem sum_minimum (p : SumInstance) (f : Fields (sumRow p)) :
    (sum p).itemBits ≤ f.items ∧ (sum p).targetBits ≤ f.bound ∧
    (sum p).n * (sum p).itemBits + (sum p).targetBits ≤ p.n * f.items + f.bound :=
  ⟨(widths f).1,(widths f).2,Nat.add_le_add (Nat.mul_le_mul_left _ (widths f).1) (widths f).2⟩

theorem partition_minimum (p : PartitionSum.Instance) (f : Fields (partitionRow p)) :
    (partition p).itemBits ≤ f.items ∧ (partition p).n * (partition p).itemBits ≤ p.n * f.items :=
  ⟨(widths f).1,Nat.mul_le_mul_left _ (widths f).1⟩

theorem knapsack_minimum (p : KnapsackInstance) (a : Fields (weights p)) (b : Fields (profits p)) :
    (knapsack p).weightBits ≤ a.items ∧ (knapsack p).capacityBits ≤ a.bound ∧
    (knapsack p).profitBits ≤ b.items ∧ (knapsack p).goalBits ≤ b.bound ∧
    (knapsack p).n * ((knapsack p).weightBits + (knapsack p).profitBits) +
      (knapsack p).capacityBits + (knapsack p).goalBits ≤
      p.n * (a.items + b.items) + a.bound + b.bound :=
  ⟨(widths a).1,(widths a).2,(widths b).1,(widths b).2,
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (widths a).1 (widths b).1)) (widths a).2) (widths b).2⟩

end NPFormal.AtlasAmounts
