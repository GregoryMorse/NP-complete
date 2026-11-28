import NPFormal.LinearPairs
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NumericILP
open GadgetSubstitution LinearPairs

structure SumInstance where
  n : Nat
  items : Fin n → Nat
  target : Nat
  itemBits : Nat
  targetBits : Nat
  itemBitsPositive : 0<itemBits
  targetBitsPositive : 0<targetBits
  itemsFit : ∀ i, items i<2^itemBits
  targetFits : target<2^targetBits

structure KnapsackInstance where
  n : Nat
  weights : Fin n → Nat
  profits : Fin n → Nat
  capacity : Nat
  goal : Nat
  weightBits : Nat
  profitBits : Nat
  capacityBits : Nat
  goalBits : Nat
  weightBitsPositive : 0<weightBits
  profitBitsPositive : 0<profitBits
  capacityBitsPositive : 0<capacityBits
  goalBitsPositive : 0<goalBits
  weightsFit : ∀ i, weights i<2^weightBits
  profitsFit : ∀ i, profits i<2^profitBits
  capacityFits : capacity<2^capacityBits
  goalFits : goal<2^goalBits

def sumTruth (p : SumInstance) (w : Fin p.n → Bool) : Bool :=
  decide (naturalValue (List.finRange p.n) p.items w=p.target)

def knapsackTruth (p : KnapsackInstance) (w : Fin p.n → Bool) : Bool :=
  decide (naturalValue (List.finRange p.n) p.weights w≤p.capacity ∧
    p.goal≤naturalValue (List.finRange p.n) p.profits w)

def sumProblem : Problem where
  Instance := SumInstance
  Witness p := Fin p.n → Bool
  valid p w := sumTruth p w=true

def knapsackProblem : Problem where
  Instance := KnapsackInstance
  Witness p := Fin p.n → Bool
  valid p w := knapsackTruth p w=true

def sumOutput (p : SumInstance) : BinaryILP.Instance := subsetSum p.items p.target
def knapsackOutput (p : KnapsackInstance) : BinaryILP.Instance :=
  knapsack p.weights p.profits p.capacity p.goal

theorem sum_semantics (p : SumInstance) (w : Fin p.n → Bool) :
    BinaryILP.accepts (sumOutput p) w ↔ sumTruth p w=true := by
  simpa only [sumOutput,sumTruth,decide_eq_true_eq] using subsetSum_semantics p.items p.target w

theorem knapsack_semantics (p : KnapsackInstance) (w : Fin p.n → Bool) :
    BinaryILP.accepts (knapsackOutput p) w ↔ knapsackTruth p w=true := by
  simpa only [knapsackOutput,knapsackTruth,decide_eq_true_eq] using
    LinearPairs.knapsack_semantics p.weights p.profits p.capacity p.goal w

def sumWitnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions BinaryILP.problem (sumOutput p)) :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => (sum_semantics p w).symm)

def knapsackWitnesses (p : KnapsackInstance) :
    WitnessEquiv (Solutions knapsackProblem p) (Solutions BinaryILP.problem (knapsackOutput p)) :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => (knapsack_semantics p w).symm)

def sumReduction : ParsimoniousReduction sumProblem BinaryILP.problem where
  map := sumOutput
  witnesses := sumWitnesses

def knapsackReduction : ParsimoniousReduction knapsackProblem BinaryILP.problem where
  map := knapsackOutput
  witnesses := knapsackWitnesses

theorem count_of_equiv {A : Type} (p : BinaryILP.Instance)
    (e : WitnessEquiv A (Solutions BinaryILP.problem p)) (inputs : Enumeration A) :
    ILPCountBounds.models p=inputs.values.length := by
  classical
  letI : BEq (Solutions BinaryILP.problem p) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions BinaryILP.problem p) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  exact (ILPCountBounds.modelEnumeration_length p).symm.trans
    (witness_count_eq e inputs (ILPCountBounds.modelEnumeration p)).symm

theorem sum_count (p : SumInstance) :
    ILPCountBounds.models (sumOutput p)=CountCubes.count (sumTruth p) := by
  have counted := count_of_equiv (sumOutput p) (sumWitnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p))
  unfold CountCubes.count
  rw [← FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (sumTruth p)]
  exact counted

theorem knapsack_count (p : KnapsackInstance) :
    ILPCountBounds.models (knapsackOutput p)=CountCubes.count (knapsackTruth p) := by
  have counted := count_of_equiv (knapsackOutput p) (knapsackWitnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (knapsackTruth p))
  unfold CountCubes.count
  rw [← FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (knapsackTruth p)]
  exact counted

def sumToKnapsack (p : SumInstance) : KnapsackInstance where
  n := p.n
  weights := p.items
  profits := p.items
  capacity := p.target
  goal := p.target
  weightBits := p.itemBits
  profitBits := p.itemBits
  capacityBits := p.targetBits
  goalBits := p.targetBits
  weightBitsPositive := p.itemBitsPositive
  profitBitsPositive := p.itemBitsPositive
  capacityBitsPositive := p.targetBitsPositive
  goalBitsPositive := p.targetBitsPositive
  weightsFit := p.itemsFit
  profitsFit := p.itemsFit
  capacityFits := p.targetFits
  goalFits := p.targetFits

theorem sumToKnapsack_truth (p : SumInstance) (w : Fin p.n → Bool) :
    knapsackTruth (sumToKnapsack p) w=sumTruth p w := by
  apply Bool.eq_iff_iff.mpr
  change decide (naturalValue (List.finRange p.n) p.items w≤p.target ∧
    p.target≤naturalValue (List.finRange p.n) p.items w)=true ↔
    decide (naturalValue (List.finRange p.n) p.items w=p.target)=true
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

def sumToKnapsackWitnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions knapsackProblem (sumToKnapsack p)) :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _
    (fun w => by change sumTruth p w=true ↔ knapsackTruth (sumToKnapsack p) w=true;rw [sumToKnapsack_truth])

def sumToKnapsackReduction : ParsimoniousReduction sumProblem knapsackProblem where
  map := sumToKnapsack
  witnesses := sumToKnapsackWitnesses

theorem sumToKnapsack_count (p : SumInstance) :
    CountCubes.count (knapsackTruth (sumToKnapsack p))=CountCubes.count (sumTruth p) := by
  exact congrArg CountCubes.count (funext (sumToKnapsack_truth p))

theorem sumToKnapsack_parameters (p : SumInstance) :
    (sumToKnapsack p).n=p.n ∧ (sumToKnapsack p).weightBits=p.itemBits ∧
    (sumToKnapsack p).profitBits=p.itemBits ∧ (sumToKnapsack p).capacityBits=p.targetBits ∧
    (sumToKnapsack p).goalBits=p.targetBits ∧ (sumToKnapsack p).capacity=p.target ∧
    (sumToKnapsack p).goal=p.target := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sum_parameters (p : SumInstance) :
    (sumOutput p).n=p.n ∧ (sumOutput p).rows.length=2 ∧
    (sumOutput p).coefficientBits=SignedWidths.fieldWidth
      (((List.finRange p.n).map (fun i => (p.items i : Int)))++
        ((List.finRange p.n).map (fun i => -(p.items i : Int)))) ∧
    (sumOutput p).rhsBits=SignedWidths.fieldWidth [(p.target : Int),-(p.target : Int)] :=
  parameters _ _ _ _

theorem knapsack_parameters (p : KnapsackInstance) :
    (knapsackOutput p).n=p.n ∧ (knapsackOutput p).rows.length=2 ∧
    (knapsackOutput p).coefficientBits=SignedWidths.fieldWidth
      (((List.finRange p.n).map (fun i => (p.weights i : Int)))++
        ((List.finRange p.n).map (fun i => -(p.profits i : Int)))) ∧
    (knapsackOutput p).rhsBits=SignedWidths.fieldWidth [(p.capacity : Int),-(p.goal : Int)] :=
  parameters _ _ _ _

theorem unsigned_signed_fits (a b : Nat) (fits : a<2^b) :
    SignedWidths.fits (a : Int) (b+1) ∧ SignedWidths.fits (-(a : Int)) (b+1) := by
  have positive := Nat.two_pow_pos b
  simp only [SignedWidths.fits,Nat.add_sub_cancel,Int.ofNat_eq_natCast]
  omega

theorem pair_width_bounds {n : Nat} (upper lower : Fin n → Nat) (ceiling floor bA bR : Nat)
    (upperFit : ∀ i, upper i<2^bA) (lowerFit : ∀ i, lower i<2^bA)
    (ceilingFit : ceiling<2^bR) (floorFit : floor<2^bR) :
    (LinearPairs.output (fun i => (upper i : Int)) (fun i => (lower i : Int)) ceiling floor).coefficientBits≤bA+1 ∧
    (LinearPairs.output (fun i => (upper i : Int)) (fun i => (lower i : Int)) ceiling floor).rhsBits≤bR+1 := by
  constructor
  · apply SignedWidths.field_minimum _ _ (by omega)
    intro z member
    rcases (BinaryILP.coefficient_member _ z).mp member with ⟨r,member,i,equal⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with first | second <;> subst r <;> subst z
    · exact (unsigned_signed_fits (upper i) bA (upperFit i)).1
    · exact (unsigned_signed_fits (lower i) bA (lowerFit i)).2
  · apply SignedWidths.field_minimum _ _ (by omega)
    intro z member
    change z∈[Int.ofNat ceiling,-Int.ofNat floor] at member
    rcases List.mem_cons.mp member with first | second
    · subst z;exact (unsigned_signed_fits ceiling bR ceilingFit).1
    · have equal := List.mem_singleton.mp second
      subst z;exact (unsigned_signed_fits floor bR floorFit).2

theorem sum_width_bounds (p : SumInstance) :
    (sumOutput p).coefficientBits≤p.itemBits+1 ∧ (sumOutput p).rhsBits≤p.targetBits+1 :=
  pair_width_bounds p.items p.items p.target p.target p.itemBits p.targetBits
    p.itemsFit p.itemsFit p.targetFits p.targetFits

theorem knapsack_width_bounds (p : KnapsackInstance) :
    (knapsackOutput p).coefficientBits≤max p.weightBits p.profitBits+1 ∧
    (knapsackOutput p).rhsBits≤max p.capacityBits p.goalBits+1 := by
  apply pair_width_bounds p.weights p.profits p.capacity p.goal
  · intro i;exact Nat.lt_of_lt_of_le (p.weightsFit i) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  · intro i;exact Nat.lt_of_lt_of_le (p.profitsFit i) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  · exact Nat.lt_of_lt_of_le p.capacityFits (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  · exact Nat.lt_of_lt_of_le p.goalFits (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

theorem sum_payload_bound (p : SumInstance) :
    BinaryILP.payload (sumOutput p)≤2*p.n*(p.itemBits+1)+2*(p.targetBits+1) := by
  rw [sumOutput,subsetSum,LinearPairs.payload]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (sum_width_bounds p).1)
    (Nat.mul_le_mul_left _ (sum_width_bounds p).2)

theorem knapsack_payload_bound (p : KnapsackInstance) :
    BinaryILP.payload (knapsackOutput p)≤
      2*p.n*(max p.weightBits p.profitBits+1)+2*(max p.capacityBits p.goalBits+1) := by
  rw [knapsackOutput,knapsack,LinearPairs.payload]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (knapsack_width_bounds p).1)
    (Nat.mul_le_mul_left _ (knapsack_width_bounds p).2)

end NPFormal.NumericILP
