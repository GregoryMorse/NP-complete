import RankKnapsack
import ILPFreePrefix
import NPFormal.CountedProjection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.KnapsackDisjoint
open PartitionCore (weight)
open NumericILP (KnapsackInstance knapsackProblem knapsackTruth)

structure Layout where
  weighted : Nat
  profitable : Nat
  free : Nat
  capacity : Nat
  goal : Nat

def wordSplit (a b : Nat) :
    WitnessEquiv (Fin (a+b) → Bool) ((Fin a → Bool) × (Fin b → Bool)) where
  encode w := (fun i => w (i.castAdd b),fun i => w (i.natAdd a))
  decode w := Fin.addCases w.1 w.2
  decode_encode w := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.addCases_left,Fin.addCases_right]
  encode_decode w := by
    apply Prod.ext <;> funext i <;> simp only [Fin.addCases_left,Fin.addCases_right]

def blocks (l : Layout) :=
  (wordSplit (l.weighted+l.profitable) l.free).trans
    ((wordSplit l.weighted l.profitable).product (WitnessEquiv.refl (Fin l.free → Bool)))

def weightBlock {n : Nat} (w : Fin n → Bool) : Nat := weight (fun _ => 1) w

def leftPredicate (l : Layout) (w : Fin l.weighted → Bool) : Bool :=
  decide (weightBlock w≤l.capacity)

def rightPredicate (l : Layout) (w : Fin l.profitable → Bool) : Bool :=
  decide (l.goal≤weightBlock w)

def emit (l : Layout) : KnapsackInstance where
  n := (l.weighted+l.profitable)+l.free
  weights := Fin.addCases (Fin.addCases (fun _ => 1) (fun _ => 0)) (fun _ => 0)
  profits := Fin.addCases (Fin.addCases (fun _ => 0) (fun _ => 1)) (fun _ => 0)
  capacity := l.capacity
  goal := l.goal
  weightBits := 1
  profitBits := 1
  capacityBits := BinaryWidths.width l.capacity
  goalBits := BinaryWidths.width l.goal
  weightBitsPositive := by decide
  profitBitsPositive := by decide
  capacityBitsPositive := BinaryWidths.positive _
  goalBitsPositive := BinaryWidths.positive _
  weightsFit i := by
    refine Fin.addCases (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) (fun j => ?_) i <;>
      simp [Fin.addCases_left,Fin.addCases_right]
  profitsFit i := by
    refine Fin.addCases (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) (fun j => ?_) i <;>
      simp [Fin.addCases_left,Fin.addCases_right]
  capacityFits := BinaryWidths.fits _
  goalFits := BinaryWidths.fits _

theorem weight_parts {a b : Nat} (l : Fin a → Nat) (r : Fin b → Nat) (w : Fin (a+b) → Bool) :
    weight (Fin.addCases l r) w=
      weight l (fun i => w (i.castAdd b))+weight r (fun i => w (i.natAdd a)) := by
  unfold weight LinearPairs.naturalValue
  rw [ILPFreePrefix.finRange_parts]
  simp [List.map_append,List.map_map,Function.comp_def,Fin.addCases_left,Fin.addCases_right,List.sum_append]

theorem no_weight {n : Nat} (w : Fin n → Bool) : weight (fun _ => 0) w=0 := by
  unfold weight LinearPairs.naturalValue
  have zero : ∀ i : Fin n, (if w i then (0 : Nat) else 0)=0 := by intro i; split <;> rfl
  simp [zero,List.map_const',List.sum_replicate_nat]

theorem valid (l : Layout) (w : Fin ((l.weighted+l.profitable)+l.free) → Bool) :
    knapsackTruth (emit l) w=true ↔
      leftPredicate l ((blocks l).encode w).1.1=true ∧ rightPredicate l ((blocks l).encode w).1.2=true := by
  change decide (weight (Fin.addCases (Fin.addCases (fun _ => 1) (fun _ => 0)) (fun _ => 0)) w≤l.capacity ∧
    l.goal≤weight (Fin.addCases (Fin.addCases (fun _ => 0) (fun _ => 1)) (fun _ => 0)) w)=true ↔ _
  simp only [leftPredicate,rightPredicate,decide_eq_true_eq]
  rw [weight_parts,weight_parts,weight_parts,weight_parts]
  simp only [no_weight,Nat.add_zero,Nat.zero_add,weightBlock,blocks,
    wordSplit,WitnessEquiv.trans,WitnessEquiv.product]

def models (l : Layout) :
    WitnessEquiv (Solutions knapsackProblem (emit l))
      (({w // leftPredicate l w=true} × {w // rightPredicate l w=true}) × (Fin l.free → Bool)) :=
  ((blocks l).restrict (fun w => knapsackTruth (emit l) w=true)
    (fun w => leftPredicate l w.1.1=true ∧ rightPredicate l w.1.2=true) (valid l)).trans {
    encode w := ((⟨w.val.1.1,w.property.1⟩,⟨w.val.1.2,w.property.2⟩),w.val.2)
    decode w := ⟨((w.1.1.val,w.1.2.val),w.2),w.1.1.property,w.1.2.property⟩
    decode_encode _ := rfl
    encode_decode _ := rfl
  }

def keptMasks (n : Nat) (p : (Fin n → Bool) → Bool) :=
  FiniteModels.filterEnumeration (finEnumeration (2^n)) (fun k => p ((BitCodes.equivalence n).decode k))

def maskCode (n : Nat) (p : (Fin n → Bool) → Bool) :
    WitnessEquiv (Fin (keptMasks n p).values.length) {w // p w=true} :=
  (keptMasks n p).index.symm.trans
    ((BitCodes.equivalence n).symm.restrict _ _ (fun _ => Iff.rfl))

def weightChoices (l : Layout) : Nat := (keptMasks l.weighted (leftPredicate l)).values.length
def profitChoices (l : Layout) : Nat := (keptMasks l.profitable (rightPredicate l)).values.length
def size (l : Layout) : Nat := weightChoices l*profitChoices l*2^l.free

def rank (l : Layout) (live : 0<profitChoices l) :
    WitnessEquiv (Fin (size l)) (Solutions knapsackProblem (emit l)) :=
  let constrained := (WitnessEquiv.finProduct (weightChoices l) (profitChoices l) live).symm.trans
    ((maskCode l.weighted (leftPredicate l)).product (maskCode l.profitable (rightPredicate l)))
  (WitnessEquiv.finProduct _ (2^l.free) (Nat.two_pow_pos _)).symm.trans
    ((constrained.product ((BitCodes.equivalence l.free).symm)).trans (models l).symm)

end NPFormal.KnapsackDisjoint
