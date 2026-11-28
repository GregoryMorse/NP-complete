import SumFields
import ZeroSound
import ZeroStats
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroSum
open PartitionCore NumericILP

def description (p : SumInstance) := ZeroWeights.describe p.items

def zeroCount (p : SumInstance) : Nat := ZeroLayout.zeros (description p).pattern

def radius (p : SumInstance) : Nat := max p.target (mass p.items-p.target)

def base (p : SumInstance) : Nat := radius p+1

def tagMass (p : SumInstance) : Nat := base p*2^(zeroCount p)-base p

def output (p : SumInstance) : SumInstance :=
  SumFields.pack (ZeroLayout.expanded (description p).pattern
    (ZeroSound.base (description p).pattern p.target))
    (ZeroSound.goal (description p).pattern p.target)

def original (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p)
      {w : Fin p.n → Bool // weight (ZeroLayout.source (description p).pattern) w=p.target} :=
  ((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun _ => by
    change decide (weight p.items _=p.target)=true ↔ _
    rw [(description p).original]
    exact ⟨of_decide_eq_true,decide_eq_true⟩))

def witnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (output p)) :=
  ((original p).trans (ZeroSound.witnesses (description p).pattern p.target)).trans
    (SumFields.witnesses _ _)

def reduction : ParsimoniousReduction sumProblem sumProblem where
  map := output
  witnesses := witnesses

theorem count_eq (p : SumInstance) :
    CountCubes.count (sumTruth (output p))=CountCubes.count (sumTruth p) := by
  have counted := count_of_equiv (sumTruth (output p)) (witnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (sumTruth p))

theorem positive_items (p : SumInstance) : ∀ i,0<(output p).items i :=
  ZeroLayout.positive_expanded (description p).pattern _ (ZeroSound.base_positive _ _)

theorem zero_count (p : SumInstance) : zeroCount p=(SumNormalize.itemData p).count 0 := by
  have described := ZeroStats.original_values (description p).pattern
  rw [(description p).original] at described
  exact (ZeroStats.zero_count (description p).pattern).trans (congrArg (fun xs => xs.count 0) described.symm)

theorem zeros_le (p : SumInstance) : zeroCount p≤p.n := ZeroWeights.zeros_le (description p).pattern

theorem base_formula (p : SumInstance) : ZeroSound.base (description p).pattern p.target=base p := by
  simp only [ZeroSound.base,ZeroSound.radius,base,radius,(description p).original]

theorem tag_mass_formula (p : SumInstance) :
    ZeroLayout.tagMass (description p).pattern (ZeroSound.base (description p).pattern p.target)=tagMass p := by
  rw [ZeroSound.tag_mass_formula,base_formula]
  rfl

theorem parameters (p : SumInstance) :
    (output p).n=p.n+zeroCount p ∧
    (output p).target=p.target+tagMass p ∧
    (output p).itemBits=BinaryWidths.width
      (max (UnsignedFields.maximum (SumNormalize.itemData p))
        (if zeroCount p=0 then 0 else base p*2^(zeroCount p-1))) ∧
    (output p).targetBits=BinaryWidths.width (p.target+tagMass p) := by
  have dimension := ZeroLayout.dimension (description p).pattern
  have sourceMaximum := ZeroStats.maximum_source (description p).pattern
  rw [(description p).original] at sourceMaximum
  refine ⟨dimension,?_,?_,?_⟩
  · change ZeroSound.goal (description p).pattern p.target=_
    unfold ZeroSound.goal
    rw [tag_mass_formula]
  · change UnsignedFields.field _=_
    rw [UnsignedFields.field_eq_width_maximum,ZeroStats.maximum_expanded,ZeroStats.tag_largest_formula,
      base_formula,← sourceMaximum]
    rfl
  · change BinaryWidths.width (ZeroSound.goal (description p).pattern p.target)=_
    unfold ZeroSound.goal
    rw [tag_mass_formula]

theorem mass_formula (p : SumInstance) : mass (output p).items=mass p.items+2*tagMass p := by
  change mass (ZeroLayout.expanded (description p).pattern _)=_
  rw [ZeroWeights.mass_expanded,(description p).original,tag_mass_formula]

theorem fields_minimum (p : SumInstance) (bA bT : Nat) (positiveA : 0<bA) (positiveT : 0<bT)
    (fitA : ∀ i,(output p).items i<2^bA) (fitT : (output p).target<2^bT) :
    (output p).itemBits≤bA ∧ (output p).targetBits≤bT :=
  SumFields.fields_minimum _ _ bA bT positiveA positiveT fitA fitT

end NPFormal.ZeroSum
