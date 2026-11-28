import NPFormal.UnitRHSEqualityCore
import NPFormal.ProjectedILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.UnitRHSEquality
open BinaryILP

def truth {n : Nat} (coefficient : Fin n → Int) (target : Int) (w : Fin n → Bool) : Bool :=
  decide (IntegerSums.dot (List.finRange n) coefficient w=target)

def output {n : Nat} (coefficient : Fin n → Int) (target : Int) : Instance :=
  pack (n+1) [⟨Fin.lastCases (-target) coefficient,0⟩,
    ⟨Fin.lastCases (target-1) (fun i => -coefficient i),-1⟩]

theorem semantics {n : Nat} (coefficient : Fin n → Int) (target : Int)
    (w : Fin n → Bool) (tag : Bool) :
    accepts (output coefficient target) (Fin.lastCases tag w) ↔ truth coefficient target w=true ∧ tag=true := by
  change (decide ((⟨Fin.lastCases (-target) coefficient,0⟩ : Row (n+1)).lhs (Fin.lastCases tag w)≤0) &&
    (decide ((⟨Fin.lastCases (target-1) (fun i => -coefficient i),-1⟩ : Row (n+1)).lhs (Fin.lastCases tag w)≤ -1) && true))=true ↔ _
  simp only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,Row.lhs,ProjectedILP.dot_last,
    Fin.lastCases_castSucc,Fin.lastCases_last,LinearPairs.dot_neg]
  rw [UnitRHSEqualityCore.characterization]
  simp only [truth,decide_eq_true_eq]

def extension {n : Nat} (predicate : (Fin n → Bool) → Bool) :
    WitnessEquiv {w : Fin n → Bool // predicate w=true}
      {pair : Bool × (Fin n → Bool) // pair.1=true ∧ predicate pair.2=true} where
  encode source := ⟨(true,source.val),⟨rfl,source.property⟩⟩
  decode target := ⟨target.val.2,target.property.2⟩
  decode_encode source := rfl
  encode_decode target := by
    apply Subtype.ext
    apply Prod.ext
    · exact target.property.1.symm
    · rfl

def witnesses {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    WitnessEquiv {w : Fin n → Bool // truth coefficient target w=true}
      (Solutions problem (output coefficient target)) :=
  (extension (truth coefficient target)).trans
    ((CanonicalColumns.appendBit n).restrict _ _ (fun source => by
      simpa only [and_comm,problem,CanonicalColumns.appendBit] using
        (semantics coefficient target source.2 source.1).symm))

theorem encode_value {n : Nat} (coefficient : Fin n → Int) (target : Int)
    (w : {w : Fin n → Bool // truth coefficient target w=true}) :
    ((witnesses coefficient target).encode w).val=Fin.lastCases true w.val := rfl

theorem count_eq {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    ILPCountBounds.models (output coefficient target)=CountCubes.count (truth coefficient target) := by
  have counted := NumericILP.count_of_equiv (output coefficient target) (witnesses coefficient target)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (truth coefficient target))
  unfold CountCubes.count
  rw [← FiniteModels.filterEnumeration_length (CanonicalColumns.columns n) (truth coefficient target)]
  exact counted

def baseBits {n : Nat} (coefficient : Fin n → Int) : Nat :=
  SignedWidths.fieldWidth (((List.finRange n).map coefficient)++
    ((List.finRange n).map (fun i => -coefficient i)))

theorem parameters {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    (output coefficient target).n=n+1 ∧ (output coefficient target).rows.length=2 ∧
    (output coefficient target).coefficientBits=SignedWidths.fieldWidth
      (((List.finRange n).map coefficient)++[-target]++
        ((List.finRange n).map (fun i => -coefficient i))++[target-1]) ∧
    (output coefficient target).rhsBits=1 := by
  simp [output,pack,coefficientData,rhsData,List.finRange_succ_last,List.map_map,Function.comp_def,
    SignedWidths.fieldWidth,SignedWidths.zero_width,SignedWidths.minus_one_width]

theorem coefficient_bits {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    (output coefficient target).coefficientBits=max (baseBits coefficient) (SignedWidths.width (-target)) := by
  rw [(parameters coefficient target).2.2.1]
  simp only [baseBits,SignedWidths.field_append,SignedWidths.field_singleton,UnitRHSEqualityCore.helper_width]
  simp [Nat.max_assoc,Nat.max_left_comm,Nat.max_comm]
  omega

theorem appended_row_nonzeros {n : Nat} (coefficient : Fin n → Int) (tag rhs : Int) :
    rowNonzeros (⟨Fin.lastCases tag coefficient,rhs⟩ : Row (n+1))=
      ((List.finRange n).filter (fun i => decide (coefficient i≠0))).length+
        (if tag=0 then 0 else 1) := by
  by_cases zero : tag=0 <;>
    simp [rowNonzeros,List.finRange_succ_last,List.filter_map,List.filter_append,List.map_map,
      Function.comp_def,List.filter_cons,List.filter_nil,zero]

theorem nonzeros {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    BinaryILP.nonzeros (output coefficient target)=
      2*((List.finRange n).filter (fun i => decide (coefficient i≠0))).length+
        (if target=0 then 0 else 1)+(if target=1 then 0 else 1) := by
  change rowNonzeros (⟨Fin.lastCases (-target) coefficient,0⟩ : Row (n+1))+
    (rowNonzeros (⟨Fin.lastCases (target-1) (fun i => -coefficient i),-1⟩ : Row (n+1))+0)=_
  rw [appended_row_nonzeros,appended_row_nonzeros]
  have same : (fun i : Fin n => decide (-coefficient i≠0))=(fun i => decide (coefficient i≠0)) := by
    funext i;simp
  rw [same]
  have neg : (-target=0) ↔ target=0 := by omega
  have shifted : (target-1=0) ↔ target=1 := by omega
  simp only [neg,shifted]
  omega

theorem payload {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    BinaryILP.payload (output coefficient target)=
      2*(n+1)*max (baseBits coefficient) (SignedWidths.width (-target))+2 := by
  simp only [BinaryILP.payload,(parameters coefficient target).1,(parameters coefficient target).2.1,
    coefficient_bits,(parameters coefficient target).2.2.2,Nat.mul_one]
  rw [Nat.mul_comm (n+1) 2]

def sumOutput (p : NumericILP.SumInstance) : Instance :=
  output (fun i => (p.items i : Int)) p.target

theorem sum_truth (p : NumericILP.SumInstance) (w : Fin p.n → Bool) :
    truth (fun i => (p.items i : Int)) p.target w=NumericILP.sumTruth p w := by
  apply Bool.eq_iff_iff.mpr
  simp only [truth,NumericILP.sumTruth,decide_eq_true_eq]
  rw [← LinearPairs.naturalValue_int]
  omega

def sumWitnesses (p : NumericILP.SumInstance) :
    WitnessEquiv (Solutions NumericILP.sumProblem p) (Solutions problem (sumOutput p)) :=
  ((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    change NumericILP.sumTruth p w=true ↔ truth (fun i => (p.items i : Int)) p.target w=true
    rw [sum_truth])).trans (witnesses (fun i => (p.items i : Int)) p.target)

def sumReduction : ParsimoniousReduction NumericILP.sumProblem problem where
  map := sumOutput
  witnesses := sumWitnesses

theorem sum_count (p : NumericILP.SumInstance) :
    ILPCountBounds.models (sumOutput p)=CountCubes.count (NumericILP.sumTruth p) := by
  rw [sumOutput,count_eq]
  exact congrArg CountCubes.count (funext (sum_truth p))

theorem base_sum_bound (p : NumericILP.SumInstance) :
    baseBits (fun i => (p.items i : Int))≤p.itemBits+1 := by
  have same : baseBits (fun i => (p.items i : Int))=(NumericILP.sumOutput p).coefficientBits := by
    simp [baseBits,NumericILP.sumOutput,LinearPairs.subsetSum,LinearPairs.output,pack,coefficientData]
  rw [same]
  exact (NumericILP.sum_width_bounds p).1

theorem sum_width_bound (p : NumericILP.SumInstance) :
    (sumOutput p).coefficientBits≤max p.itemBits p.targetBits+1 := by
  change (output (fun i => (p.items i : Int)) (p.target : Int)).coefficientBits≤_
  rw [coefficient_bits]
  have source := base_sum_bound p
  have helper := SignedWidths.minimum (-(p.target : Int)) (p.targetBits+1) (by omega)
    (NumericILP.unsigned_signed_fits p.target p.targetBits p.targetFits).2
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem sum_payload_bound (p : NumericILP.SumInstance) :
    BinaryILP.payload (sumOutput p)≤2*(p.n+1)*(max p.itemBits p.targetBits+1)+2 := by
  change BinaryILP.payload (output (fun i => (p.items i : Int)) (p.target : Int))≤_
  rw [payload]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  simpa only [sumOutput,coefficient_bits] using sum_width_bound p

end NPFormal.UnitRHSEquality
