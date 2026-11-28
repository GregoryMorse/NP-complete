import NPFormal.UnitRHSEquality
import NPFormal.ILPFreeBit
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.UnitRHSStrict
open BinaryILP

def output {n : Nat} (coefficient : Fin n → Int) (target : Int) : Instance :=
  ILPFreeBit.output (UnitRHSEquality.output coefficient target)

def witnesses {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    WitnessEquiv ({w : Fin n → Bool // UnitRHSEquality.truth coefficient target w=true} × Bool)
      (Solutions problem (output coefficient target)) :=
  ((UnitRHSEquality.witnesses coefficient target).product (WitnessEquiv.refl Bool)).trans
    (ILPFreeBit.witnesses (UnitRHSEquality.output coefficient target))

theorem encode_value {n : Nat} (coefficient : Fin n → Int) (target : Int)
    (source : {w : Fin n → Bool // UnitRHSEquality.truth coefficient target w=true}) (tag : Bool) :
    ((witnesses coefficient target).encode (source,tag)).val=
      Fin.lastCases tag (Fin.lastCases true source.val) := rfl

theorem count_factor {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    ILPCountBounds.models (output coefficient target)=CountCubes.count (UnitRHSEquality.truth coefficient target)*2 := by
  rw [output,ILPFreeBit.count_factor,UnitRHSEquality.count_eq]

theorem count_division {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    ILPCountBounds.models (output coefficient target)/2=CountCubes.count (UnitRHSEquality.truth coefficient target) := by
  rw [count_factor]
  omega

theorem parameters {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    (output coefficient target).n=n+2 ∧ (output coefficient target).rows.length=2 ∧
    BinaryILP.nonzeros (output coefficient target)=BinaryILP.nonzeros (UnitRHSEquality.output coefficient target) ∧
    (output coefficient target).coefficientBits=
      max (UnitRHSEquality.baseBits coefficient) (SignedWidths.width (-target)) ∧
    (output coefficient target).rhsBits=1 := by
  have padded := ILPFreeBit.parameters (UnitRHSEquality.output coefficient target)
  have original := UnitRHSEquality.parameters coefficient target
  simp only [output]
  exact ⟨by simpa only [original.1] using padded.1,
    padded.2.1.trans original.2.1,padded.2.2.1,
    padded.2.2.2.1.trans (UnitRHSEquality.coefficient_bits coefficient target),
    padded.2.2.2.2.trans original.2.2.2⟩

theorem payload {n : Nat} (coefficient : Fin n → Int) (target : Int) :
    BinaryILP.payload (output coefficient target)=
      2*(n+2)*max (UnitRHSEquality.baseBits coefficient) (SignedWidths.width (-target))+2 := by
  simp only [BinaryILP.payload,(parameters coefficient target).1,(parameters coefficient target).2.1,
    (parameters coefficient target).2.2.2.1,(parameters coefficient target).2.2.2.2,Nat.mul_one]
  rw [Nat.mul_comm (n+2) 2]

def sumOutput (p : NumericILP.SumInstance) : Instance := ILPFreeBit.output (UnitRHSEquality.sumOutput p)

def sumWitnesses (p : NumericILP.SumInstance) :
    WitnessEquiv ((Solutions NumericILP.sumProblem p) × Bool) (Solutions problem (sumOutput p)) :=
  ((UnitRHSEquality.sumWitnesses p).product (WitnessEquiv.refl Bool)).trans
    (ILPFreeBit.witnesses (UnitRHSEquality.sumOutput p))

theorem sum_count (p : NumericILP.SumInstance) :
    ILPCountBounds.models (sumOutput p)=CountCubes.count (NumericILP.sumTruth p)*2 := by
  rw [sumOutput,ILPFreeBit.count_factor,UnitRHSEquality.sum_count]

end NPFormal.UnitRHSStrict
