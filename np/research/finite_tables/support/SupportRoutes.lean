import SupportTag
import ColorTableBridge
import NPFormal.GraphMap.GraphMapTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open CSPCNF

def tagFinite : UniformReduction finiteProblem finiteProblem where
  map x := ⟨⟨extra x.val.val,liftNorm _ x.val.property⟩,liftTyped _ x.property⟩
  factor _ := 2
  positive _ := by decide
  witnesses x := tagMap x.val.val

def tagBinary : UniformReduction binaryProblem binaryProblem where
  map x := ⟨⟨⟨extra x.val.val.val,liftNorm _ x.val.val.property⟩,liftBinary _ x.val.property⟩,
    liftTyped _ x.property⟩
  factor _ := 2
  positive _ := by decide
  witnesses x := tagMap x.val.val.val

structure Programs (S T : Problem) where
  plain : ParsimoniousReduction S T
  strict : UniformReduction S T
  factor : ∀ x,strict.factor x=2

namespace Programs

variable {S T : Problem} (a : Programs S T) (x : S.Instance)

def decision := a.plain.toDecision

theorem plainCount [BEq (Solutions T (a.plain.map x))] [LawfulBEq (Solutions T (a.plain.map x))]
    (u : Enumeration (Solutions S x)) (v : Enumeration (Solutions T (a.plain.map x))) :
    v.values.length=u.values.length := (witness_count_eq (a.plain.witnesses x) u v).symm

theorem doubleCount [BEq (Solutions S x)] [LawfulBEq (Solutions S x)]
    (u : Enumeration (Solutions S x)) (v : Enumeration (Solutions T (a.strict.map x))) :
    v.values.length=u.values.length*2 ∧ v.values.length/2=u.values.length := by
  rw [← a.factor x]
  exact ⟨uniform_count_eq (a.strict.witnesses x) u v,
    uniform_count_recover (a.strict.witnesses x) (a.strict.positive x) u v⟩
end Programs

def intoBinary {S : Problem} (r : ParsimoniousReduction S binaryProblem) :
    Programs S binaryProblem :=
  let step := r.trans bounded
  ⟨step,step.toUniform.trans tagBinary,fun _ => rfl⟩

def intoFinite {S : Problem} (r : ParsimoniousReduction S finiteProblem) :
    Programs S finiteProblem :=
  let step := r.trans finite
  ⟨step,step.toUniform.trans tagFinite,fun _ => rfl⟩

def both {S : Problem} (r : ParsimoniousReduction S binaryProblem) :=
  (intoBinary r,intoFinite (r.trans TableTyping.toFinite))

def afterCNF {S : Problem} (r : ParsimoniousReduction S finiteProblem) :=
  (intoBinary (r.trans TableTyping.toBinary),intoFinite r)

def sat := afterCNF TableTyping.satToCSP
def threeSat := afterCNF TableTyping.threeToCSP
def graph (mode : GraphMapRelations.Mode) := both (GraphMapTables.toBinary mode)
def lists := both (ColorTableBridge.toBinary false)
def pins := both (ColorTableBridge.preToBinary false)
def fromFinite := (intoBinary TableTyping.toBinary,intoFinite
  (S:=finiteProblem) ⟨id,fun _ => WitnessEquiv.refl _⟩)
def fromBinary := both (S:=binaryProblem) ⟨id,fun _ => WitnessEquiv.refl _⟩

/-- The measured inner instance is exactly the registered prefix output,
    including its label conventions and table order. -/
theorem binaryLayout {S : Problem} (r : ParsimoniousReduction S binaryProblem) (x : S.Instance) :
    ((intoBinary r).plain.map x).val.val.val=output (r.map x).val.val.val ∧
    ((intoBinary r).strict.map x).val.val.val=extra (output (r.map x).val.val.val) := ⟨rfl,rfl⟩

theorem finiteLayout {S : Problem} (r : ParsimoniousReduction S finiteProblem) (x : S.Instance) :
    ((intoFinite r).plain.map x).val.val=output (r.map x).val.val ∧
    ((intoFinite r).strict.map x).val.val=extra (output (r.map x).val.val) := ⟨rfl,rfl⟩

end TableSupport
