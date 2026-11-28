import NPFormal.ILPSizeBounds
import NPFormal.ArithmeticDomain
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ModularILP
open GadgetSubstitution BinaryILP MixedBlocks

/-- Complete direct-clause frontend with the seeded modular arithmetic backend.
Both the global impossible-row shortcut and constant-free branch are retained. -/
def output (widthThree : Bool) (p : Instance) : CNF :=
  ILPBackend.output RowBackends.modular true widthThree p

def witnesses (widthThree : Bool) (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (output widthThree p)) :=
  ILPBackend.witnesses RowBackends.modular true widthThree p

def reduction (widthThree : Bool) : ParsimoniousReduction problem satProblem :=
  ILPBackend.reduction RowBackends.modular true widthThree

theorem count_eq (widthThree : Bool) (p : Instance) :
    ILPCountBounds.models p=EncodingBounds.modelCount (output widthThree p).n
      (PalomarBridge.formula (output widthThree p)) :=
  ILPBackend.count_eq RowBackends.modular true widthThree p

theorem resolved_parameters (widthThree : Bool) (p : Instance)
    (impossible : ClausalFrontend.anyImpossible p=true) :
    (output widthThree p).n=0 ∧ (output widthThree p).clauses.length=1 ∧
      ((output widthThree p).clauses.map List.length).sum=0 :=
  ILPBackend.resolved_parameters RowBackends.modular true widthThree p impossible

theorem regular_parameters (widthThree : Bool) (p : Instance)
    (regular : ClausalFrontend.anyImpossible p=false) :
    (output widthThree p).n=p.n+HybridCompiler.constant (ILPFrontend.pieces true p)+
      ((ILPFrontend.pieces true p).map (MixedBackend.helpers RowBackends.modular widthThree)).sum ∧
    (output widthThree p).clauses.length=HybridCompiler.constant (ILPFrontend.pieces true p)+
      ((ILPFrontend.pieces true p).map (MixedBackend.clauses RowBackends.modular widthThree)).sum ∧
    ((output widthThree p).clauses.map List.length).sum=HybridCompiler.constant (ILPFrontend.pieces true p)+
      ((ILPFrontend.pieces true p).map (MixedBackend.literals RowBackends.modular widthThree)).sum :=
  ILPBackend.regular_parameters RowBackends.modular true widthThree p regular

theorem pieces_active (p : Instance) :
    ∀ piece∈ILPFrontend.pieces true p,MixedBackend.Active RowBackends.modular piece := by
  intro piece member
  have supported := ArithmeticDomain.pieces_supported p piece member
  cases piece with
  | clause row => trivial
  | arithmetic w terms b small capacity =>
    exact RowBackends.modular_active w terms.length supported.1

theorem width_eq (widthThree : Bool) (p : Instance) :
    ClauseCosts.width (output widthThree p).clauses=
      if ClausalFrontend.anyImpossible p then 0 else MixedBlocks.maximum widthThree (ILPFrontend.pieces true p) :=
  ILPBackend.width_eq RowBackends.modular true widthThree p (pieces_active p)

theorem bounded (p : Instance) : ∀ row∈(output true p).clauses,row.length≤3 :=
  ILPBackend.bounded RowBackends.modular true p

theorem reference_dominance (widthThree : Bool) (p : Instance) :
    (output widthThree p).n≤(ILPFrontend.output true widthThree p).n ∧
    (output widthThree p).clauses.length≤(ILPFrontend.output true widthThree p).clauses.length ∧
    ((output widthThree p).clauses.map List.length).sum≤
      ((ILPFrontend.output true widthThree p).clauses.map List.length).sum := by
  have result := ILPBackend.price_le RowBackends.modular RowBackends.reference
    RowBackends.modular_le_reference true widthThree p
  rw [ILPFrontend.output_reference] at result
  exact result

theorem arithmetic_dominance (widthThree : Bool) (p : Instance) :
    (output widthThree p).n≤(ILPFrontend.output false widthThree p).n ∧
    (output widthThree p).clauses.length≤(ILPFrontend.output false widthThree p).clauses.length ∧
    ((output widthThree p).clauses.map List.length).sum≤
      ((ILPFrontend.output false widthThree p).clauses.map List.length).sum := by
  have a := reference_dominance widthThree p
  have b := ILPSizeBounds.output_dominance widthThree p
  exact ⟨Nat.le_trans a.1 b.1,Nat.le_trans a.2.1 b.2.1,Nat.le_trans a.2.2 b.2.2⟩

theorem reference_width (widthThree : Bool) (p : Instance) :
    ClauseCosts.width (output widthThree p).clauses=
      ClauseCosts.width (ILPFrontend.output true widthThree p).clauses := by
  rw [width_eq,ILPFrontend.width_eq]

theorem id_width_dominance (widthThree : Bool) (p : Instance) :
    BinaryWidths.width (output widthThree p).n≤BinaryWidths.width (ILPFrontend.output true widthThree p).n :=
  BinaryWidths.minimum _ _ (BinaryWidths.positive _)
    (Nat.lt_of_le_of_lt (reference_dominance widthThree p).1 (BinaryWidths.fits _))

def strictOutput (widthThree : Bool) (p : Instance) : CNF :=
  ILPBackend.strictOutput RowBackends.modular true widthThree p

def strictWitnesses (widthThree : Bool) (p : Instance) :
    WitnessEquiv ((Solutions problem p) × Bool) (Solutions satProblem (strictOutput widthThree p)) :=
  ILPBackend.strictWitnesses RowBackends.modular true widthThree p

theorem strict_count_eq (widthThree : Bool) (p : Instance) :
    EncodingBounds.modelCount (strictOutput widthThree p).n
      (PalomarBridge.formula (strictOutput widthThree p))=ILPCountBounds.models p*2 :=
  ILPBackend.strict_count_eq RowBackends.modular true widthThree p

theorem strict_parameters (widthThree : Bool) (p : Instance) :
    (strictOutput widthThree p).n=(output widthThree p).n+1 ∧
    (strictOutput widthThree p).clauses.length=(output widthThree p).clauses.length ∧
    ((strictOutput widthThree p).clauses.map List.length).sum=
      ((output widthThree p).clauses.map List.length).sum :=
  ILPBackend.strict_parameters RowBackends.modular true widthThree p

end NPFormal.ModularILP
