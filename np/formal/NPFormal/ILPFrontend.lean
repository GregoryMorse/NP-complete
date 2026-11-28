import NPFormal.ILPBackend
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPFrontend
open GadgetSubstitution BinaryILP MixedBlocks

-- Stable full-cell reference specialization; normalization is shared.

def output (preferDirect widthThree : Bool) (p : Instance) : CNF :=
  if ClausalFrontend.anyImpossible p then ClausalFrontend.falseCNF
  else HybridCompiler.output widthThree (pieces preferDirect p)

def regularWitnesses (preferDirect widthThree : Bool) (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (HybridCompiler.output widthThree (pieces preferDirect p))) :=
  ILPBackend.regularWitnesses RowBackends.reference preferDirect widthThree p

theorem regular_encode {preferDirect widthThree : Bool} {p : Instance} (w : Solutions problem p) :
    ((regularWitnesses preferDirect widthThree p).encode w).val=
      FunctionalBlocks.Program.eval
        (GuardedPrograms.program (HybridCompiler.compile widthThree (pieces preferDirect p)).script) w.val := by
  simpa only [ILPBackend.output,output,regularWitnesses,HybridCompiler.compile,HybridCompiler.output] using
    (ILPBackend.regular_encode RowBackends.reference w)

def witnesses (preferDirect widthThree : Bool) (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (output preferDirect widthThree p)) :=
  ILPBackend.witnesses RowBackends.reference preferDirect widthThree p

def reduction (preferDirect widthThree : Bool) : ParsimoniousReduction problem satProblem :=
  ILPBackend.reduction RowBackends.reference preferDirect widthThree

theorem count_eq (preferDirect widthThree : Bool) (p : Instance) :
    ILPCountBounds.models p=EncodingBounds.modelCount (output preferDirect widthThree p).n
      (PalomarBridge.formula (output preferDirect widthThree p)) := by
  simpa only [ILPBackend.output,output,regularWitnesses,HybridCompiler.compile,HybridCompiler.output] using
    (ILPBackend.count_eq RowBackends.reference preferDirect widthThree p)

theorem resolved_parameters (preferDirect widthThree : Bool) (p : Instance)
    (impossible : ClausalFrontend.anyImpossible p=true) :
    (output preferDirect widthThree p).n=0 ∧ (output preferDirect widthThree p).clauses.length=1 ∧
      ((output preferDirect widthThree p).clauses.map List.length).sum=0 := by
  simpa only [ILPBackend.output,output,regularWitnesses,HybridCompiler.compile,HybridCompiler.output] using
    (ILPBackend.resolved_parameters RowBackends.reference preferDirect widthThree p impossible)

theorem regular_parameters (preferDirect widthThree : Bool) (p : Instance)
    (regular : ClausalFrontend.anyImpossible p=false) :
    (output preferDirect widthThree p).n=p.n+HybridCompiler.constant (pieces preferDirect p)+
      ((pieces preferDirect p).map (helpers widthThree)).sum ∧
    (output preferDirect widthThree p).clauses.length=HybridCompiler.constant (pieces preferDirect p)+
      ((pieces preferDirect p).map (clauses widthThree)).sum ∧
    ((output preferDirect widthThree p).clauses.map List.length).sum=HybridCompiler.constant (pieces preferDirect p)+
      ((pieces preferDirect p).map (literals widthThree)).sum := by
  simpa only [ILPBackend.output,output,regularWitnesses,HybridCompiler.compile,HybridCompiler.output,(MixedBackend.reference_prices widthThree).1,(MixedBackend.reference_prices widthThree).2.1,(MixedBackend.reference_prices widthThree).2.2] using
    (ILPBackend.regular_parameters RowBackends.reference preferDirect widthThree p regular)

def strictOutput (preferDirect widthThree : Bool) (p : Instance) : CNF :=
  ILPBackend.strictOutput RowBackends.reference preferDirect widthThree p

def strictWitnesses (preferDirect widthThree : Bool) (p : Instance) :
    WitnessEquiv ((Solutions problem p) × Bool) (Solutions satProblem (strictOutput preferDirect widthThree p)) :=
  ILPBackend.strictWitnesses RowBackends.reference preferDirect widthThree p

theorem strict_count_eq (preferDirect widthThree : Bool) (p : Instance) :
    EncodingBounds.modelCount (strictOutput preferDirect widthThree p).n
      (PalomarBridge.formula (strictOutput preferDirect widthThree p))=ILPCountBounds.models p*2 := by
  simpa only [ILPBackend.output,output,strictOutput,regularWitnesses,HybridCompiler.compile,HybridCompiler.output] using
    (ILPBackend.strict_count_eq RowBackends.reference preferDirect widthThree p)

theorem strict_parameters (preferDirect widthThree : Bool) (p : Instance) :
    (strictOutput preferDirect widthThree p).n=(output preferDirect widthThree p).n+1 ∧
    (strictOutput preferDirect widthThree p).clauses.length=(output preferDirect widthThree p).clauses.length ∧
    ((strictOutput preferDirect widthThree p).clauses.map List.length).sum=
      ((output preferDirect widthThree p).clauses.map List.length).sum := by
  simpa only [ILPBackend.output,output,strictOutput,regularWitnesses,HybridCompiler.compile,HybridCompiler.output] using
    (ILPBackend.strict_parameters RowBackends.reference preferDirect widthThree p)

theorem bounded (preferDirect : Bool) (p : Instance) :
    ∀ row∈(output preferDirect true p).clauses,row.length≤3 := by
  exact ILPBackend.bounded RowBackends.reference preferDirect p

theorem width_eq (preferDirect widthThree : Bool) (p : Instance) :
    ClauseCosts.width (output preferDirect widthThree p).clauses=
      if ClausalFrontend.anyImpossible p then 0 else MixedBlocks.maximum widthThree (pieces preferDirect p) := by
  simpa only [ILPBackend.output,output,strictOutput,regularWitnesses,HybridCompiler.compile,HybridCompiler.output] using
    (ILPBackend.width_eq RowBackends.reference preferDirect widthThree p (fun piece member => (MixedBackend.reference_active piece).mpr (pieces_nondegenerate preferDirect p piece member)))

theorem output_reference (preferDirect widthThree : Bool) (p : Instance) :
    ILPBackend.output RowBackends.reference preferDirect widthThree p=output preferDirect widthThree p := by
  rfl

end NPFormal.ILPFrontend
