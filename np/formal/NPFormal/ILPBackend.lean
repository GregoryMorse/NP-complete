import NPFormal.ILPCore
import NPFormal.HybridBackend
import NPFormal.OrdinaryPadding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPBackend
open GadgetSubstitution BinaryILP MixedBlocks ILPFrontend

def output (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) : CNF :=
  if ClausalFrontend.anyImpossible p then ClausalFrontend.falseCNF
  else HybridBackend.output backend widthThree (pieces preferDirect p)

def regularWitnesses (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (HybridBackend.output backend widthThree (pieces preferDirect p))) :=
  ((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => (pieces_semantics preferDirect p w).symm)).trans
    (HybridBackend.ordinaryWitnesses backend widthThree (pieces preferDirect p))

theorem regular_encode (backend : RowBackends.Backend) {preferDirect widthThree : Bool} {p : Instance} (w : Solutions problem p) :
    ((regularWitnesses backend preferDirect widthThree p).encode w).val=
      FunctionalBlocks.Program.eval
        (GuardedPrograms.program (HybridBackend.compile backend widthThree (pieces preferDirect p)).script) w.val := by
  change ((HybridBackend.ordinaryWitnesses backend widthThree (pieces preferDirect p)).encode ⟨w.val,_⟩).val=_
  exact HybridBackend.encode_eval backend _ _ _

def witnesses (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (output backend preferDirect widthThree p)) := by
  unfold output
  split
  · next impossible => exact FiniteResolution.empty (ClausalFrontend.source_empty p impossible) ClausalFrontend.false_empty
  · exact regularWitnesses backend preferDirect widthThree p

def reduction (backend : RowBackends.Backend) (preferDirect widthThree : Bool) : ParsimoniousReduction problem satProblem where
  map := output backend preferDirect widthThree
  witnesses := witnesses backend preferDirect widthThree

theorem count_eq (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) :
    ILPCountBounds.models p=EncodingBounds.modelCount (output backend preferDirect widthThree p).n
      (PalomarBridge.formula (output backend preferDirect widthThree p)) := by
  classical
  letI : BEq (Solutions satProblem (output backend preferDirect widthThree p)) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions satProblem (output backend preferDirect widthThree p)) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have counted := witness_count_eq (witnesses backend preferDirect widthThree p)
    (ILPCountBounds.modelEnumeration p) (OrdinaryCNF.enumeration (output backend preferDirect widthThree p))
  simpa only [ILPCountBounds.modelEnumeration_length,OrdinaryCNF.enumeration_length] using counted

theorem resolved_parameters (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance)
    (impossible : ClausalFrontend.anyImpossible p=true) :
    (output backend preferDirect widthThree p).n=0 ∧ (output backend preferDirect widthThree p).clauses.length=1 ∧
      ((output backend preferDirect widthThree p).clauses.map List.length).sum=0 := by
  have same : output backend preferDirect widthThree p=ClausalFrontend.falseCNF := by simp [output,impossible]
  rw [same]
  exact ⟨rfl,rfl,rfl⟩

theorem regular_parameters (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance)
    (regular : ClausalFrontend.anyImpossible p=false) :
    (output backend preferDirect widthThree p).n=p.n+HybridCompiler.constant (pieces preferDirect p)+
      ((pieces preferDirect p).map (MixedBackend.helpers backend widthThree)).sum ∧
    (output backend preferDirect widthThree p).clauses.length=HybridCompiler.constant (pieces preferDirect p)+
      ((pieces preferDirect p).map (MixedBackend.clauses backend widthThree)).sum ∧
    ((output backend preferDirect widthThree p).clauses.map List.length).sum=HybridCompiler.constant (pieces preferDirect p)+
      ((pieces preferDirect p).map (MixedBackend.literals backend widthThree)).sum := by
  have same : output backend preferDirect widthThree p=HybridBackend.output backend widthThree (pieces preferDirect p) := by simp [output,regular]
  rw [same]
  have sizes := HybridBackend.parameters backend widthThree (pieces preferDirect p)
  simpa [HybridBackend.output,GuardedPrograms.output,FiniteCNF.formula,List.map_map,Function.comp_def] using sizes

def strictOutput (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) : CNF :=
  OrdinaryPadding.output (output backend preferDirect widthThree p)

def strictWitnesses (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) :
    WitnessEquiv ((Solutions problem p) × Bool) (Solutions satProblem (strictOutput backend preferDirect widthThree p)) :=
  OrdinaryPadding.witnesses (witnesses backend preferDirect widthThree p)

theorem strict_count_eq (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) :
    EncodingBounds.modelCount (strictOutput backend preferDirect widthThree p).n
      (PalomarBridge.formula (strictOutput backend preferDirect widthThree p))=ILPCountBounds.models p*2 := by
  rw [strictOutput,OrdinaryPadding.count_factor,← count_eq]

theorem strict_parameters (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance) :
    (strictOutput backend preferDirect widthThree p).n=(output backend preferDirect widthThree p).n+1 ∧
    (strictOutput backend preferDirect widthThree p).clauses.length=(output backend preferDirect widthThree p).clauses.length ∧
    ((strictOutput backend preferDirect widthThree p).clauses.map List.length).sum=
      ((output backend preferDirect widthThree p).clauses.map List.length).sum := OrdinaryPadding.parameters _

theorem bounded (backend : RowBackends.Backend) (preferDirect : Bool) (p : Instance) :
    ∀ row∈(output backend preferDirect true p).clauses,row.length≤3 := by
  cases flag : ClausalFrontend.anyImpossible p with
  | true =>
    have same : output backend preferDirect true p=ClausalFrontend.falseCNF := by simp [output,flag]
    rw [same]
    intro row member
    cases member with
    | head => decide
    | tail _ h => cases h
  | false =>
    have width := GuardedPrograms.width (HybridBackend.compile backend true (pieces preferDirect p)).script 3
      (HybridBackend.bounded backend (pieces preferDirect p))
    have same : output backend preferDirect true p=HybridBackend.output backend true (pieces preferDirect p) := by simp [output,flag]
    rw [same]
    intro row member
    obtain ⟨old,inside,equal⟩ := List.mem_map.mp member
    subst row
    exact Nat.le_trans (Nat.le_of_eq (List.length_map _)) (width old inside)

theorem width_eq (backend : RowBackends.Backend) (preferDirect widthThree : Bool) (p : Instance)
    (proper : ∀ piece∈pieces preferDirect p,MixedBackend.Active backend piece) :
    ClauseCosts.width (output backend preferDirect widthThree p).clauses=
      if ClausalFrontend.anyImpossible p then 0 else MixedBlocks.maximum widthThree (pieces preferDirect p) := by
  cases flag : ClausalFrontend.anyImpossible p with
  | true =>
    have same : output backend preferDirect widthThree p=ClausalFrontend.falseCNF := by simp [output,flag]
    rw [same]
    simp only [flag,↓reduceIte]
    rfl
  | false =>
    have same : output backend preferDirect widthThree p=HybridBackend.output backend widthThree (pieces preferDirect p) := by simp [output,flag]
    rw [same]
    simp only [flag,Bool.false_eq_true,↓reduceIte]
    have result := HybridBackend.compile_width backend widthThree (pieces preferDirect p) proper
    simpa only [HybridBackend.output,GuardedPrograms.output,FiniteCNF.formula,ClauseCosts.width,
      List.map_map,Function.comp_def,List.length_map] using result

theorem price_le (left right : RowBackends.Backend) (le : RowBackends.PriceLe left right)
    (preferDirect widthThree : Bool) (p : Instance) :
    (output left preferDirect widthThree p).n≤(output right preferDirect widthThree p).n ∧
    (output left preferDirect widthThree p).clauses.length≤(output right preferDirect widthThree p).clauses.length ∧
    ((output left preferDirect widthThree p).clauses.map List.length).sum≤
      ((output right preferDirect widthThree p).clauses.map List.length).sum := by
  cases flag : ClausalFrontend.anyImpossible p with
  | true =>
    have a : output left preferDirect widthThree p=ClausalFrontend.falseCNF := by simp [output,flag]
    have b : output right preferDirect widthThree p=ClausalFrontend.falseCNF := by simp [output,flag]
    rw [a,b]
    exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | false =>
    have a : output left preferDirect widthThree p=HybridBackend.output left widthThree (pieces preferDirect p) := by simp [output,flag]
    have b : output right preferDirect widthThree p=HybridBackend.output right widthThree (pieces preferDirect p) := by simp [output,flag]
    rw [a,b]
    have result := HybridBackend.compile_price_le left right le widthThree (pieces preferDirect p)
    simpa only [HybridBackend.output,
      GuardedPrograms.output,FiniteCNF.formula,List.length_map,List.map_map,Function.comp_def] using result

end NPFormal.ILPBackend
