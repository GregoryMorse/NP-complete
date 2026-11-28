import DeletionCycleCNF
import DeletionBudgetAttach
import DeletionBudgetWidth
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCycleAttach
open TightCoverBudget (selectedCount)
open DeletionLogic DeletionReachBudget DeletionInlinePrefix DeletionCyclePrune
open GadgetSubstitution (Formula substitute evaluate pullback evaluate_substitute)
open DeletionCycleSearch (Kind slots)
open DeletionCycleGraph (Edges)
open DeletionCycleCNF (cycleRows HitsCycles)

theorem hits_equiv {s : Nat} (groups : Rows s) (w : Fin s → Bool) :
    DeletionBudgetAttach.hits groups w ↔ DeletionObstructionOptimum.hits groups w := by
  simp [DeletionBudgetAttach.hits,DeletionObstructionOptimum.hits,List.any_eq_true]

def Source {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) :=
  {w : Fin (slots n es.length kind) → Bool // selectedCount w≤k ∧ HitsCycles kind es w}

def bare {s : Nat} (groups : Rows s) (k : Nat) (narrow : Bool) : CNF :=
  let base := DeletionBudgetAttach.direct groups k
  if narrow then (TypedCNF.exactPrefix.map base).val else base

def bareWitnesses {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (narrow : Bool)
    {groups : Rows (slots n es.length kind)} (ready : cycleRows kind es=some groups) :
    WitnessEquiv (Source kind es k) (Solutions satProblem (bare groups k narrow)) := by
  have source : WitnessEquiv (Source kind es k) (DeletionBudgetAttach.exposed groups k) :=
    (WitnessEquiv.refl _).restrict _ _ (fun w =>
      and_congr Iff.rfl (((hits_equiv groups w).trans (DeletionCycleCNF.preserves_hits kind es ready w)).symm))
  let direct := source.trans (DeletionBudgetAttach.directWitnesses groups k)
  cases narrow
  · exact direct
  · exact DeletionBudgetAttach.narrowed direct

theorem bare_small {s : Nat} (groups : Rows s) (k : Nat) :
    ∀ row∈(bare groups k true).clauses,row.length≤3 :=
  (TypedCNF.exactPrefix.map (DeletionBudgetAttach.direct groups k)).property

def liftGroups {s : Nat} (prior : State s) (groups : Rows s) : Formula (Fin prior.N) :=
  substitute (input prior) (DeletionBudgetAttach.rows groups)

theorem lifted_hits {s : Nat} (prior : State s) (groups : Rows s) (w : Fin s → Bool) :
    evaluate .cnf (liftGroups prior groups) (prior.values w)=true ↔ DeletionBudgetAttach.hits groups w := by
  rw [liftGroups,evaluate_substitute]
  have same : pullback (input prior) (prior.values w)=w := funext (fun i => input_values prior i w)
  rw [same,DeletionBudgetAttach.rows_truth]

def codedState {s : Nat} (groups : Rows s) (k : Nat) (mode : Mode) (narrow : Bool) : State s :=
  let prior := (prepare s k mode narrow).state
  (assertions prior narrow (liftGroups prior groups)).state

theorem coded_valid {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool)
    {groups : Rows (slots n es.length kind)} (ready : cycleRows kind es=some groups)
    (w : Fin (slots n es.length kind) → Bool) :
    (codedState groups k mode narrow).valid w=true ↔ selectedCount w≤k ∧ HitsCycles kind es w := by
  let a := prepare (slots n es.length kind) k mode narrow
  let check := assertions a.state narrow (liftGroups a.state groups)
  change check.state.valid w=true ↔ _
  rw [check.truth w,Bool.and_eq_true,a.valid w,lifted_hits,hits_equiv,DeletionCycleCNF.preserves_hits kind es ready]

def coded {s : Nat} (groups : Rows s) (k : Nat) (mode : Mode) (narrow : Bool) : CNF :=
  GuardedPrograms.output (codedState groups k mode narrow).script

def codedWitnesses {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool)
    {groups : Rows (slots n es.length kind)} (ready : cycleRows kind es=some groups) :
    WitnessEquiv (Source kind es k) (Solutions satProblem (coded groups k mode narrow)) :=
  ((WitnessEquiv.refl _).restrict _ _ (fun w => (coded_valid kind es k mode narrow ready w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (codedState groups k mode narrow).script)

theorem coded_small {s : Nat} (groups : Rows s) (k : Nat) (mode : Mode) :
    TightCoverCNF.width (coded groups k mode true)≤3 := by
  let prior := (prepare s k mode true).state
  have safe := DeletionBudgetWidth.prepare_small s k mode
  have later := DeletionScriptWidth.narrow_all prior (liftGroups prior groups) safe
  change TightCoverCNF.width (GuardedPrograms.output (narrowRows prior (liftGroups prior groups)).state.script)≤3
  unfold TightCoverCNF.width DeletionScriptWidth.Narrow ClauseCosts.width at *
  simpa only [GuardedPrograms.output,FiniteCNF.formula,List.map_map,Function.comp_def,List.length_map] using later

def useLogic (s k : Nat) (mode : Mode) : Bool :=
  match mode with
  | .direct => false
  | _ => decide (k<s)

def build {s : Nat} (groups : Rows s) (k : Nat) (mode : Mode) (narrow : Bool) : CNF :=
  if useLogic s k mode then coded groups k mode narrow else bare groups k narrow

def witnesses {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool)
    {groups : Rows (slots n es.length kind)} (ready : cycleRows kind es=some groups) :
    WitnessEquiv (Source kind es k) (Solutions satProblem (build groups k mode narrow)) := by
  unfold build
  split
  · exact codedWitnesses kind es k mode narrow ready
  · exact bareWitnesses kind es k narrow ready

end NPFormal.DeletionCycleAttach
