import DeletionBareCycleScore
import DeletionMeasuredChoice
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionMeasuredFallback
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleCNF (cycleRows HitsCycles)
open DeletionCycleAttach (Source)
open DeletionReachBudget (Mode)
open DeletionFallbackSelector (Score score Candidate GraphRecipe GraphRequest BudgetRequest selectGraph)
open DeletionFallbackCNF (Clean target tape adapt row_width reachState reach_valid reach_small
  reachCandidate cycleCandidate cycles_small budgetCandidate Selection)
open DeletionProgramScore (programScore program_score chooseBudget choose_budget_eq)
open DeletionMeasuredChoice (Plan)

theorem adapt_tape {W : Type} (narrow : Bool) (f : CNF) (w : WitnessEquiv W (Solutions satProblem f))
    (width : narrow=true → ∀ row∈f.clauses,row.length≤3) :
    tape narrow (adapt narrow f w width).output = f := by
  cases narrow <;> rfl

/-- Reuse the same reachability state for comparison and, when selected,
    for CNF emission and the two exact witness maps. -/
def reachPlan {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (mode : Mode) (narrow : Bool) : Plan (Source kind es k) (target narrow) (tape narrow) := by
  let state := reachState kind es k mode narrow
  let emit : Unit → Candidate (Source kind es k) (target narrow) := fun _ =>
    let source := (WitnessEquiv.refl _).restrict _ _
      (fun w => (reach_valid kind es shape k mode narrow w).symm)
    let witness := source.trans (MemoizedPrograms.cachedWitnesses state.script)
    adapt narrow _ witness (fun h => by
      subst narrow
      exact row_width _ _ (reach_small kind es k mode))
  refine ⟨programScore state,emit,?_⟩
  dsimp only [emit]
  erw [adapt_tape]
  exact program_score state

theorem reach_emits {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (mode : Mode) (narrow : Bool) :
    (reachPlan kind es shape k mode narrow).emit = fun _ => reachCandidate kind es shape k mode narrow := by
  funext request
  unfold reachPlan reachCandidate <;> rfl

def cycleMeasure {s : Nat} (rows : DeletionCyclePrune.Rows s) (k : Nat) (mode : Mode) (narrow : Bool) : Score :=
  if DeletionCycleAttach.useLogic s k mode then programScore (DeletionCycleAttach.codedState rows k mode narrow)
  else DeletionBareCycleScore.bareMeasure rows k narrow

theorem cycle_measure_eq {s : Nat} (rows : DeletionCyclePrune.Rows s) (k : Nat) (mode : Mode) (narrow : Bool) :
    cycleMeasure rows k mode narrow = score (DeletionCycleAttach.build rows k mode narrow) := by
  cases h : DeletionCycleAttach.useLogic s k mode
  · simp [cycleMeasure,DeletionCycleAttach.build,h,DeletionBareCycleScore.bare_measure_eq]
  · simp [cycleMeasure,DeletionCycleAttach.build,h,program_score,DeletionCycleAttach.coded]

def cyclePlan {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool)
    {rows : DeletionCyclePrune.Rows (slots n es.length kind)} (ready : cycleRows kind es=some rows) :
    Plan (Source kind es k) (target narrow) (tape narrow) := by
  let emit : Unit → Candidate (Source kind es k) (target narrow) := fun _ => adapt narrow _ (DeletionCycleAttach.witnesses kind es k mode narrow ready)
    (fun h => by subst narrow; exact cycles_small rows k mode)
  refine ⟨cycleMeasure rows k mode narrow,emit,?_⟩
  dsimp only [emit]
  rw [adapt_tape]
  exact cycle_measure_eq rows k mode narrow

def automatic {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (mode : Mode) (narrow : Bool) : GraphRecipe × Candidate (Source kind es k) (target narrow) :=
  match ready : cycleRows kind es with
  | none => (.reachability,reachCandidate kind es shape k mode narrow)
  | some _ => DeletionMeasuredChoice.select (cyclePlan kind es k mode narrow ready) (reachPlan kind es shape k mode narrow)

theorem automatic_eq {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (mode : Mode) (narrow : Bool) :
    automatic kind es shape k mode narrow =
      selectGraph (tape narrow) .auto (cycleCandidate kind es k mode narrow)
        (fun _ => reachCandidate kind es shape k mode narrow) := by
  unfold automatic cycleCandidate
  split
  · split <;> simp_all [selectGraph]
  · rename_i rows ready
    rw [DeletionMeasuredChoice.select_agrees,reach_emits]
    split
    · simp_all
    · rename_i other found
      have same : rows = other := Option.some.inj (ready.symm.trans found)
      subst other
      unfold cyclePlan <;> rfl

def compile {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (request : BudgetRequest) (graph : GraphRequest) (narrow good : Bool)
    (verdict : good=true ↔ HitsCycles kind es (fun _ => false)) : Selection (Source kind es k) narrow :=
  let mode := chooseBudget (slots n es.length kind) k narrow request
  if live : good=true then ⟨mode,none,budgetCandidate kind es k mode narrow (verdict.mp live)⟩
  else
    let selected := match graph with
      | .auto => automatic kind es shape k mode narrow
      | .cycles => selectGraph (tape narrow) .cycles (cycleCandidate kind es k mode narrow)
          (fun _ => reachCandidate kind es shape k mode narrow)
      | .reachability => (.reachability,reachCandidate kind es shape k mode narrow)
    ⟨mode,some selected.1,selected.2⟩

theorem compile_agrees {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (request : BudgetRequest) (graph : GraphRequest) (narrow good : Bool)
    (verdict : good=true ↔ HitsCycles kind es (fun _ => false)) :
    compile kind es shape k request graph narrow good verdict =
      DeletionFallbackCNF.compile kind es shape k request graph narrow good verdict := by
  unfold compile DeletionFallbackCNF.compile
  rw [choose_budget_eq]
  split
  · rfl
  · cases graph with
    | auto => dsimp only; rw [automatic_eq]
    | cycles => rfl
    | reachability => rfl

end NPFormal.DeletionMeasuredFallback
