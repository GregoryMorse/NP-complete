import DeletionFallbackCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionProgramScore
open DeletionFallbackSelector (Score score)
open DeletionLogic (State)

/-- The literal-first comparison uses declared variables, including unused
    variables, and the lengths of the emitted rows. -/
def fromWidths (variables : Nat) (widths : List Nat) : Score :=
  ⟨widths.sum,variables,widths.length,widths.foldr max 0⟩

theorem cnf_score (f : CNF) :
    fromWidths f.n (f.clauses.map List.length) = score f := by
  simp [fromWidths,score,TightCoverCNF.width]

def combine (a b : Score) : Score :=
  ⟨a.literals+b.literals,a.variables+b.variables,a.clauses+b.clauses,max a.width b.width⟩

theorem combine_widths (n m : Nat) (a b : List Nat) :
    combine (fromWidths n a) (fromWidths m b) = fromWidths (n+m) (a++b) := by
  unfold combine fromWidths
  rw [DeletionDirectedShape.width_append]
  simp [List.sum_append]

def measureBlocks {n N : Nat} : FunctionalBlocks.Program n N → Score
  | .nil _ => fromWidths n []
  | .snoc (h:=h) prior cell => combine (measureBlocks prior) (fromWidths h (cell.rows.map List.length))

theorem block_widths {n N : Nat} (p : FunctionalBlocks.Program n N) :
    measureBlocks p = fromWidths N ((FunctionalBlocks.Program.rows p).map List.length) := by
  induction p with
  | nil => rfl
  | snoc prior cell ih =>
    simp only [measureBlocks,ih,FunctionalBlocks.Program.rows,GuardedPrograms.frame_lengths,combine_widths]

/-- Count each block and assertion in its own coordinates. Relabeling the
    entire prefix when a new block is added is unnecessary for these fields. -/
def measureScript {n N : Nat} : GuardedPrograms.Script n N → Score
  | .pure p => measureBlocks p
  | .block (h:=h) prior cell => combine (measureScript prior) (fromWidths h (cell.rows.map List.length))
  | .constrain prior rows => combine (measureScript prior) (fromWidths 0 (rows.map List.length))

theorem script_widths {n N : Nat} (s : GuardedPrograms.Script n N) :
    measureScript s = fromWidths N ((GuardedPrograms.rows s).map List.length) := by
  induction s with
  | pure p => exact block_widths p
  | block prior cell ih =>
    simp only [measureScript,ih,GuardedPrograms.rows,GuardedPrograms.frame_lengths,combine_widths]
  | constrain prior rows ih =>
    simp only [measureScript,ih,GuardedPrograms.rows,List.map_append,combine_widths,Nat.add_zero]

theorem script_score {n N : Nat} (s : GuardedPrograms.Script n N) :
    measureScript s = score (GuardedPrograms.output s) := by
  have seen : (GuardedPrograms.output s).clauses.map List.length = (GuardedPrograms.rows s).map List.length := by
    simp [GuardedPrograms.output,FiniteCNF.formula,List.map_map,Function.comp_def]
  rw [script_widths,← seen]
  exact cnf_score _

def programScore {n : Nat} (s : State n) : Score := measureScript s.script

theorem program_score {n : Nat} (s : State n) :
    programScore s = score (GuardedPrograms.output s.script) := by
  exact script_score s.script

open DeletionReachBudget (Mode prepare)
open DeletionFallbackSelector (BudgetRequest budgetScore selectBudget)

def budgetMeasure (s k : Nat) (narrow : Bool) (mode : Mode) : Score :=
  programScore (prepare s k mode narrow).state

theorem budget_measure_eq (s k : Nat) (narrow : Bool) (mode : Mode) :
    budgetMeasure s k narrow mode = budgetScore s k narrow mode :=
  program_score _

def chooseBudget (s k : Nat) (narrow : Bool) (request : BudgetRequest) : Mode :=
  if k<s then
    match request with
    | .binary => .binary
    | .unary => .unary
    | _ => selectBudget (budgetMeasure s k narrow) (DeletionBudgetSelection.directAllowed s k) request
  else .direct

theorem choose_budget_eq (s k : Nat) (narrow : Bool) (request : BudgetRequest) :
    chooseBudget s k narrow request = DeletionBudgetSelection.choose s k narrow request := by
  have scores : budgetMeasure s k narrow = budgetScore s k narrow := funext (budget_measure_eq s k narrow)
  unfold chooseBudget DeletionBudgetSelection.choose
  rw [scores] <;> cases request <;> rfl

end NPFormal.DeletionProgramScore
