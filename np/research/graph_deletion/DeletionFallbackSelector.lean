import DeletionReachBudget
import TightCoverCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFallbackSelector
open DeletionReachBudget (Mode prepare)

/-- Production compares signed literal occurrences before the other CNF
    fields. A tie keeps the lexicographically first recipe name. -/
structure Score where
  literals : Nat
  variables : Nat
  clauses : Nat
  width : Nat

def score (f : CNF) : Score :=
  ⟨(f.clauses.map List.length).sum,f.n,f.clauses.length,TightCoverCNF.width f⟩

def Score.LE (a b : Score) : Prop :=
  a.literals<b.literals ∨ a.literals=b.literals ∧
    (a.variables<b.variables ∨ a.variables=b.variables ∧
      (a.clauses<b.clauses ∨ a.clauses=b.clauses ∧ a.width≤b.width))

instance (a b : Score) : Decidable (a.LE b) := by
  unfold Score.LE
  infer_instance

theorem score_refl (a : Score) : a.LE a := by
  simp [Score.LE]

theorem score_total (a b : Score) : a.LE b ∨ b.LE a := by
  unfold Score.LE
  omega

theorem score_trans {a b c : Score} (ab : a.LE b) (bc : b.LE c) : a.LE c := by
  unfold Score.LE at *
  omega

def prefer {A : Type} (cost : A → Score) (first second : A) : A :=
  if (cost first).LE (cost second) then first else second

theorem prefer_bounds {A : Type} (cost : A → Score) (first second : A) :
    (cost (prefer cost first second)).LE (cost first) ∧
      (cost (prefer cost first second)).LE (cost second) := by
  unfold prefer
  split
  · rename_i selected
    exact ⟨score_refl _,selected⟩
  · rename_i selected
    exact ⟨(score_total _ _).resolve_left selected,score_refl _⟩

inductive BudgetRequest where
  | auto | binary | direct | unary

def budgetScore (s k : Nat) (narrow : Bool) (mode : Mode) : Score :=
  score (GuardedPrograms.output (prepare s k mode narrow).state.script)

def automaticBudget (cost : Mode → Score) (directAllowed : Bool) : Mode :=
  let first := if directAllowed then prefer cost .binary .direct else .binary
  prefer cost first .unary

theorem automatic_budget_minimum (cost : Mode → Score) (directAllowed : Bool) :
    (cost (automaticBudget cost directAllowed)).LE (cost .binary) ∧
      (cost (automaticBudget cost directAllowed)).LE (cost .unary) ∧
      (directAllowed=true → (cost (automaticBudget cost directAllowed)).LE (cost .direct)) := by
  cases directAllowed
  · have h := prefer_bounds cost Mode.binary Mode.unary
    exact ⟨h.1,h.2,by intro allowed; cases allowed⟩
  · have h := prefer_bounds cost (prefer cost Mode.binary Mode.direct) Mode.unary
    have first := prefer_bounds cost Mode.binary Mode.direct
    exact ⟨score_trans h.1 first.1,h.2,fun _ => score_trans h.1 first.2⟩

def selectBudget (cost : Mode → Score) (directAllowed : Bool) (request : BudgetRequest) : Mode :=
  match request with
  | .auto => automaticBudget cost directAllowed
  | .binary => .binary
  | .unary => .unary
  | .direct => if directAllowed then .direct else automaticBudget cost false

inductive GraphRequest where
  | auto | cycles | reachability

inductive GraphRecipe where
  | cycles | reachability

structure Candidate (W : Type) (P : Problem) where
  output : P.Instance
  witnesses : WitnessEquiv W (Solutions P output)

def selectGraph {W : Type} {P : Problem} (tape : P.Instance → CNF) (request : GraphRequest)
    (cycles : Option (Unit → Candidate W P)) (reach : Unit → Candidate W P) :
    GraphRecipe × Candidate W P :=
  match request, cycles with
  | .reachability, _ | _, none => (.reachability,reach ())
  | .cycles, some ready => (.cycles,ready ())
  | .auto, some ready =>
    let c := ready ()
    let r := reach ()
    if (score (tape c.output)).LE (score (tape r.output)) then (.cycles,c) else (.reachability,r)

theorem graph_exhausted {W : Type} {P : Problem} (tape : P.Instance → CNF)
    (request : GraphRequest) (reach : Unit → Candidate W P) :
    selectGraph tape request none reach=(.reachability,reach ()) := by
  cases request <;> rfl

theorem graph_auto_minimum {W : Type} {P : Problem} (tape : P.Instance → CNF)
    (cycles reach : Unit → Candidate W P) :
    let cost := fun (t : Candidate W P) => score (tape t.output)
    let best := (selectGraph tape .auto (some cycles) reach).2
    (cost best).LE (cost (cycles ())) ∧ (cost best).LE (cost (reach ())) := by
  dsimp [selectGraph]
  split
  · rename_i chosen
    exact ⟨score_refl _,chosen⟩
  · rename_i chosen
    exact ⟨(score_total _ _).resolve_left chosen,score_refl _⟩

theorem graph_auto_tie {W : Type} {P : Problem} (tape : P.Instance → CNF)
    (cycles reach : Unit → Candidate W P)
    (tie : score (tape (cycles ()).output)=score (tape (reach ()).output)) :
    (selectGraph tape .auto (some cycles) reach).1=.cycles := by
  have ready : (score (tape (cycles ()).output)).LE (score (tape (reach ()).output)) :=
    tie ▸ score_refl _
  simp [selectGraph,ready]

end NPFormal.DeletionFallbackSelector
