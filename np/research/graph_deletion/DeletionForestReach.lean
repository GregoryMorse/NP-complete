import DeletionForestCircuit
import DeletionReachBudget
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionForestReach
open TightCoverBudget DeletionLogic DeletionReachBudget
open DeletionForestValidity (Ordered Forest Live)

def state {n : Nat} (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) : State n :=
  DeletionForestCircuit.reach (prepare n k mode narrow).state es

def Source {n : Nat} (es : Edges n) (k : Nat) :=
  {w : Fin n → Bool // selectedCount w≤k ∧ Forest (Live es w)}

theorem valid {n : Nat} (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) (ordered : Ordered es)
    (w : Fin n → Bool) :
    (state es k mode narrow).valid w=true ↔ selectedCount w≤k ∧ Forest (Live es w) := by
  let budget := prepare n k mode narrow
  exact (DeletionForestCircuit.reach_valid budget.state es ordered w).trans (and_congr (budget.valid w) Iff.rfl)

def output {n : Nat} (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) : CNF :=
  GuardedPrograms.output (state es k mode narrow).script

def witnesses {n : Nat} (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) (ordered : Ordered es) :
    WitnessEquiv (Source es k) (Solutions satProblem (output es k mode narrow)) :=
  ((WitnessEquiv.refl _).restrict _ _ (fun w => (valid es k mode narrow ordered w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (state es k mode narrow).script)

end NPFormal.DeletionForestReach
