import DeletionParityGraph
import DeletionReachBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionParityReach
open TightCoverBudget DeletionLogic DeletionWarshall DeletionWarshallCircuit DeletionParityWalk

def paired {n : Nat} {s : State n} (r : Wires s (2*n)) : Wires s n :=
  fun i _ => r (port i false) (port i true)

theorem check_ports {n : Nat} (es : Edges n) (w : Fin n → Bool) :
    (∀ i,run (DeletionParityGraph.mark w (DeletionParityGraph.identity n) es)
      (List.finRange (2*n)) (port i false) (port i true)=false) ↔ Separated (DeletionParityGraph.Live es w) := by
  constructor
  · intro guard i path
    have yes := (DeletionParityGraph.reachable es w (port i false) (port i true)).mpr (Or.inr path)
    rw [guard i] at yes
    cases yes
  · intro valid i
    cases reached : run (DeletionParityGraph.mark w (DeletionParityGraph.identity n) es)
        (List.finRange (2*n)) (port i false) (port i true)
    · rfl
    · rcases (DeletionParityGraph.reachable es w _ _).mp reached with same | path
      · have impossible := congrArg parity same
        simp at impossible
      · exact False.elim (valid i path)

def reach {n : Nat} (s : State n) (es : Edges n) : State n :=
  let base := DeletionParityGraph.start s es
  let closed := DeletionSymmetricClosure.close base.state base.matrix
    (DeletionParityGraph.initial_symmetry s es) (List.finRange (2*n))
  preventCycles closed.state (paired closed.matrix)

theorem reach_valid {n : Nat} (s : State n) (es : Edges n) (w : Fin n → Bool) :
    (reach s es).valid w=true ↔ s.valid w=true ∧ DeletionFan.Bipartite (DeletionCliqueBudget.adjacent es) w := by
  let base := DeletionParityGraph.start s es
  let closed := DeletionSymmetricClosure.close base.state base.matrix
    (DeletionParityGraph.initial_symmetry s es) (List.finRange (2*n))
  change (preventCycles closed.state (paired closed.matrix)).valid w=true ↔ _
  rw [prevent_truth,closed.guard_eq,base.guard_eq]
  apply and_congr_right
  intro _
  have ports : (fun i : Fin n => read closed.state (paired closed.matrix) w i i)=
      fun i => run (DeletionParityGraph.mark w (DeletionParityGraph.identity n) es)
        (List.finRange (2*n)) (port i false) (port i true) := by
    funext i
    change read closed.state closed.matrix w (port i false) (port i true)=_
    rw [closed.values,base.values]
  rw [show (∀ i,read closed.state (paired closed.matrix) w i i=false) ↔
      (∀ i,run (DeletionParityGraph.mark w (DeletionParityGraph.identity n) es)
        (List.finRange (2*n)) (port i false) (port i true)=false) from
        Iff.of_eq (congrArg (fun q : Fin n → Bool => ∀ i,q i=false) ports)]
  exact (check_ports es w).trans
    ((bipartite_iff _ (DeletionParityGraph.live_symm es w)).trans (DeletionParityGraph.live_color es w))

def state {n : Nat} (es : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) : State n :=
  reach (DeletionReachBudget.prepare n k mode narrow).state es

def Source {n : Nat} (es : Edges n) (k : Nat) :=
  {w : Fin n → Bool // selectedCount w≤k ∧ DeletionFan.Bipartite (DeletionCliqueBudget.adjacent es) w}

theorem valid {n : Nat} (es : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode)
    (narrow : Bool) (w : Fin n → Bool) :
    (state es k mode narrow).valid w=true ↔
      selectedCount w≤k ∧ DeletionFan.Bipartite (DeletionCliqueBudget.adjacent es) w := by
  let start := DeletionReachBudget.prepare n k mode narrow
  exact (reach_valid start.state es w).trans (and_congr (start.valid w) Iff.rfl)

def output {n : Nat} (es : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) : CNF :=
  GuardedPrograms.output (state es k mode narrow).script

def witnesses {n : Nat} (es : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) :
    WitnessEquiv (Source es k) (Solutions satProblem (output es k mode narrow)) :=
  ((WitnessEquiv.refl _).restrict _ _ (fun w => (valid es k mode narrow w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (state es k mode narrow).script)

end NPFormal.DeletionParityReach
