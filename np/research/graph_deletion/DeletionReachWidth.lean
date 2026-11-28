import DeletionBudgetWidth
import DeletionParityShape
import DeletionForestShape
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionReachWidth
open TightCoverBudget DeletionReachBudget DeletionLogic

theorem state_width {n : Nat} (s : State n) :
    TightCoverCNF.width (GuardedPrograms.output s.script)=ClauseCosts.width (GuardedPrograms.rows s.script) := by
  unfold TightCoverCNF.width
  rw [DeletionDirectedShape.output_lengths]
  rfl

theorem budget_small (n k : Nat) (mode : Mode) :
    TightCoverCNF.width (GuardedPrograms.output (prepare n k mode true).state.script)≤3 := by
  rw [state_width]
  exact DeletionBudgetWidth.prepare_small n k mode

theorem directed_vertex_small {n : Nat} (arcs : Edges n) (k : Nat) (mode : Mode) :
    TightCoverCNF.width (DeletionDirectedReach.vertexOutput arcs k mode true)≤3 :=
  DeletionDirectedShape.width_preserved _ (DeletionDirectedInit.vertexJobs arcs) (budget_small n k mode)

theorem directed_arc_small {n : Nat} (arcs : Edges n) (k : Nat) (mode : Mode) :
    TightCoverCNF.width (DeletionDirectedReach.arcOutput arcs k mode true)≤3 :=
  DeletionDirectedShape.width_preserved _ (DeletionDirectedInit.arcJobs arcs) (budget_small arcs.length k mode)

theorem forest_small {n : Nat} (edges : Edges n) (k : Nat) (mode : Mode) :
    TightCoverCNF.width (DeletionForestReach.output edges k mode true)≤3 :=
  DeletionForestShape.width_preserved _ edges (budget_small n k mode)

theorem parity_small {n : Nat} (edges : Edges n) (k : Nat) (mode : Mode) :
    TightCoverCNF.width (DeletionParityReach.output edges k mode true)≤3 :=
  DeletionParityShape.width_preserved _ edges (budget_small n k mode)

end NPFormal.DeletionReachWidth
