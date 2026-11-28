import DeletionDirectedInit
import DeletionReachBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionDirectedReach
open TightCoverBudget DeletionLogic DeletionWarshall DeletionWarshallCircuit DeletionDirectedInit
open DeletionBidirectedView (Acyclic Walk)

def reach {n m : Nat} (s : State m) (jobs : List (Job n m)) : State m :=
  let base := DeletionDirectedInit.build s jobs
  let r := close base.state base.matrix (List.finRange n)
  preventCycles r.state r.matrix

theorem reach_valid {n m : Nat} (s : State m) (jobs : List (Job n m)) (nodup : (jobs.map Job.edge).Nodup)
    (w : Fin m → Bool) :
    (reach s jobs).valid w=true ↔ s.valid w=true ∧ Acyclic (Allowed jobs w) (fun _ => false) := by
  let base := DeletionDirectedInit.build s jobs
  let r := close base.state base.matrix (List.finRange n)
  change (preventCycles r.state r.matrix).valid w=true ↔ _
  rw [prevent_truth,r.guard_eq,base.guard_eq,r.values,base.values,diagonal]
  apply and_congr_right
  intro _
  constructor
  · intro good i path
    exact good i (walk_map (fun a b arc _ _ => ⟨(base_truth jobs nodup w a b).mpr arc,rfl,rfl⟩) path)
  · intro good i path
    exact good i (walk_map (fun a b arc _ _ => ⟨(base_truth jobs nodup w a b).mp arc,rfl,rfl⟩) path)

def vertexState {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) : State n :=
  reach (DeletionReachBudget.prepare n k mode narrow).state (vertexJobs arcs)

def arcState {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) : State arcs.length :=
  reach (DeletionReachBudget.prepare arcs.length k mode narrow).state (arcJobs arcs)

def VertexSource {n : Nat} (arcs : Edges n) (k : Nat) :=
  {w : Fin n → Bool // selectedCount w≤k ∧ Acyclic (fun i j => (i,j)∈arcs) w}

def ArcSource {n : Nat} (arcs : Edges n) (k : Nat) :=
  {w : Fin arcs.length → Bool // selectedCount w≤k ∧ Acyclic (ArcPresent arcs w) (fun _ => false)}

theorem vertex_valid {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode)
    (narrow : Bool) (simple : arcs.Nodup) (w : Fin n → Bool) :
    (vertexState arcs k mode narrow).valid w=true ↔
      selectedCount w≤k ∧ Acyclic (fun i j => (i,j)∈arcs) w := by
  let start := DeletionReachBudget.prepare n k mode narrow
  have same : ((vertexJobs arcs).map Job.edge).Nodup := (vertex_order arcs).symm ▸ simple
  exact (reach_valid start.state _ same w).trans (and_congr (start.valid w) (vertex_acyclic arcs w))

theorem arc_valid {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode)
    (narrow : Bool) (simple : arcs.Nodup) (w : Fin arcs.length → Bool) :
    (arcState arcs k mode narrow).valid w=true ↔
      selectedCount w≤k ∧ Acyclic (ArcPresent arcs w) (fun _ => false) := by
  let start := DeletionReachBudget.prepare arcs.length k mode narrow
  have same : ((arcJobs arcs).map Job.edge).Nodup := (arc_order arcs).symm ▸ simple
  exact (reach_valid start.state _ same w).trans (and_congr (start.valid w) (arc_acyclic arcs w))

def vertexOutput {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) : CNF :=
  GuardedPrograms.output (vertexState arcs k mode narrow).script

def arcOutput {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) : CNF :=
  GuardedPrograms.output (arcState arcs k mode narrow).script

def vertexWitnesses {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode)
    (narrow : Bool) (simple : arcs.Nodup) :
    WitnessEquiv (VertexSource arcs k) (Solutions satProblem (vertexOutput arcs k mode narrow)) :=
  ((WitnessEquiv.refl _).restrict _ _ (fun w => (vertex_valid arcs k mode narrow simple w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (vertexState arcs k mode narrow).script)

def arcWitnesses {n : Nat} (arcs : Edges n) (k : Nat) (mode : DeletionReachBudget.Mode)
    (narrow : Bool) (simple : arcs.Nodup) :
    WitnessEquiv (ArcSource arcs k) (Solutions satProblem (arcOutput arcs k mode narrow)) :=
  ((WitnessEquiv.refl _).restrict _ _ (fun w => (arc_valid arcs k mode narrow simple w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (arcState arcs k mode narrow).script)

end NPFormal.DeletionDirectedReach
