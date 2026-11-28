import DeletionReachWidth
import NPFormal.MajorityClosure
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionWidthOptimum
open TightCoverBudget DeletionLogic MajorityClosure GadgetSubstitution
open DeletionWarshall (run diagonal)
open DeletionDirectedInit (Job mark vertexJobs arcJobs Allowed)

def singleton (i : Fin 3) (j : Fin 3) : Bool := decide (i=j)

theorem majority_of_singletons :
    combine (singleton 0) (singleton 1) (singleton 2)=(fun _ => false) := by
  funext i
  have bound := i.isLt
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases cases with h | h | h
  · have eq : i=0 := Fin.ext h
    subst i
    decide
  · have eq : i=1 := Fin.ext h
    subst i
    decide
  · have eq : i=2 := Fin.ext h
    subst i
    decide

theorem singleton_obstruction (relation : (Fin 3 → Bool) → Prop)
    (first : relation (singleton 0)) (second : relation (singleton 1)) (third : relation (singleton 2))
    (empty : ¬relation (fun _ => false)) : ¬Closed relation := by
  intro good
  have out := good _ _ _ first second third
  rw [majority_of_singletons] at out
  exact empty out

inductive Kind where | forest | vertex | arc | parity

def triangle : Edges 3 := [(0,1),(0,2),(1,2)]
def directedRing : Edges 3 := [(0,1),(1,2),(2,0)]

theorem triangle_ordered : DeletionForestValidity.Ordered triangle := by
  refine ⟨by decide,?_⟩
  intro e member
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

def relation (kind : Kind) (w : Fin 3 → Bool) : Prop :=
  selectedCount w≤1 ∧
    match kind with
    | .forest => DeletionForestValidity.Forest (DeletionForestValidity.Live triangle w)
    | .vertex => DeletionBidirectedView.Acyclic (fun i j => (i,j)∈directedRing) w
    | .arc => DeletionBidirectedView.Acyclic (DeletionDirectedInit.ArcPresent directedRing w) (fun _ => false)
    | .parity => DeletionFan.Bipartite (DeletionCliqueBudget.adjacent triangle) w

def trial (kind : Kind) : State 3 :=
  match kind with
  | .forest => DeletionForestReach.state triangle 1 .direct true
  | .vertex => DeletionDirectedReach.vertexState directedRing 1 .direct true
  | .arc => DeletionDirectedReach.arcState directedRing 1 .direct true
  | .parity => DeletionParityReach.state triangle 1 .direct true

theorem trial_correct (kind : Kind) (w : Fin 3 → Bool) :
    MemoizedPrograms.valid (trial kind).script w=true ↔ relation kind w := by
  rw [MemoizedPrograms.valid_correct]
  cases kind
  · exact DeletionForestReach.valid triangle 1 .direct true triangle_ordered w
  · exact DeletionDirectedReach.vertex_valid directedRing 1 .direct true (by decide) w
  · exact DeletionDirectedReach.arc_valid directedRing 1 .direct true (by decide) w
  · exact DeletionParityReach.valid triangle 1 .direct true w

def noDirectedCycle {n m : Nat} (jobs : List (Job n m)) (w : Fin m → Bool) : Bool :=
  let closed := run (mark w (fun _ _ => false) jobs) (List.finRange n)
  (List.finRange n).all (fun i => !(closed i i))

theorem no_directed_cycle {n m : Nat} (jobs : List (Job n m)) (w : Fin m → Bool)
    (simple : (jobs.map Job.edge).Nodup) :
    noDirectedCycle jobs w=true ↔ DeletionBidirectedView.Acyclic (Allowed jobs w) (fun _ => false) := by
  simp only [noDirectedCycle,List.all_eq_true,List.mem_finRange,true_implies,Bool.not_eq_true']
  rw [diagonal]
  constructor
  · intro clean i path
    exact clean i (DeletionDirectedInit.walk_map (fun a b step _ _ =>
      ⟨(DeletionDirectedInit.base_truth jobs simple w a b).mpr step,rfl,rfl⟩) path)
  · intro clean i path
    exact clean i (DeletionDirectedInit.walk_map (fun a b step _ _ =>
      ⟨(DeletionDirectedInit.base_truth jobs simple w a b).mp step,rfl,rfl⟩) path)

def noOddCycle (w : Fin 3 → Bool) : Bool :=
  let lifted := DeletionParityGraph.mark w (DeletionParityGraph.identity 3) triangle
  let closed := run lifted (List.finRange 6)
  (List.finRange 3).all (fun i => !(closed (DeletionParityWalk.port i false) (DeletionParityWalk.port i true)))

theorem no_odd_cycle (w : Fin 3 → Bool) :
    noOddCycle w=true ↔ DeletionFan.Bipartite (DeletionCliqueBudget.adjacent triangle) w := by
  simp only [noOddCycle,List.all_eq_true,List.mem_finRange,true_implies,Bool.not_eq_true']
  exact (DeletionParityReach.check_ports triangle w).trans
    ((DeletionParityWalk.bipartite_iff _ (DeletionParityGraph.live_symm triangle w)).trans
      (DeletionParityGraph.live_color triangle w))

def check (kind : Kind) (w : Fin 3 → Bool) : Bool :=
  decide (selectedCount w≤1) && match kind with
  | .forest => DeletionForestValidity.scan DeletionForestValidity.initial w triangle
  | .vertex => noDirectedCycle (vertexJobs directedRing) w
  | .arc => noDirectedCycle (arcJobs directedRing) w
  | .parity => noOddCycle w

theorem check_correct (kind : Kind) (w : Fin 3 → Bool) : check kind w=true ↔ relation kind w := by
  rw [check.eq_def,Bool.and_eq_true,decide_eq_true_iff,relation.eq_def]
  apply and_congr_right
  intro _
  cases kind
  · exact DeletionForestValidity.valid_initial triangle w triangle_ordered
  · have unique : ((vertexJobs directedRing).map Job.edge).Nodup := by
      rw [DeletionDirectedInit.vertex_order]
      decide
    exact (no_directed_cycle _ w unique).trans (DeletionDirectedInit.vertex_acyclic _ w)
  · have unique : ((arcJobs directedRing).map Job.edge).Nodup := by
      rw [DeletionDirectedInit.arc_order]
      decide
    exact (no_directed_cycle _ w unique).trans (DeletionDirectedInit.arc_acyclic directedRing w)
  · exact no_odd_cycle w

theorem seed_verdicts (kind : Kind) :
    check kind (singleton 0)=true ∧ check kind (singleton 1)=true ∧
    check kind (singleton 2)=true ∧ check kind (fun _ => false)=false := by
  cases kind <;> decide

theorem not_closed (kind : Kind) : ¬Closed (relation kind) := by
  obtain ⟨yes₀,yes₁,yes₂,no⟩ := seed_verdicts kind
  apply singleton_obstruction _ ((check_correct _ _).mp yes₀) ((check_correct _ _).mp yes₁) ((check_correct _ _).mp yes₂)
  intro impossible
  have yes := (check_correct _ _).mpr impossible
  rw [no] at yes
  cases yes

def retained {n : Nat} (s : State n) (i : Fin n) : Fin s.N := (input s i).var

theorem script_projected {n : Nat} (s : State n) (w : Fin n → Bool) :
    s.valid w=true ↔ Projected (GuardedPrograms.rows s.script) (retained s) w := by
  let e := GuardedPrograms.rawWitnesses s.script
  have port (q : {x // evaluate .cnf (GuardedPrograms.guards s.script)
      (FunctionalBlocks.Program.eval (GuardedPrograms.program s.script) x)=true}) :
      project (retained s) (e.encode q).val=q.val := by
    rw [GuardedPrograms.encode_eval s.script q]
    funext i
    exact input_values s i q.val
  constructor
  · intro accepted
    let q : {x // s.valid x=true} := ⟨w,accepted⟩
    exact ⟨(e.encode q).val,(e.encode q).property,port q⟩
  · rintro ⟨t,good,projection⟩
    let q := e.decode ⟨t,good⟩
    have back : q.val=w := calc
      q.val = project (retained s) (e.encode q).val := (port q).symm
      _ = project (retained s) t := congrArg (fun x => project (retained s) x.val) (e.encode_decode ⟨t,good⟩)
      _ = w := projection
    exact back ▸ q.property

theorem trial_projected (kind : Kind) (w : Fin 3 → Bool) :
    relation kind w ↔ Projected (GuardedPrograms.rows (trial kind).script) (retained (trial kind)) w := by
  rw [←trial_correct kind w,MemoizedPrograms.valid_correct]
  exact script_projected (trial kind) w

theorem projected_width_lower {V : Type} (kind : Kind) (rows : Formula V) (retain : Fin 3 → V)
    (meaning : ∀ w,relation kind w ↔ Projected rows retain w) : ∃ row∈rows,3≤row.length :=
  MajorityClosure.width_lower _ (not_closed kind) rows retain meaning

theorem counted_width_lower {n : Nat} (kind : Kind) (rows : Formula (Fin n)) (retain : Fin 3 → Fin n)
    (q : Nat) (positive : 0<q) (counted : Counted (relation kind) rows retain q) : ∃ row∈rows,3≤row.length :=
  MajorityClosure.counted_width_lower _ (not_closed kind) rows retain q positive counted

theorem trial_width (kind : Kind) : ClauseCosts.width (GuardedPrograms.rows (trial kind).script)=3 := by
  have above : ClauseCosts.width (GuardedPrograms.rows (trial kind).script)≤3 := by
    rw [←DeletionReachWidth.state_width]
    cases kind
    · exact DeletionReachWidth.forest_small triangle 1 .direct
    · exact DeletionReachWidth.directed_vertex_small directedRing 1 .direct
    · exact DeletionReachWidth.directed_arc_small directedRing 1 .direct
    · exact DeletionReachWidth.parity_small triangle 1 .direct
  obtain ⟨row,used,wide⟩ := projected_width_lower kind _ _ (trial_projected kind)
  have below := (ClauseCosts.width_le _ _).mp (Nat.le_refl _) row used
  exact Nat.le_antisymm above (Nat.le_trans wide below)

end NPFormal.DeletionWidthOptimum
