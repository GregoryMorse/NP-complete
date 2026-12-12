import DeletionRegisteredCompiler
import DeletionSatSource
import DeletionPortNormalization
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionReciprocalCompiler
open DeletionCycleGraph (Edges)
open DeletionRegisteredCompiler (problem)
open DeletionPortNormalization (lexLE)
open DeletionBidirectedView (Acyclic Walk)
open TightCoverBudget (covers selectedCount)

def bidirect {n : Nat} (edges : Edges n) : Edges n :=
  (edges ++ edges.map Prod.swap).mergeSort lexLE

theorem arc_mem {n : Nat} (edges : Edges n) (a b : Fin n) :
    (a,b) ∈ bidirect edges ↔ (a,b) ∈ edges ∨ (b,a) ∈ edges := by
  rw [bidirect,(List.mergeSort_perm _ _).mem_iff,List.mem_append]
  constructor
  · intro h
    rcases h with direct | mirror
    · exact Or.inl direct
    · obtain ⟨⟨u,v⟩,member,equal⟩ := List.mem_map.mp mirror
      cases equal
      exact Or.inr member
  · rintro (direct | mirror)
    · exact Or.inl direct
    · exact Or.inr (List.mem_map.mpr ⟨(b,a),mirror,rfl⟩)

theorem arc_count {n : Nat} (edges : Edges n) : (bidirect edges).length = 2*edges.length := by
  simp [bidirect,List.length_mergeSort,Nat.two_mul]

theorem clean {n : Nat} (edges : Edges n) (unique : edges.Nodup)
    (ascending : ∀ e ∈ edges, e.1 < e.2) : DeletionFallbackCNF.Clean .directedVertex (bidirect edges) := by
  refine ⟨?_,?_,fun impossible => by cases impossible⟩
  · intro v loop
    rcases (arc_mem edges v v).mp loop with h | h <;> exact (Fin.lt_irrefl v) (ascending _ h)
  · apply (List.mergeSort_perm _ _).nodup_iff.mpr
    apply List.nodup_append.mpr
    refine ⟨unique,unique.map _ (fun x y ne eq => ne (congrArg Prod.swap eq)),?_⟩
    intro a forward b backward equal
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp backward
    subst a
    have ab := ascending _ forward
    have ba := ascending _ h
    exact Fin.lt_asymm ab ba

theorem bidirect_checked {n : Nat} (edges : Edges n) (ascending : ∀ e ∈ edges, e.1 < e.2) :
    DeletionBidirectedView.checked (bidirect edges) = true := by
  apply (DeletionBidirectedView.checked_iff _).mpr
  rintro ⟨a,b⟩ found
  have apart (u v : Fin n) (less : u < v) : u ≠ v := by
    rintro rfl
    exact Fin.lt_irrefl _ less
  rcases (arc_mem edges a b).mp found with direct | reverse
  · exact ⟨apart a b (ascending _ direct),(arc_mem edges b a).mpr (Or.inr direct)⟩
  · exact ⟨Ne.symm (apart b a (ascending _ reverse)),(arc_mem edges b a).mpr (Or.inl reverse)⟩

theorem base_membership {n : Nat} (edges : Edges n) (ascending : ∀ e ∈ edges, e.1 < e.2)
    (e : Fin n × Fin n) : e ∈ DeletionBidirectedView.base (bidirect edges) ↔ e ∈ edges := by
  obtain ⟨u,v⟩ := e
  simp only [DeletionBidirectedView.base,List.mem_filter,arc_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨direct | reverse,less⟩
    · exact direct
    · exact False.elim (Fin.lt_asymm less (ascending _ reverse))
  · intro found
    exact ⟨Or.inl found,ascending _ found⟩

def emit {n : Nat} (edges : Edges n) (unique : edges.Nodup)
    (ascending : ∀ e ∈ edges, e.1 < e.2) (k : Int) :
    DeletionRegisteredCompiler.Instance .directedVertex :=
  ⟨n,bidirect edges,k,clean edges unique ascending⟩

theorem exact_relation {n : Nat} (edges : Edges n) (unique : edges.Nodup)
    (ascending : ∀ e ∈ edges, e.1 < e.2) (k : Int) (w : Fin n → Bool) :
    (problem .directedVertex).valid (emit edges unique ascending k) w ↔
      covers edges w ∧ (selectedCount w : Int) ≤ k := by
  change DeletionCycleCNF.HitsCycles .directedVertex (bidirect edges) w ∧ (selectedCount w : Int) ≤ k ↔ _
  rw [DeletionDirectedCycleBridge.vertex _ (clean edges unique ascending).loopless,
    DeletionBidirectedView.acyclic_iff _ (bidirect_checked edges ascending)]
  exact and_congr ⟨fun h e mem => h e ((base_membership edges ascending e).mpr mem),
                    fun h e mem => h e ((base_membership edges ascending e).mp mem)⟩ Iff.rfl

private theorem base_simple (p : FiniteDomainTables.Instance) : (DeletionTupleGraph.baseEdges p).Nodup := by
  have allPairs : (PermutationMatrix.pairs (DeletionTupleGraph.conflict p).n).Nodup := by
    unfold PermutationMatrix.pairs
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro a _
      exact ((List.nodup_finRange _).filter _).map _ (fun _ _ different same => different (congrArg Prod.snd same))
    · apply (List.nodup_finRange _).imp
      intro a b different x inA y inB equal
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp inA
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp inB
      exact different (congrArg Prod.fst equal)
  unfold DeletionTupleGraph.baseEdges FiniteGraphCounts.edges
  exact allPairs.filter _

private theorem base_ascending (p : FiniteDomainTables.Instance)
    (e : DeletionTupleGraph.Vertex p × DeletionTupleGraph.Vertex p)
    (mem : e ∈ DeletionTupleGraph.baseEdges p) : e.1 < e.2 :=
  ((DeletionTupleGraph.edge_member_iff p e.1 e.2).mp mem).1

abbrev Tables (p : CNF) := DeletionSatSource.Tables p
abbrev base (p : CNF) := DeletionTupleGraph.baseEdges (Tables p)
abbrev coreSize (p : CNF) := (DeletionTupleGraph.conflict (Tables p)).n
abbrev tightBound (p : CNF) := coreSize p - TableIncidence.order (Tables p)

def live (p : CNF) : DeletionRegisteredCompiler.Instance .directedVertex :=
  emit (base p) (base_simple (Tables p)) (base_ascending (Tables p)) (tightBound p : Nat)

def dead : DeletionRegisteredCompiler.Instance .directedVertex :=
  emit ([] : Edges 0) (by simp) (by simp) (-1)

def output (p : CNF) : DeletionRegisteredCompiler.Instance .directedVertex :=
  if DeletionSatSource.Live p then live p else dead

def live_witnesses (p : CNF) (valid : DeletionSatSource.Live p) :
    WitnessEquiv (Solutions satProblem p) (Solutions (problem .directedVertex) (live p)) := by
  apply (DeletionSatSource.coreWitnesses p valid).trans
  apply (WitnessEquiv.refl _).restrict
  intro w
  change (covers (base p) w ∧ selectedCount w = tightBound p) ↔ (problem .directedVertex).valid (live p) w
  apply Iff.trans ?_ ((exact_relation (base p) (base_simple (Tables p)) (base_ascending (Tables p))
    (tightBound p : Nat) w).symm)
  constructor
  · rintro ⟨hits,bound⟩
    exact ⟨hits,by omega⟩
  · rintro ⟨hits,bound⟩
    have floor := DeletionCliqueBudget.cover_floor (base p) (DeletionTupleGraph.owner (Tables p))
      (DeletionTupleGraph.clique_blocks (Tables p)) w hits
    exact ⟨hits,Nat.le_antisymm (by omega) floor⟩

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) (Solutions (problem .directedVertex) (output p)) := by
  unfold output
  split
  · exact live_witnesses p ‹DeletionSatSource.Live p›
  · have emptyClause : ([] : List (Literal p.n)) ∈ LocalTupleClauses.clauses p := by
      exact Classical.byContradiction ‹¬DeletionSatSource.Live p›
    have noSource := SatIndependentSet.impossible p emptyClause
    have noTarget (w : Solutions (problem .directedVertex) dead) : False := by
      have count : (selectedCount w.val : Int) ≤ -1 := w.property.2
      omega
    exact ⟨fun w => (noSource w).elim,fun w => (noTarget w).elim,
      fun w => (noSource w).elim, fun w => (noTarget w).elim⟩

def reduction : ParsimoniousReduction NumericRoutes.threeSatProblem (problem .directedVertex) where
  map p := output p.val
  witnesses p := witnesses p.val

theorem parameters (p : CNF) :
    ((output p).n,(output p).edges.length,(output p).bound) =
      if DeletionSatSource.Live p then (coreSize p,2*(base p).length,(tightBound p : Int)) else (0,0,-1) := by
  by_cases h : DeletionSatSource.Live p
  · rw [show output p = live p by simp [output,h],ite_eq_left h]
    exact congrArg (fun m => (coreSize p,m,(tightBound p : Int))) (arc_count (base p))
  · rw [show output p = dead by simp [output,h],ite_eq_right h]
    change (0,(bidirect ([] : Edges 0)).length,(-1 : Int)) = _
    rw [arc_count]
    rfl

/-- In the same-label view, every edge requires both arcs, since retaining
    just its two endpoints must make the directed graph cyclic. -/
theorem required_arc {n : Nat} (edges candidate : Edges n)
    (loopless : ∀ v : Fin n, (v,v) ∉ candidate)
    (faithful : ∀ w : Fin n → Bool, Acyclic (fun a b => (a,b)∈candidate) w ↔ covers edges w)
    (u v : Fin n) (different : u ≠ v) (joined : (u,v) ∈ edges ∨ (v,u) ∈ edges) :
    (u,v) ∈ candidate := by
  apply Classical.byContradiction
  intro missing
  let mask : Fin n → Bool := fun i => !(decide (i = u ∨ i = v))
  have hit (x : Fin n) (unmarked : mask x = false) : x = u ∨ x = v := by
    change (!decide (x = u ∨ x = v)) = false at unmarked
    cases observed : decide (x = u ∨ x = v)
    · rw [observed] at unmarked
      contradiction
    · exact of_decide_eq_true observed
  have single (a b : Fin n) (path : Walk (fun i j => (i,j) ∈ candidate) mask a b) : a = v ∧ b = u := by
    induction path with
    | @step a b arc keep_a keep_b =>
      rcases hit a keep_a with rfl | rfl <;> rcases hit b keep_b with rfl | rfl
      · exact (loopless _ arc).elim
      · exact (missing arc).elim
      · exact ⟨rfl,rfl⟩
      · exact (loopless _ arc).elim
    | append _ _ first second => exact (different (first.2.symm.trans second.1)).elim
  have acyclic : Acyclic (fun a b => (a,b) ∈ candidate) mask := fun i path =>
    let h := single i i path
    different (h.2.symm.trans h.1)
  have cover := (faithful mask).mp acyclic
  rcases joined with direct | back
  · have failed := cover (u,v) direct
    simp [mask] at failed
  · have failed := cover (v,u) back
    simp [mask] at failed

theorem arc_minimum {n : Nat} (edges candidate : Edges n) (unique : edges.Nodup)
    (ascending : ∀ e ∈ edges, e.1 < e.2) (loopless : ∀ v : Fin n, (v,v) ∉ candidate)
    (faithful : ∀ w : Fin n → Bool, Acyclic (fun a b => (a,b)∈candidate) w ↔ covers edges w) :
    2*edges.length ≤ candidate.length := by
  rw [← arc_count]
  apply (clean edges unique ascending).simple.length_le_of_subset
  rintro ⟨a,b⟩ seen
  have either := (arc_mem edges a b).mp seen
  have ne : a ≠ b := by
    intro eq
    subst b
    exact (clean edges unique ascending).loopless a seen
  exact required_arc edges candidate loopless faithful a b ne either

end NPFormal.DeletionReciprocalCompiler
