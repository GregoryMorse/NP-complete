import NPFormal.GraphMap.CompactEdgeCapacities
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactEdgeArithmetic
open FiniteDomainTables CompactEdgeCapacities

def crossList : List Nat → Nat
  | [] => 0
  | x::xs => x*xs.sum + crossList xs

theorem square_split (values : List Nat) :
    2*crossList values+(values.map (fun d => d*d)).sum=values.sum*values.sum := by
  induction values with
  | nil => rfl
  | cons d rest ih =>
    simp only [crossList,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm rest.sum d]
    omega

theorem cross_square (values : List Nat) :
    crossList values=(values.sum*values.sum-(values.map (fun d => d*d)).sum)/2 := by
  have split := square_split values
  omega

theorem pairs_succ (n : Nat) :
    PermutationMatrix.pairs (n+1) =
      ((List.finRange n).map (fun j => (0,j.succ))) ++
      ((PermutationMatrix.pairs n).map fun p => (p.1.succ,p.2.succ)) := by
  simp [PermutationMatrix.pairs,List.finRange_succ,List.map_flatMap,List.flatMap_map,
    List.filter_map,List.map_map,Function.comp_def]
  rw [show (List.finRange n).filter (fun _ => true)=List.finRange n from
    List.filter_eq_self.mpr (fun _ _ => rfl)]

theorem scale_sum {A : Type} (xs : List A) (factor : Nat) (w : A → Nat) :
    (xs.map (fun a => factor*w a)).sum=factor*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.mul_add]

theorem weighted_pairs (n : Nat) (d : Fin n → Nat) :
    ((PermutationMatrix.pairs n).map (fun e => d e.1*d e.2)).sum =
      crossList ((List.finRange n).map d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs_succ,List.map_append,List.sum_append,List.map_map,List.map_map,
      List.finRange_succ,List.map_cons,List.map_map,crossList]
    simp only [Function.comp_def]
    rw [scale_sum,ih (fun i => d i.succ)]

def capacities (p : Instance) : List Nat :=
  (List.finRange (TableIncidence.order p)).map (GraphVertexCodec.capacities p)

theorem capacity_sum (p : Instance) : (capacities p).sum=CompactGraphMap.targetSize p :=
  (SequentialSlots.size_eq_sum _ _).symm

theorem cross_formula (p : Instance) :
    crossCapacity p=(CompactGraphMap.targetSize p*CompactGraphMap.targetSize p-
      ((capacities p).map (fun d => d*d)).sum)/2 := by
  have h := weighted_pairs (TableIncidence.order p) (GraphVertexCodec.capacities p)
  change crossCapacity p=crossList (capacities p) at h
  rw [h,cross_square,capacity_sum]

def missing (p : Instance) : Nat :=
  (p.tables.map (fun t => t.tuples.length*((t.scope.map (fun v => (p.domain v).length-1)).sum))).sum

theorem subtract_units {A : Type} (entries : List A) (count : A → Nat)
    (positive : ∀ x∈entries,0<count x) :
    entries.length+(entries.map (fun x => count x-1)).sum=(entries.map count).sum := by
  induction entries with
  | nil => rfl
  | cons a rest ih =>
    have first := positive a (by simp)
    have later := ih (fun x m => positive x (by simp [m]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem table_capacity (p : Instance) (typed : TableLabels.WellTyped p) (t : Table p.n)
    (member : t∈p.tables) :
    t.scope.length*t.tuples.length+
      t.tuples.length*((t.scope.map (fun v => (p.domain v).length-1)).sum)=
      ((t.scope.map (fun v => (p.domain v).length)).sum)*t.tuples.length := by
  by_cases empty : t.tuples.length=0
  · simp [empty]
  · let row : Fin t.tuples.length := ⟨0,by omega⟩
    have shape := typed t member (t.tuples.get row) (List.get_mem _ _)
    have weights := subtract_units t.scope (fun v => (p.domain v).length) (by
      intro v inc
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp inc
      exact List.length_pos_of_mem (shape.member i))
    rw [← weights,Nat.add_mul]
    rw [Nat.mul_comm t.tuples.length]

theorem capacity_difference (p : Instance) (typed : TableLabels.WellTyped p) :
    needCapacity p-(p.tables.map (fun t => t.scope.length*t.tuples.length)).sum=missing p := by
  have law (ts : List (Table p.n)) (h : ts⊆p.tables) :
      (ts.map (fun t => t.scope.length*t.tuples.length)).sum+
      (ts.map (fun t => t.tuples.length*((t.scope.map (fun v => (p.domain v).length-1)).sum))).sum =
        (ts.map (fun t => ((t.scope.map (fun v => (p.domain v).length)).sum)*t.tuples.length)).sum := by
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      have head := table_capacity p typed t (h (by simp))
      have tail := ih (fun _ mem => h (by simp [mem]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have full := law p.tables (fun _ h => h)
  change (p.tables.map (fun t => t.scope.length*t.tuples.length)).sum+missing p=needCapacity p at full
  omega

theorem host_formula (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (typed : TableLabels.WellTyped p) :
    (FiniteGraphCounts.edges (GraphMapBits.compact p).host).length =
      (CompactGraphMap.targetSize p*CompactGraphMap.targetSize p-
        ((capacities p).map (fun d => d*d)).sum)/2-missing p := by
  rw [compact_host_edges p norm typed,cross_formula,capacity_difference p typed]

def emitted (q : GraphMapData.Instance) : Nat × Nat × Nat × Nat :=
  (q.sources,(FiniteGraphCounts.edges q.pattern).length,q.targets,(FiniteGraphCounts.edges q.host).length)

theorem ofView_cast {g h : GraphMapRelations.Pair} (same : g=h) (v : GraphMapBits.View g) :
    GraphMapData.ofView (cast (congrArg GraphMapBits.View same) v)=GraphMapData.ofView v := by
  cases same
  rfl

theorem live_view (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (live : CSPCNF.bad p.val.val=false) :
    (GraphMapData.factorialFinite mode).map p=
      GraphMapData.ofView (GraphMapBits.compact (ActiveTables.output p.val.val)) := by
  change GraphMapData.ofView (GraphMapBits.counted mode p.val.val p.val.property p.property)=_
  unfold GraphMapBits.counted
  split
  · next bad => simp [live] at bad
  · apply ofView_cast
    simp [CompactGraphMap.compile,live]

theorem live_emitted (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (live : CSPCNF.bad p.val.val=false) :
    let core := ActiveTables.output p.val.val
    let order := TableIncidence.order core
    let host := CompactGraphMap.targetSize core
    emitted ((GraphMapData.factorialFinite mode).map p) =
      (order,order*(order-1)/2,host,(host*host-((capacities core).map (fun d => d*d)).sum)/2-missing core) := by
  dsimp only
  rw [live_view mode p live]
  let core := ActiveTables.output p.val.val
  change ((CompactGraphMap.graph core).sources,(FiniteGraphCounts.edges (GraphMapBits.compact core).pattern).length,
    (CompactGraphMap.graph core).targets,(FiniteGraphCounts.edges (GraphMapBits.compact core).host).length)=_
  rw [CompactEdgeBalance.pattern_edges,host_formula core (ActiveTables.normal _ p.val.property)
    (ActiveTables.typed _ p.property)]
  rfl

theorem false_emitted (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (bad : CSPCNF.bad p.val.val=true) :
    emitted ((GraphMapData.factorialFinite mode).map p)=(1,0,0,0) := by
  have graph : (GraphMapData.factorialFinite mode).map p=
      GraphMapData.ofView (GraphMapBits.impossible false) := by
    change GraphMapData.ofView (GraphMapBits.counted mode p.val.val p.val.property p.property)=_
    unfold GraphMapBits.counted
    split
    · apply ofView_cast
      simp [CompactGraphMap.compile,bad]
    · contradiction
  rw [graph]
  rfl

theorem binary_emitted (mode : GraphMapRelations.Mode) (p : CSPCNF.binaryProblem.Instance) :
    emitted ((GraphMapData.factorialBinary mode).map p)=
      emitted ((GraphMapData.factorialFinite mode).map (TableTyping.toFinite.map p)) := rfl

theorem comparison (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (active : OrderedGraphMap.active p=true) :
    let exact := OrderedGraphSizes.emitted ((OrderedGraphMap.finite mode).map p)
    let divided := emitted ((GraphMapData.factorialFinite mode).map p)
    (¬ OrderedGraphSizes.NoLarger exact divided) ∧
      (OrderedGraphSizes.NoLarger divided exact ↔
        divided.2.1≤exact.2.1 ∧ divided.2.2.2≤exact.2.2.2) := by
  dsimp only
  obtain ⟨_,pattern,host⟩ := OrderedGraphSizes.factorial_vertex_savings mode p active
  constructor
  · intro dominance
    exact Nat.not_le_of_gt pattern dominance.1
  · constructor
    · intro dominance
      exact ⟨dominance.2.1,dominance.2.2.2⟩
    · intro bends
      exact ⟨Nat.le_of_lt pattern,bends.1,Nat.le_of_lt host,bends.2⟩

end NPFormal.CompactEdgeArithmetic
