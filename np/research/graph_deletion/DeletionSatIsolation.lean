import DeletionSatIsolationEdges
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSatIsolation
open DeletionTupleGraph DeletionSatSource TableIncidence

def unusedBit (p : CNF) (v : Fin p.n) : Bool :=
  (List.finRange (Tables p).tables.length).all (fun t => !((Tables p).tables.get t).scope.contains v)

theorem unused_bit_iff (p : CNF) (v : Fin p.n) : unusedBit p v=true ↔ ¬used (Tables p) v := by
  simp only [unusedBit,used,List.all_eq_true,List.mem_finRange,forall_const,Bool.not_eq_true',not_exists]
  apply forall_congr'
  intro t
  exact Bool.eq_false_iff.trans (not_congr List.contains_iff_mem)

theorem used_in_normalized_clause (p : CNF) (v : Fin p.n) :
    used (Tables p) v ↔ ∃ row∈LocalTupleClauses.clauses p,v∈LocalTupleClauses.rawScope row := by
  let compileRow := fun r : List (Literal p.n) =>
    FiniteDomainTables.boolTable (ScopedTables.clauseTable (r.map ScopedTables.signed))
  have tables : (Tables p).tables=(LocalTupleClauses.clauses p).map compileRow := by
    unfold Tables SatIndependentSet.sourceTables FiniteDomainTables.boolInstance LocalTupleClauses.scopedTables
      ScopedTables.output LocalTupleClauses.output
    dsimp only
    rw [List.map_map] <;> rfl
  have scope (r : List (Literal p.n)) (member : r∈LocalTupleClauses.clauses p) :
      (compileRow r).scope=LocalTupleClauses.rawScope r :=
    LocalTupleClauses.scope_eq r (LocalTupleClauses.unique_variables p r member)
  have located : used (Tables p) v ↔ ∃ t∈(Tables p).tables,v∈t.scope := by
    constructor
    · rintro ⟨i,seen⟩
      exact ⟨_,List.get_mem _ i,seen⟩
    · rintro ⟨t,present,seen⟩
      obtain ⟨i,render⟩ := List.mem_iff_get.mp present
      exact ⟨i,Eq.mpr (congrArg (fun t : FiniteDomainTables.Table p.n => v∈t.scope) render) seen⟩
  rw [located,tables]
  constructor
  · rintro ⟨t,present,uses⟩
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp present
    refine ⟨r,member,?_⟩
    exact (scope r member) ▸ uses
  · rintro ⟨r,member,uses⟩
    exact ⟨compileRow r,List.mem_map.mpr ⟨r,member,rfl⟩,(scope r member).symm ▸ uses⟩

def unusedCount (p : CNF) : Nat := ((List.finRange p.n).filter (unusedBit p)).length

theorem doubled_isolated_length (p : FiniteDomainTables.Instance) :
    DeletionCliqueAdapters.doubled (fan p)=((baseEdges p).filter (isolated p)).length := by
  have tested : (fun i : Fin (fan p).edges.length => decide ((fan p).width i=2))=
      (fun i => isolated p ((baseEdges p).get i)) := by
    funext i
    rw [width_from_isolation]
    cases isolated p ((baseEdges p).get i) <;> rfl
  have ordered : (List.finRange (baseEdges p).length).map (baseEdges p).get=baseEdges p := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    exact List.ofFn_getElem
  unfold DeletionCliqueAdapters.doubled
  rw [tested]
  change ((List.finRange (baseEdges p).length).filter (fun i => isolated p ((baseEdges p).get i))).length=_
  have filter := congrArg (fun es : TightCoverBudget.Edges (conflict p).n => (es.filter (isolated p)).length) ordered
  simpa only [List.filter_map,List.length_map,Function.comp_def] using filter

theorem base_edges_nodup (f : FiniteDomainTables.Instance) : (baseEdges f).Nodup := by
  have edgeRanks : ((FirstTrueStar.strictPairs (conflict f).n).values.map Subtype.val)=
      PermutationMatrix.pairs (conflict f).n := by
    simp [FirstTrueStar.strictPairs,List.map_pmap,List.attach_map_subtype_val]
  have pairDistinct : (PermutationMatrix.pairs (conflict f).n).Nodup := edgeRanks ▸
    (FirstTrueStar.strictPairs (conflict f).n).nodup.map Subtype.val
      (fun _ _ diff same => diff (Subtype.ext same))
  exact pairDistinct.filter _

theorem doubled_unused (p : CNF) (live : Live p) :
    DeletionCliqueAdapters.doubled (fan (Tables p))=unusedCount p := by
  let f := Tables p
  let unused := (List.finRange p.n).filter (unusedBit p)
  let byVariable := unused.map (variableEdge p)
  let byEdge := (baseEdges f).filter (isolated f)
  have uniqueEdges : byEdge.Nodup := (base_edges_nodup f).filter _
  have uniqueVariables : byVariable.Nodup :=
    ((List.nodup_finRange p.n).filter _).map _ (fun _ _ ne eq => ne (variable_edge_injective p eq))
  have same e : e∈byEdge ↔ e∈byVariable := by
    constructor
    · intro included
      have ⟨edge,alone⟩ := List.mem_filter.mp included
      obtain ⟨v,free,left,right⟩ := isolated_edge_is_unused_pair p live e edge alone
      exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,(unused_bit_iff p v).mpr free⟩,
        variable_edge_unique p v e edge left right⟩
    · intro included
      obtain ⟨v,free,rfl⟩ := List.mem_map.mp included
      exact List.mem_filter.mpr ⟨variable_edge_member p v,
        variable_edge_isolated p v ((unused_bit_iff p v).mp (List.mem_filter.mp free).2)⟩
  have lengths := Nat.le_antisymm
    (uniqueEdges.length_le_of_subset (fun e h => (same e).mp h))
    (uniqueVariables.length_le_of_subset (fun e h => (same e).mpr h))
  rw [doubled_isolated_length]
  simpa only [byEdge,byVariable,unused,unusedCount,List.length_map] using lengths

theorem base_dimensions (p : CNF) (live : Live p) :
    ((conflict (Tables p)).n,(baseEdges (Tables p)).length,order (Tables p))=SatIndependentSet.closedExpected p := by
  have sizes := SatIndependentSet.emitted p
  rw [SatIndependentSet.expected_closed] at sizes
  have graph : SatIndependentSet.output p=LocalTupleGraph.live (Tables p) := ite_eq_right live
  rw [graph] at sizes
  generalize SatIndependentSet.closedExpected p=params at sizes ⊢
  obtain ⟨n,m,q⟩ := params
  obtain ⟨vertices,edges,bound,_⟩ := sizes
  have budget : (order (Tables p) : Int)=(q : Int) := bound
  exact Prod.ext vertices (Prod.ext edges (Int.ofNat_inj.mp budget))

theorem live_sizes (p : CNF) (live : Live p) :
    let n := (conflict (Tables p)).n
    let m := (baseEdges (Tables p)).length
    let a := unusedCount p
    let g := (output p).graph
    (DeletionFan.emittedVertices g).length=n+m+a ∧ (DeletionFan.emittedEdges g).length=3*m+2*a ∧
    (DeletionPorts.emittedVertices g).length=2*n+2*a ∧ (DeletionPorts.emittedEdges g).length=n+2*m+4*a ∧
    (output p).budget=(n : Int)-(order (Tables p) : Int) := by
  dsimp only
  have graph : output p=liveTarget p := ite_eq_right live
  rw [graph]
  have sizes := DeletionCliqueAdapters.mixed_sizes (fan (Tables p)) (bundle_cases (Tables p))
  rw [doubled_unused p live] at sizes
  exact ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,Int.ofNat_sub (capacity p live)⟩

/-- Simultaneous vertex and edge bounds against the former uniform
    constructors. Their undirected fans use k+1 satellites, and their
    directed connectors use k+1 length-two paths per direction. -/
theorem no_larger_than_uniform_reference (p : CNF) (live : Live p) :
    let n := (conflict (Tables p)).n
    let m := (baseEdges (Tables p)).length
    let k := n-order (Tables p)
    let r := k+1
    let g := (output p).graph
    (DeletionFan.emittedVertices g).length≤n+r*m ∧
    (DeletionFan.emittedEdges g).length≤(2*r+1)*m ∧
    (DeletionPorts.emittedVertices g).length≤2*n+2*(r*m) ∧
    (DeletionPorts.emittedEdges g).length≤n+4*(r*m) := by
  dsimp only
  let n := (conflict (Tables p)).n
  let m := (baseEdges (Tables p)).length
  let k := n-order (Tables p)
  let a := unusedCount p
  have sizes := live_sizes p live
  change (DeletionFan.emittedVertices (output p).graph).length=n+m+a ∧
    (DeletionFan.emittedEdges (output p).graph).length=3*m+2*a ∧
    (DeletionPorts.emittedVertices (output p).graph).length=2*n+2*a ∧
    (DeletionPorts.emittedEdges (output p).graph).length=n+2*m+4*a ∧ _ at sizes
  have within : a≤m := by
    change unusedCount p≤(baseEdges (Tables p)).length
    rw [← doubled_unused p live,doubled_isolated_length]
    exact List.length_filter_le _ _
  have declared : a≤p.n := by
    change ((List.finRange p.n).filter (unusedBit p)).length≤p.n
    simpa only [List.length_finRange] using List.length_filter_le (unusedBit p) (List.finRange p.n)
  have budget : p.n≤k := by
    have total := capacity_with_variables p live
    change p.n+order (Tables p)≤n at total
    dsimp only [k]
    omega
  obtain ⟨fanN,fanM,portN,portM,_⟩ := sizes
  change _≤n+(k+1)*m ∧ _≤(2*(k+1)+1)*m ∧ _≤2*n+2*((k+1)*m) ∧ _≤n+4*((k+1)*m)
  rw [fanN,fanM,portN,portM,show (2*(k+1)+1)*m=2*((k+1)*m)+m by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]]
  by_cases zero : k=0
  · have noUnused : a=0 := by omega
    simp only [zero,Nat.zero_add,Nat.one_mul,noUnused]
    omega
  · have copies : 2≤k+1 := by omega
    have uniform := Nat.mul_le_mul_right m copies
    omega

end NPFormal.DeletionSatIsolation
