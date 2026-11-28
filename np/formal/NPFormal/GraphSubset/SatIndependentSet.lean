import NPFormal.GraphSubset.LocalTupleClauses
import NPFormal.GraphSubset.LocalTupleRowCounts
import NPFormal.GraphSubset.LocalTupleGraph
import NPFormal.SubsetBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatIndependentSet

def dead : SubsetDuality.Instance := ⟨⟨0,fun _ _ => false,fun _ _ => rfl⟩,1⟩

theorem deadImpossible (w : Solutions (SubsetDuality.problem .independent) dead) : False := by
  have h : (1 : Int)≤(VertexSubsets.card w.val : Int) := w.property.1
  exact (by decide : ¬(1 : Int)≤0) h

abbrev sourceTables (p : CNF) := FiniteDomainTables.boolInstance (LocalTupleClauses.scopedTables p)

def output (p : CNF) : SubsetDuality.Instance :=
  if ([] : List (Literal p.n))∈LocalTupleClauses.clauses p then dead else LocalTupleGraph.live (sourceTables p)

theorem impossible (p : CNF) (empty : ([] : List (Literal p.n))∈LocalTupleClauses.clauses p)
    (w : Solutions satProblem p) : False := by
  have checked := (LocalTupleClauses.satisfied p w.val).mpr w.property
  have all := (PalomarBridge.satisfied_iff_all _ _).mp checked
  have h := List.all_eq_true.mp all [] empty
  contradiction

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p)
    (Solutions (SubsetDuality.problem .independent) (output p)) := by
  unfold output
  split
  · next empty =>
    exact ⟨fun w => (impossible p empty w).elim,fun w => (deadImpossible w).elim,
      fun w => (impossible p empty w).elim,fun w => (deadImpossible w).elim⟩
  · exact ((LocalTupleClauses.scopes p).trans (FiniteDomainTables.boolWitnesses (LocalTupleClauses.scopedTables p))).trans
      (LocalTupleGraph.liveWitnesses (sourceTables p) (LocalTupleClauses.normal p))

def reduction : ParsimoniousReduction NumericRoutes.threeSatProblem (SubsetDuality.problem .independent) where
  map p := output p.val
  witnesses p := witnesses p.val

theorem count_eq (p : CNF) [BEq (Solutions (SubsetDuality.problem .independent) (output p))]
    [LawfulBEq (Solutions (SubsetDuality.problem .independent) (output p))]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions (SubsetDuality.problem .independent) (output p))) :
    source.values.length=target.values.length :=
  witness_count_eq (witnesses p) source target

theorem capacities (p : CNF) : CompactEdgeArithmetic.capacities (sourceTables p) =
    List.replicate p.n 2 ++ ((sourceTables p).tables.map fun t => t.tuples.length) := by
  let f := sourceTables p
  have left : (fun i : Fin f.n => GraphVertexCodec.capacities f (i.castAdd f.tables.length))=(fun _ => 2) :=
    funext (GraphVertexCodec.variable_capacity f)
  have right : (fun i : Fin f.tables.length => GraphVertexCodec.capacities f (i.natAdd f.n))=
      (fun i => (f.tables.get i).tuples.length) := funext (GraphVertexCodec.table_capacity f)
  change (List.finRange (f.n+f.tables.length)).map (GraphVertexCodec.capacities f)=_
  simp only [List.finRange,List.map_ofFn,Function.comp_def,id_eq]
  have repeated : List.ofFn (fun _ : Fin f.n => (2 : Nat))=List.replicate p.n 2 := by
    calc
      _ = (List.finRange f.n).map (fun _ => 2) := by simp only [List.finRange,List.map_ofFn,Function.comp_def]
      _ = List.replicate f.n 2 := by simp [List.map_const']
      _ = _ := rfl
  rw [List.ofFn_add]
  change List.ofFn (fun i : Fin f.n => GraphVertexCodec.capacities f (i.castAdd f.tables.length)) ++
    List.ofFn (fun i : Fin f.tables.length => GraphVertexCodec.capacities f (i.natAdd f.n))=_
  rw [left,right,repeated]
  have read : List.ofFn f.tables.get=f.tables := List.ofFn_getElem
  change List.replicate p.n 2 ++ List.ofFn ((fun t : FiniteDomainTables.Table f.n => t.tuples.length) ∘ f.tables.get)=_
  rw [← List.map_ofFn,read]

theorem missing (p : CNF) : CompactEdgeArithmetic.missing (sourceTables p)=
    ((sourceTables p).tables.map fun t => t.tuples.length*t.scope.length).sum := by
  unfold CompactEdgeArithmetic.missing
  congr 1
  apply List.map_congr_left
  intro t _
  change t.tuples.length*((t.scope.map (fun _ => 1)).sum)=_
  simp only [List.map_const',List.length_map,List.sum_replicate_nat,Nat.mul_one]

def expected (p : CNF) : Nat × Nat × Nat :=
  if ([] : List (Literal p.n))∈LocalTupleClauses.clauses p then (0,0,1)
  else let t := (sourceTables p).tables
       (2*p.n+(t.map fun row => row.tuples.length).sum,
         p.n+(t.map fun row => LocalTupleGraph.pairs row.tuples.length+row.tuples.length*row.scope.length).sum,
         p.n+t.length)

def closedExpected (p : CNF) : Nat × Nat × Nat :=
  let rows := LocalTupleClauses.clauses p
  if ([] : List (Literal p.n))∈rows then (0,0,1)
  else (2*p.n+(rows.map fun row => 2^row.length-1).sum,
    p.n+(rows.map fun row =>
      let r := 2^row.length-1
      r*(r-1)/2+r*row.length).sum,
    p.n+rows.length)

theorem expected_closed (p : CNF) : expected p=closedExpected p := by
  unfold expected closedExpected
  dsimp only
  by_cases empty : ([] : List (Literal p.n))∈LocalTupleClauses.clauses p
  · simp only [ite_eq_left empty]
  · simp only [ite_eq_right empty]
    have sizes := LocalTupleClauses.shape p
    have vertices := congrArg (List.map (fun a : Nat × Nat => a.2)) sizes
    have edges := congrArg (List.map (fun a : Nat × Nat => LocalTupleGraph.pairs a.2+a.2*a.1)) sizes
    have blocks := congrArg List.length sizes
    simp only [List.map_map,Function.comp_def,LocalTupleGraph.pairs,FinitePairCounts.pairs_length] at vertices edges
    simp only [List.length_map] at blocks
    change (2*p.n+((sourceTables p).tables.map fun t => t.tuples.length).sum,
      p.n+((sourceTables p).tables.map fun t =>
        LocalTupleGraph.pairs t.tuples.length + t.tuples.length*t.scope.length).sum,
      p.n+(sourceTables p).tables.length)=_
    simp only [LocalTupleGraph.pairs,FinitePairCounts.pairs_length]
    rw [vertices,edges,blocks]

theorem emitted (p : CNF) :
    let q := SubsetBounds.parameters .independent (output p)
    let (n,m,k) := expected p
    q.vertices=n ∧ q.edges=m ∧ q.threshold=k ∧ q.thresholdBits=SignedWidths.width k ∧
      q.vertexIdBits=BinaryWidths.width (n-1) ∧ q.witnessBits=n ∧ q.kind=.independent ∧ q.atMost=false := by
  unfold output expected
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · let f := sourceTables p
    let vs := 2*p.n+(f.tables.map fun t => t.tuples.length).sum
    let es := p.n+(f.tables.map fun t => LocalTupleGraph.pairs t.tuples.length+t.tuples.length*t.scope.length).sum
    have v : (LocalTupleGraph.live f).graph.n=vs := by
      rw [LocalTupleGraph.host_vertices,capacities,List.sum_append]
      simp [vs,Nat.mul_comm] <;> rfl
    have e : GraphComplements.edgeCount (LocalTupleGraph.live f).graph=es := by
      rw [LocalTupleGraph.block_edges f (LocalTupleClauses.normal p)
        (TableTyping.boolean _ (LocalTupleClauses.normal p)),capacities,missing]
      simp only [List.map_append,List.sum_append,List.map_replicate,List.map_map,Function.comp_def]
      have combine (ts : List (FiniteDomainTables.Table p.n)) :
          (ts.map (fun t => LocalTupleGraph.pairs t.tuples.length)).sum+
            (ts.map (fun t => t.tuples.length*t.scope.length)).sum=
          (ts.map (fun t => LocalTupleGraph.pairs t.tuples.length+t.tuples.length*t.scope.length)).sum := by
        induction ts with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
      have two : LocalTupleGraph.pairs 2=1 := by decide
      rw [two,List.sum_replicate_nat,Nat.mul_one,Nat.add_assoc]
      exact congrArg (fun m => p.n+m) (combine f.tables)
    exact ⟨v,e,rfl,rfl,congrArg (fun x => BinaryWidths.width (x-1)) v,v,rfl,rfl⟩

end NPFormal.SatIndependentSet
