import NPFormal.GraphMap.OrderedIncidenceCounts
import NPFormal.GraphMap.GraphMapSizes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OrderedGraphSizes
open FiniteDomainTables OrderedGraphMap OrderedArcCounts OrderedIncidenceCounts

def patternIncidences (p : Instance) : Nat := (p.tables.map (fun t => t.scope.length)).sum

def hostIncidences (p : Instance) : Nat := (p.tables.map (fun t => t.scope.length*t.tuples.length)).sum

def counts (p : Instance) (anchorVertices : Nat) : Nat × Nat × Nat × Nat :=
  (anchorVertices+order p,anchorVertices-1+2*order p+patternIncidences p,
    anchorVertices+hostCount p,anchorVertices-1+2*hostCount p+hostIncidences p)

def emitted (q : GraphMapData.Instance) : Nat × Nat × Nat × Nat :=
  (q.sources,(HamiltonianBounds.arcs q.pattern).length,q.targets,(HamiltonianBounds.arcs q.host).length)

theorem empty_arcs {n : Nat} (bits : Fin n → Fin n → Bool) (empty : ∀ i j,bits i j=false) :
    (HamiltonianBounds.arcs bits).length=0 := by
  have noEdges : HamiltonianBounds.arcs bits=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    have row : (List.finRange n).filter (fun j => i != j && bits i j) = [] :=
      List.filter_eq_nil_iff.mpr (by simp [empty])
    rw [row]
    rfl
  rw [noEdges]
  rfl

theorem edgeless_view {g : GraphMapRelations.Pair} (v : GraphMapBits.View g)
    (pattern : ∀ i j,¬g.pattern i j) (host : ∀ i j,¬g.host i j) :
    emitted (GraphMapData.ofView v)=(g.sources,0,g.targets,0) := by
  have cleanPattern i j : v.pattern i j=false :=
    Bool.eq_false_iff.mpr (fun arc => pattern i j ((v.pattern_spec i j).mp arc))
  have cleanHost i j : v.host i j=false :=
    Bool.eq_false_iff.mpr (fun arc => host i j ((v.host_spec i j).mp arc))
  change (g.sources,(HamiltonianBounds.arcs v.pattern).length,
    g.targets,(HamiltonianBounds.arcs v.host).length)=_
  rw [empty_arcs _ cleanPattern,empty_arcs _ cleanHost]

theorem inactive_reference (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (h : active p=false) : (finite mode).map p=(GraphMapData.exactFinite mode).map p := by
  simp [finite,result,h]

theorem emitted_false (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (bad : CSPCNF.bad p.val.val=true) : emitted ((finite mode).map p)=(1,0,0,0) := by
  have branch : active p=false := by simp [active,bad]
  rw [inactive_reference mode p branch]
  let original := p.val.val
  let v := GraphMapBits.exact original
  change emitted (GraphMapData.ofView v)=_
  have output : TypedGraphMap.output original=TypedGraphMap.impossible := by
    simp [TypedGraphMap.output,original,bad]
  rw [edgeless_view v (by rw [output]; exact fun _ _ e => e) (by rw [output]; exact fun _ _ e => e)]
  rw [output]
  rfl

theorem emitted_small (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (live : CSPCNF.bad p.val.val=false)
    (tiny : order (ActiveTables.output p.val.val)≤1) :
    let core := ActiveTables.output p.val.val
    emitted ((finite mode).map p)=(order core,0,hostCount core,0) := by
  dsimp only
  have branch : active p=false := by
    simp [active,live,Nat.not_lt_of_ge tiny]
  rw [inactive_reference mode p branch]
  let original := p.val.val
  let core := ActiveTables.output original
  let v := GraphMapBits.exact original
  change emitted (GraphMapData.ofView v)=(order core,0,hostCount core,0)
  have output : TypedGraphMap.output original=SmallGraphMap.graph core := by
    simp [TypedGraphMap.output,original,core,live,tiny]
  rw [edgeless_view v (by rw [output]; exact fun _ _ e => e) (by rw [output]; exact fun _ _ e => e)]
  rw [output]
  rfl

theorem pattern_arcs (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    (HamiltonianBounds.arcs (view p).pattern).length=last p+2*order p+patternIncidences p := by
  let labels := (finEnumeration (order p)).map (patternCandidates p).symm
  have size := arc_count (chosen p) (TypedIncidence.patternLinks (TableIncidence.needed p)) (patternIds p)
    (view p).pattern (view p).pattern_simple.1 (view p).pattern_spec labels (patternLinks p norm)
  simp only [labels,Enumeration.map,List.length_map,finEnumeration,List.length_finRange,pattern_count] at size
  exact size

theorem host_arcs (p : Instance) (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p) :
    (HamiltonianBounds.arcs (view p).host).length=last p+2*hostCount p+hostIncidences p := by
  let labels := (finEnumeration (hostCount p)).map (hostCandidates p).symm
  have size := arc_count (chosen p) (TableIncidence.links p) (hostIds p)
    (view p).host (view p).host_simple.1 (view p).host_spec labels (hostLinks p norm typed)
  simp only [labels,Enumeration.map,List.length_map,finEnumeration,List.length_finRange,host_count] at size
  exact size

theorem emitted_active (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (activeBranch : active p=true) :
    let core := ActiveTables.output p.val.val
    emitted ((finite mode).map p)=counts core (last core+1) := by
  dsimp only
  rw [show (finite mode).map p=GraphMapData.ofView (view (ActiveTables.output p.val.val)) from by
    simp [finite,result,activeBranch]
    rfl]
  let core := ActiveTables.output p.val.val
  have norm := ActiveTables.normal _ p.val.property
  have typed := ActiveTables.typed _ p.property
  change ((graph core).sources, (HamiltonianBounds.arcs (view core).pattern).length,
    (graph core).targets,(HamiltonianBounds.arcs (view core).host).length)=counts core (last core+1)
  rw [pattern_arcs _ norm,host_arcs _ norm typed]
  simp only [counts,Nat.add_sub_cancel]
  rfl

theorem host_candidates (p : Instance) :
    hostCount p=((List.finRange p.n).map (fun i => (p.domain i).length)).sum+
      (p.tables.map (fun t => t.tuples.length)).sum := by
  have h := GraphVertexCodec.host_shape p
  change order p+3+hostCount p = order p+3+_+_ at h
  omega

theorem closed_active_vector (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (activeBranch : active p=true) :
    let core := ActiveTables.output p.val.val
    let anchors := OrderedAttachments.startCount core.n core.tables.length+3
    let blocks := core.n+core.tables.length
    let candidates := ((List.finRange core.n).map (fun i => (core.domain i).length)).sum+
      (core.tables.map (fun t => t.tuples.length)).sum
    let incidences := (core.tables.map (fun t => t.scope.length)).sum
    let allowed := (core.tables.map (fun t => t.scope.length*t.tuples.length)).sum
    emitted ((finite mode).map p) =
      (anchors+blocks,anchors-1+2*blocks+incidences,anchors+candidates,anchors-1+2*candidates+allowed) := by
  dsimp only
  rw [emitted_active mode p activeBranch]
  simp only [counts,host_candidates,patternIncidences,hostIncidences,last]

def NoLarger (a b : Nat × Nat × Nat × Nat) : Prop :=
  a.1≤b.1 ∧ a.2.1≤b.2.1 ∧ a.2.2.1≤b.2.2.1 ∧ a.2.2.2≤b.2.2.2

theorem count_monotone (p : Instance) {a b : Nat} (h : a≤b) : NoLarger (counts p a) (counts p b) := by
  unfold NoLarger counts
  simp only
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem layout_minimum (p : Instance) (d : Nat)
    (other : OrderedSpine.Layout (order p) (d+2))
    (separated : ∀ (v : Fin p.n) (t : Fin p.tables.length),
      (other.attachment (TableIncidence.variableId p v)).1.val <
        (other.attachment (TableIncidence.tableId p t)).1.val) :
    NoLarger (counts p (last p+1)) (counts p (d+3)) := by
  apply count_monotone
  have bound := OrderedAttachments.separated_starts_minimum p.n p.tables.length d other separated
  change OrderedAttachments.startCount p.n p.tables.length+2+1≤d+3
  omega

theorem reference_dominance (p : Instance) :
    NoLarger (counts p (last p+1)) (counts p (order p+3)) := by
  apply count_monotone
  have bound := OrderedAttachments.reference_bound p.n p.tables.length
  change OrderedAttachments.startCount p.n p.tables.length+2+1≤p.n+p.tables.length+3
  omega

theorem factorial_vertex_savings (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (activeBranch : active p=true) :
    let exact := (finite mode).map p
    let divided := GraphMapData.factorialFinite mode
    1<divided.factor p ∧ (divided.map p).sources<exact.sources ∧ (divided.map p).targets<exact.targets := by
  have branches : CSPCNF.bad p.val.val=false ∧ 1<order (ActiveTables.output p.val.val) := by
    simpa [active] using activeBranch
  let core := ActiveTables.output p.val.val
  have compact := (GraphMapSizes.active_emitted_vertices mode p branches.1).2
  change (((GraphMapData.factorialFinite mode).map p).sources,
    ((GraphMapData.factorialFinite mode).map p).targets)=(order core,hostCount core) at compact
  have exactSize := emitted_active mode p activeBranch
  have pattern := congrArg (fun v : Nat × Nat × Nat × Nat => v.1) exactSize
  have host := congrArg (fun v : Nat × Nat × Nat × Nat => v.2.2.1) exactSize
  change ((finite mode).map p).sources=last core+1+order core at pattern
  change ((finite mode).map p).targets=last core+1+hostCount core at host
  have factor := (GraphMapSizes.strict_vertex_savings mode p branches.1 branches.2).1
  dsimp only
  change 1<(CompactGraphMap.finite mode).factor p ∧ _ ∧ _
  rw [pattern,host,show ((GraphMapData.factorialFinite mode).map p).sources=order core from
    congrArg Prod.fst compact,show ((GraphMapData.factorialFinite mode).map p).targets=hostCount core from
    congrArg Prod.snd compact]
  exact ⟨factor,by omega,by omega⟩

end NPFormal.OrderedGraphSizes
