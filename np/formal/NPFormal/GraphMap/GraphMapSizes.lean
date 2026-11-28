import NPFormal.GraphMap.GraphMapData
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapSizes
open FiniteDomainTables

def vertices (q : GraphMapRelations.Pair) : Nat × Nat := (q.sources,q.targets)

theorem active_vertex_vectors (mode : GraphMapRelations.Mode) (p : Instance)
    (normal : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p)
    (live : CSPCNF.bad p=false) :
    let core := ActiveTables.output p
    let s := TableIncidence.order core
    let d := CompactGraphMap.targetSize core
    vertices (TypedGraphMap.output p)=
      (if s≤1 then (s,d) else (2*s+3,s+3+d)) ∧
    vertices (CompactGraphMap.compile mode p normal typed).target=(s,d) := by
  dsimp only
  let core := ActiveTables.output p
  have no : ¬CSPCNF.bad p=true := by simp [live]
  have compactSame : (CompactGraphMap.compile mode p normal typed).target=CompactGraphMap.graph core := by
    simp [CompactGraphMap.compile,no,core]
  refine ⟨?_,by rw [compactSame]; rfl⟩
  by_cases tiny : TableIncidence.order core≤1
  · have exactSame : TypedGraphMap.output p=SmallGraphMap.graph core := by
      simp [TypedGraphMap.output,no,tiny,core]
    simp [exactSame,tiny,vertices,SmallGraphMap.graph,CompactGraphMap.targetSize,core]
  · have exactSame : TypedGraphMap.output p=GraphMapRelations.graph core := by
      simp [TypedGraphMap.output,no,tiny,core]
    simp [exactSame,tiny,vertices,GraphMapRelations.graph,GraphVertexCodec.pattern_shape,
      GraphVertexCodec.hostSize,core]

theorem strict_vertex_savings (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (live : CSPCNF.bad p.val.val=false) (large : 1<TableIncidence.order (ActiveTables.output p.val.val)) :
    let exact := TypedGraphMap.finite mode
    let divided := CompactGraphMap.finite mode
    1<divided.factor p ∧ (divided.map p).sources<(exact.map p).sources ∧
      (divided.map p).targets<(exact.map p).targets := by
  have sizes := active_vertex_vectors mode p.val.val p.val.property p.property live
  dsimp only at sizes ⊢
  have many : ¬TableIncidence.order (ActiveTables.output p.val.val)≤1 := Nat.not_le_of_gt large
  simp only [many,ite_false] at sizes
  have factors := CompactGraphMap.factor mode p
  rw [live] at factors
  simp only [Bool.false_eq_true,ite_false] at factors
  constructor
  · rw [factors]
    exact PermutationRanks.strict large
  · change (vertices (CompactGraphMap.compile mode p.val.val p.val.property p.property).target).1<
      (vertices (TypedGraphMap.output p.val.val)).1 ∧
      (vertices (CompactGraphMap.compile mode p.val.val p.val.property p.property).target).2<
      (vertices (TypedGraphMap.output p.val.val)).2
    rw [sizes.1,sizes.2]
    constructor <;> omega

def identifierFields (p : GraphMapData.Instance) : Nat × Nat × Nat :=
  let pattern := BinaryWidths.width (p.sources-1)
  let host := BinaryWidths.width (p.targets-1)
  (pattern,host,p.sources*host)

theorem false_vertex_minimum (mode : GraphMapRelations.Mode) (p : GraphMapData.Instance)
    (impossible : Solutions (GraphMapData.problem mode) p → False) : 1≤p.sources := by
  apply Nat.le_of_not_gt
  intro zero
  have empty : p.sources=0 := by omega
  let elim := fun i : Fin p.sources => (empty ▸ i : Fin 0)
  apply impossible
  refine ⟨(fun i => Fin.elim0 (elim i)),?_⟩
  exact ⟨fun a => Fin.elim0 (elim a),fun _ a => Fin.elim0 (elim a),fun _ a => Fin.elim0 (elim a)⟩

theorem exact_false_vertices (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (bad : CSPCNF.bad p.val.val=true) :
    ((GraphMapData.exactFinite mode).map p).sources=1 ∧
      ((GraphMapData.exactFinite mode).map p).targets=0 := by
  change (TypedGraphMap.output p.val.val).sources=1 ∧ (TypedGraphMap.output p.val.val).targets=0
  simp [TypedGraphMap.output,bad,TypedGraphMap.impossible]

theorem active_emitted_vertices (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance)
    (live : CSPCNF.bad p.val.val=false) :
    let s := TableIncidence.order (ActiveTables.output p.val.val)
    let d := CompactGraphMap.targetSize (ActiveTables.output p.val.val)
    let exact := (GraphMapData.exactFinite mode).map p
    let compact := (GraphMapData.factorialFinite mode).map p
    (exact.sources,exact.targets)=(if s≤1 then (s,d) else (2*s+3,s+3+d)) ∧
      (compact.sources,compact.targets)=(s,d) :=
  active_vertex_vectors mode p.val.val p.val.property p.property live

end NPFormal.GraphMapSizes
