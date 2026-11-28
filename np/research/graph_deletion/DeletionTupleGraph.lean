import DeletionCliqueAdapters
import NPFormal.GraphSubset.SatIndependentSet
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionTupleGraph
open FiniteDomainTables TableIncidence

abbrev conflict (p : Instance) := (LocalTupleGraph.live p).graph
abbrev Candidate (p : Instance) := CompactGraphMap.Candidate p
abbrev Vertex (p : Instance) := Fin (conflict p).n
abbrev owner (p : Instance) := LocalTupleGraph.owner p

def vertex (p : Instance) (a : Candidate p) : Vertex p :=
  (CompactGraphMap.candidateIds p).encode a

def candidate (p : Instance) (v : Vertex p) : Candidate p :=
  (CompactGraphMap.candidateIds p).decode v

theorem vertex_candidate (p : Instance) (v : Vertex p) : vertex p (candidate p v)=v :=
  (CompactGraphMap.candidateIds p).encode_decode v

theorem owner_vertex (p : Instance) (a : Candidate p) : owner p (vertex p a)=a.1 :=
  congrArg Sigma.fst ((CompactGraphMap.candidateIds p).decode_encode a)

theorem in_block (p : Instance) (v : Vertex p) (i : Fin (order p)) (h : owner p v=i) :
    ∃ a : labelType p i, vertex p ⟨i,a⟩=v :=
  ⟨h ▸ (candidate p v).2,
    (congrArg (vertex p) (LocalTupleGraph.cast_pair (candidate p v) i h)).trans (vertex_candidate p v)⟩

theorem same_block (p : Instance) (i : Fin (order p)) (a b : labelType p i)
    (distinct : vertex p ⟨i,a⟩≠vertex p ⟨i,b⟩) : a≠b := by
  intro equal
  subst b
  exact distinct rfl

theorem distinct_blocks (p : Instance) (a b : Candidate p) (different : a.1≠b.1) :
    vertex p a≠vertex p b := by
  intro same
  exact different ((owner_vertex p a).symm.trans ((congrArg (owner p) same).trans (owner_vertex p b)))

theorem different_block_cases (p : Instance) (i : Fin (order p)) :
    (∃ v,i=variableId p v) ∨ (∃ t,i=tableId p t) := by
  apply Fin.addCases (motive:=fun j =>
    (∃ v,j=variableId p v) ∨ (∃ t,j=tableId p t)) ?_ ?_ i
  · exact fun v => Or.inl ⟨v,rfl⟩
  · exact fun t => Or.inr ⟨t,rfl⟩

theorem conflict_offdiagonal (p : Instance) (u v : Vertex p) (apart : u≠v) :
    (conflict p).adjacent u v= !((LocalTupleGraph.host p).adjacent u v) :=
  GraphComplements.offdiagonal (LocalTupleGraph.host p) u v apart

theorem no_conflict_between_blocks (p : Instance) (a b : Candidate p) (different : a.1≠b.1)
    (forward : ¬needed p a.1 b.1) (backward : ¬needed p b.1 a.1) :
    (conflict p).adjacent (vertex p a) (vertex p b)=false := by
  have host : (LocalTupleGraph.host p).adjacent (vertex p a) (vertex p b)=true := by
    apply ((GraphMapBits.compact p).host_spec _ _).mpr
    change CompactMapWitnesses.Compatible (needed p) (links p)
      (candidate p (vertex p a)) (candidate p (vertex p b))
    unfold candidate vertex
    rw [(CompactGraphMap.candidateIds p).decode_encode,(CompactGraphMap.candidateIds p).decode_encode]
    rcases Nat.lt_or_gt_of_ne (fun same => different (Fin.ext same)) with less | less
    · exact Or.inl ⟨less,fun h => (forward h).elim⟩
    · exact Or.inr ⟨less,fun h => (backward h).elim⟩
  exact (conflict_offdiagonal p _ _ (distinct_blocks p a b different)).trans (congrArg Bool.not host)

theorem at_incidence (p : Instance) (v : Fin p.n) (t : Fin p.tables.length)
    (a : labelType p (variableId p v)) (b : labelType p (tableId p t)) :
    links p (variableId p v) (tableId p t) a b ↔
      v∈(p.tables.get t).scope ∧ ∀ c : Fin (p.tables.get t).scope.length,
        (p.tables.get t).scope.get c=v →
        ((p.domain v).get (readVariable p v a),(readTable p t b).val) ∈
          HiddenTableCodec.tuplesAt (p.tables.get t) c := by
  rw [← IncidenceDecisions.links_iff,IncidenceDecisions.linksBit,
    IncidenceDecisions.variableSlot_at,IncidenceDecisions.tableSlot_at]
  exact IncidenceDecisions.local_iff p v t a b

theorem mismatch_edge (p : Instance) (v : Fin p.n) (t : Fin p.tables.length)
    (a : labelType p (variableId p v)) (b : labelType p (tableId p t))
    (c : Fin (p.tables.get t).scope.length) (atVariable : (p.tables.get t).scope.get c=v)
    (diff : ((p.tables.get t).tuples.get (readTable p t b))[c.val]?≠
      some ((p.domain v).get (readVariable p v a))) :
    (conflict p).adjacent (vertex p ⟨variableId p v,a⟩) (vertex p ⟨tableId p t,b⟩)=true := by
  let u := vertex p ⟨variableId p v,a⟩
  let z := vertex p ⟨tableId p t,b⟩
  have order := left_before_right p v t
  have apart : variableId p v≠tableId p t :=
    fun eq => (Nat.ne_of_lt order) (congrArg Fin.val eq)
  have distinct : u≠z := distinct_blocks p _ _ apart
  have host : (LocalTupleGraph.host p).adjacent u z=false := by
    apply Bool.eq_false_iff.mpr
    intro joined
    have compatible := ((GraphMapBits.compact p).host_spec u z).mp joined
    change CompactMapWitnesses.Compatible (needed p) (links p)
      (candidate p (vertex p ⟨variableId p v,a⟩)) (candidate p (vertex p ⟨tableId p t,b⟩)) at compatible
    unfold candidate vertex at compatible
    rw [(CompactGraphMap.candidateIds p).decode_encode,(CompactGraphMap.candidateIds p).decode_encode] at compatible
    rcases compatible with good | reversed
    · have member : v∈(p.tables.get t).scope := atVariable ▸ List.get_mem _ c
      have link := good.2 ⟨v,t,rfl,rfl,member⟩
      have cell := ((at_incidence p v t a b).mp link).2 c atVariable
      exact diff ((HiddenTableCodec.coordinate _ c _ _).mp cell)
    · exact (Nat.not_lt_of_ge (Nat.le_of_lt order)) reversed.1
  exact (conflict_offdiagonal p u z distinct).trans (congrArg Bool.not host)

def baseEdges (p : Instance) : TightCoverBudget.Edges (conflict p).n :=
  FiniteGraphCounts.edges (conflict p).adjacent

theorem edge_member_iff (p : Instance) (u v : Vertex p) :
    (u,v)∈baseEdges p ↔ u.val<v.val ∧ (conflict p).adjacent u v=true := by
  simp only [baseEdges,FiniteGraphCounts.edges,List.mem_filter,PermutationMatrix.mem_pairs]

theorem conflict_iff (p : Instance) (u v : Vertex p) :
    DeletionCliqueBudget.adjacent (baseEdges p) u v ↔ (conflict p).adjacent u v=true := by
  simp only [DeletionCliqueBudget.adjacent,edge_member_iff]
  constructor
  · rintro (forward | backward)
    · exact forward.2
    · exact ((conflict p).symmetric u v).trans backward.2
  · intro joined
    have apart : u.val≠v.val := by
      intro equal
      have same : u=v := Fin.ext equal
      subst v
      have empty := GraphComplements.diagonal (LocalTupleGraph.host p) u
      change (GraphComplements.complement (LocalTupleGraph.host p)).adjacent u u=true at joined
      rw [empty] at joined
      contradiction
    rcases Nat.lt_or_gt_of_ne apart with less | greater
    · exact Or.inl ⟨less,joined⟩
    · exact Or.inr ⟨greater,((conflict p).symmetric v u).trans joined⟩

theorem clique_blocks (p : Instance) : DeletionCliqueBudget.cliques (baseEdges p) (owner p) := by
  intro u v different same
  apply (conflict_iff p u v).mpr
  exact (conflict_offdiagonal p u v different).trans
    (congrArg Bool.not (LocalTupleGraph.within p u v same))

theorem cast_injective {A B : Type} (types : A=B) : Function.Injective (fun a : A => types ▸ a) := by
  cases types
  exact fun _ _ equal => equal

theorem variable_index_injective (p : Instance) (v : Fin p.n) :
    Function.Injective (readVariable p v) :=
  cast_injective (SplitProduct.left_type (variableType p) (tableType p) v)

theorem row_index_injective (p : Instance) (t : Fin p.tables.length) :
    Function.Injective (readTable p t) :=
  cast_injective (SplitProduct.right_type (variableType p) (tableType p) t)

theorem variable_label_injective (p : Instance) (v : Fin p.n) :
    Function.Injective (fun a => (p.domain v).get (readVariable p v a)) := by
  intro a b same
  apply variable_index_injective p v
  apply Fin.ext
  exact (p.domain_unique v).eq_of_getElem_eq (readVariable p v a).isLt (readVariable p v b).isLt same

theorem distinct_row_column (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (t : Fin p.tables.length) (a b : labelType p (tableId p t)) (distinct : a≠b) :
    ∃ c : Fin (p.tables.get t).scope.length,
      ((p.tables.get t).tuples.get (readTable p t a))[c.val]?≠
      ((p.tables.get t).tuples.get (readTable p t b))[c.val]? := by
  let block := p.tables.get t
  let rowA := block.tuples.get (readTable p t a)
  let rowB := block.tuples.get (readTable p t b)
  have shape := normal block (List.get_mem p.tables t)
  have lenA := shape.2.2 rowA (List.get_mem _ _)
  have lenB := shape.2.2 rowB (List.get_mem _ _)
  apply Classical.byContradiction
  intro none
  have equal : rowA=rowB := by
    apply List.ext_getElem?
    intro c
    by_cases valid : c<block.scope.length
    · exact Classical.byContradiction (fun failure => none ⟨⟨c,valid⟩,failure⟩)
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  apply distinct
  apply row_index_injective p t
  apply Fin.ext
  exact shape.2.1.eq_of_getElem_eq (readTable p t a).isLt (readTable p t b).isLt equal

theorem protect_row_pair (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (t : Fin p.tables.length) (a b : labelType p (tableId p t)) (different : a≠b) :
    DeletionCliqueBudget.protectedEdge (baseEdges p) (owner p)
      (vertex p ⟨tableId p t,a⟩,vertex p ⟨tableId p t,b⟩) := by
  obtain ⟨c,disagree⟩ := distinct_row_column p normal t a b different
  let v := (p.tables.get t).scope.get c
  refine ⟨variableId p v,?_,?_⟩
  · rw [owner_vertex]
    exact fun equal => (Nat.ne_of_lt (left_before_right p v t)) (congrArg Fin.val equal)
  · intro u block
    obtain ⟨choice,rfl⟩ := in_block p u (variableId p v) block
    by_cases matchesA :
        ((p.tables.get t).tuples.get (readTable p t a))[c.val]?=
          some ((p.domain v).get (readVariable p v choice))
    · apply Or.inr
      apply (conflict_iff p _ _).mpr
      exact ((conflict p).symmetric _ _).trans (mismatch_edge p v t choice b c rfl
        (fun matchesB => disagree (matchesA.trans matchesB.symm)))
    · apply Or.inl
      exact (conflict_iff p _ _).mpr
        (((conflict p).symmetric _ _).trans (mismatch_edge p v t choice a c rfl matchesA))

theorem protect_variable_pair (p : Instance) (v : Fin p.n)
    (a b : labelType p (variableId p v)) (distinct : a≠b)
    (t : Fin p.tables.length) (uses : v∈(p.tables.get t).scope) :
    DeletionCliqueBudget.protectedEdge (baseEdges p) (owner p)
      (vertex p ⟨variableId p v,a⟩,vertex p ⟨variableId p v,b⟩) := by
  obtain ⟨c,atVariable⟩ := List.mem_iff_get.mp uses
  refine ⟨tableId p t,?_,?_⟩
  · rw [owner_vertex]
    exact fun equal => (Nat.ne_of_lt (left_before_right p v t)) (congrArg Fin.val equal.symm)
  · intro u block
    obtain ⟨row,rfl⟩ := in_block p u (tableId p t) block
    by_cases matchesA :
        ((p.tables.get t).tuples.get (readTable p t row))[c.val]?=
          some ((p.domain v).get (readVariable p v a))
    · apply Or.inr
      exact (conflict_iff p _ _).mpr (mismatch_edge p v t b row c atVariable (fun matchesB =>
        distinct (variable_label_injective p v (Option.some.inj (matchesA.symm.trans matchesB)))))
    · exact Or.inl ((conflict_iff p _ _).mpr (mismatch_edge p v t a row c atVariable matchesA))

def onlyNeighbor (p : Instance) (u v : Vertex p) : Bool :=
  (List.finRange (conflict p).n).all (fun x => !(conflict p).adjacent u x || (x==v))

theorem only_neighbor_iff (p : Instance) (u v : Vertex p) :
    onlyNeighbor p u v=true ↔ ∀ x,(conflict p).adjacent u x=true → x=v := by
  simp only [onlyNeighbor,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro h x joined
    rcases h x with absent | fixed
    · rw [absent] at joined
      contradiction
    · exact fixed
  · intro h x
    cases joined : (conflict p).adjacent u x
    · exact Or.inl rfl
    · exact Or.inr (h x joined)

def isolated (p : Instance) (e : Vertex p × Vertex p) : Bool :=
  onlyNeighbor p e.1 e.2 && onlyNeighbor p e.2 e.1

def used (p : Instance) (v : Fin p.n) : Prop :=
  ∃ t : Fin p.tables.length,v∈(p.tables.get t).scope

theorem binary_labels (p : Instance) (v : Fin p.n) (binary : (p.domain v).length=2)
    (a b c : labelType p (variableId p v)) (different : a≠b) : c=a ∨ c=b := by
  have bound (x : labelType p (variableId p v)) : (readVariable p v x).val<2 := by
    have fits : (readVariable p v x).val<(p.domain v).length := (readVariable p v x).isLt
    exact Nat.lt_of_lt_of_le fits (Nat.le_of_eq binary)
  have values : (readVariable p v a).val≠(readVariable p v b).val :=
    fun equal => different (variable_index_injective p v (Fin.ext equal))
  have one := bound a
  have two := bound b
  have three := bound c
  have sides : (readVariable p v c).val=(readVariable p v a).val ∨
      (readVariable p v c).val=(readVariable p v b).val := by omega
  exact sides.imp (fun equal => variable_index_injective p v (Fin.ext equal))
    (fun equal => variable_index_injective p v (Fin.ext equal))

theorem unused_only_neighbor (p : Instance) (v : Fin p.n) (binary : (p.domain v).length=2)
    (a b : labelType p (variableId p v)) (different : a≠b) (unused : ¬used p v) :
    onlyNeighbor p (vertex p ⟨variableId p v,a⟩) (vertex p ⟨variableId p v,b⟩)=true := by
  apply (only_neighbor_iff p _ _).mpr
  intro x adjacent
  by_cases own : owner p x=variableId p v
  · obtain ⟨c,rfl⟩ := in_block p x (variableId p v) own
    rcases binary_labels p v binary a b c different with same | same
    · subst c
      have empty : (conflict p).adjacent (vertex p ⟨variableId p v,a⟩) (vertex p ⟨variableId p v,a⟩)=false :=
        GraphComplements.diagonal (LocalTupleGraph.host p) _
      rw [empty] at adjacent
      contradiction
    · subst c
      rfl
  · let first : Candidate p := ⟨variableId p v,a⟩
    let last := candidate p x
    have separate : first.1≠last.1 := fun equal => own equal.symm
    have outbound : ¬needed p first.1 last.1 := by
      rintro ⟨w,t,same,_,member⟩
      have same' : v=w := variable_injective p same
      subst w
      exact unused ⟨t,member⟩
    have inbound : ¬needed p last.1 first.1 := by
      rintro ⟨_,t,_,same,_⟩
      exact (Nat.ne_of_lt (left_before_right p v t)) (congrArg Fin.val same)
    have no := no_conflict_between_blocks p first last separate outbound inbound
    change (conflict p).adjacent (vertex p first) (vertex p (candidate p x))=false at no
    rw [vertex_candidate] at no
    have clash : (conflict p).adjacent (vertex p first) x=true := adjacent
    rw [no] at clash
    contradiction

theorem unused_isolated (p : Instance) (v : Fin p.n) (binary : (p.domain v).length=2)
    (a b : labelType p (variableId p v)) (different : a≠b) (unused : ¬used p v) :
    isolated p (vertex p ⟨variableId p v,a⟩,vertex p ⟨variableId p v,b⟩)=true :=
  (Bool.and_eq_true _ _).mpr ⟨unused_only_neighbor p v binary a b different unused,
    unused_only_neighbor p v binary b a different.symm unused⟩

def fan (p : Instance) : DeletionFan.Fan (conflict p).n where
  edges := baseEdges p
  width :=
    let widths := Vector.ofFn (n:=(baseEdges p).length) (fun i => if isolated p ((baseEdges p).get i) then 2 else 1)
    fun i => widths[i.val]
  loopless e member := fun equal => (Nat.ne_of_lt ((edge_member_iff p e.1 e.2).mp member).1)
    (congrArg Fin.val equal)

theorem fan_edge (p : Instance) (i : Fin (fan p).edges.length) :
    DeletionFan.edge (fan p) i=(baseEdges p).get i := rfl

theorem width_from_isolation (p : Instance) (i : Fin (fan p).edges.length) :
    (fan p).width i=(if isolated p ((baseEdges p).get i) then 2 else 1) :=
  GraphMapBits.cached_apply _ i

theorem bundle_cases (p : Instance) (i : Fin (fan p).edges.length) :
    (fan p).width i=1 ∨ (fan p).width i=2 := by
  rw [width_from_isolation]
  cases isolated p ((baseEdges p).get i) <;> decide

theorem protect_one_copy (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (binary : ∀ v,(p.domain v).length=2) (i : Fin (fan p).edges.length)
    (single : (fan p).width i=1)
    (within : owner p (DeletionFan.edge (fan p) i).1=owner p (DeletionFan.edge (fan p) i).2) :
    DeletionCliqueBudget.protectedEdge (baseEdges p) (owner p) (DeletionFan.edge (fan p) i) := by
  let e := (baseEdges p).get i
  change owner p e.1=owner p e.2 at within
  change DeletionCliqueBudget.protectedEdge (baseEdges p) (owner p) e
  have distinct := (fan p).loopless e (List.get_mem _ _)
  have protectedIn (block : Fin (order p)) (first : owner p e.1=block)
      (protect : ∀ a b : labelType p block,a≠b → (vertex p ⟨block,a⟩,vertex p ⟨block,b⟩)=e →
        DeletionCliqueBudget.protectedEdge (baseEdges p) (owner p) (vertex p ⟨block,a⟩,vertex p ⟨block,b⟩)) :
      DeletionCliqueBudget.protectedEdge (baseEdges p) (owner p) e := by
    obtain ⟨a,left⟩ := in_block p e.1 block first
    obtain ⟨b,right⟩ := in_block p e.2 block (within.symm.trans first)
    have apart : a≠b := same_block p block a b (fun same => distinct (left.symm.trans (same.trans right)))
    have pair : (vertex p ⟨block,a⟩,vertex p ⟨block,b⟩)=e := Prod.ext left right
    exact pair ▸ protect a b apart pair
  rcases different_block_cases p (owner p e.1) with ⟨v,first⟩ | ⟨t,first⟩
  · apply protectedIn (variableId p v) first
    intro a b apart pair
    by_cases usedHere : used p v
    · obtain ⟨t,member⟩ := usedHere
      exact protect_variable_pair p v a b apart t member
    · have isolatedEdge : isolated p e=true := pair ▸ unused_isolated p v (binary v) a b apart usedHere
      rw [width_from_isolation] at single
      change (if isolated p e then 2 else 1)=1 at single
      rw [isolatedEdge] at single
      contradiction
  · exact protectedIn (tableId p t) first (fun a b ne _ => protect_row_pair p normal t a b ne)

def partition (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (binary : ∀ v,(p.domain v).length=2) (fits : order p≤(conflict p).n) :
    DeletionCliqueAdapters.Partition (fan p) (order p) :=
  ⟨owner p,fits,clique_blocks p,fun i => by rcases bundle_cases p i with h | h <;> omega,
    protect_one_copy p normal binary⟩

end NPFormal.DeletionTupleGraph
