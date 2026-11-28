import DeletionSatSource
import NPFormal.CSP.StarTupleBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSatIsolation
open DeletionTupleGraph DeletionSatSource TableIncidence

def variableLabel (p : CNF) (v : Fin p.n) (bit : Bool) : labelType (Tables p) (variableId (Tables p) v) :=
  let f := Tables p
  cast (show Fin 2=labelType f (variableId f v) from
    (SplitProduct.left_type (variableType f) (tableType f) v).symm) (if bit then 1 else 0)

theorem variable_labels_differ (p : CNF) (v : Fin p.n) :
    variableLabel p v false≠variableLabel p v true := by
  intro same
  let f := Tables p
  let ty : Fin 2=labelType f (variableId f v) := (SplitProduct.left_type (variableType f) (tableType f) v).symm
  have transported : cast ty (0 : Fin 2)=cast ty 1 := same
  have eq : (0 : Fin 2)=1 := cast_injective ty transported
  exact (by decide : (0 : Fin 2)≠1) eq

def variableVertex (p : CNF) (v : Fin p.n) (bit : Bool) : Vertex (Tables p) :=
  vertex (Tables p) ⟨variableId (Tables p) v,variableLabel p v bit⟩

theorem variable_owner (p : CNF) (v : Fin p.n) (bit : Bool) :
    owner (Tables p) (variableVertex p v bit)=variableId (Tables p) v :=
  owner_vertex (Tables p) _

theorem variable_vertices_differ (p : CNF) (v : Fin p.n) :
    variableVertex p v false≠variableVertex p v true := by
  intro same
  have candidates := (CompactGraphMap.candidateIds (Tables p)).encode_injective same
  exact variable_labels_differ p v (eq_of_heq (Sigma.mk.inj candidates).2)

theorem inhabited_block (p : CNF) (live : Live p) (i : Fin (order (Tables p))) :
    ∃ x,owner (Tables p) x=i := by
  let f := Tables p
  rcases different_block_cases f i with ⟨v,rfl⟩ | ⟨t,rfl⟩
  · exact ⟨variableVertex p v false,variable_owner p v false⟩
  · let b := f.tables.get t
    have tag : (b.scope.length,b.tuples.length)∈f.tables.map (fun t => (t.scope.length,t.tuples.length)) :=
      List.mem_map.mpr ⟨b,List.get_mem _ _,rfl⟩
    have shape := LocalTupleClauses.shape p
    change f.tables.map (fun t => (t.scope.length,t.tuples.length)) =
      (LocalTupleClauses.clauses p).map (fun r => (r.length,2^r.length-1)) at shape
    rw [shape] at tag
    obtain ⟨row,found,same⟩ := List.mem_map.mp tag
    have nonempty : row≠[] := fun empty => live (empty ▸ found)
    have power : (2 : Nat)^1≤2^row.length := Nat.pow_le_pow_right (by decide)
      (List.length_pos_iff.mpr nonempty)
    have len : 2^row.length-1=b.tuples.length := congrArg Prod.snd same
    let index : tableType f t := ⟨0,by change 0<b.tuples.length; omega⟩
    let label : labelType f (tableId f t) :=
      cast (show tableType f t=labelType f (tableId f t) from
        (SplitProduct.right_type (variableType f) (tableType f) t).symm) index
    exact ⟨vertex f ⟨tableId f t,label⟩,owner_vertex f _⟩

theorem protector_excludes_isolation (p : CNF) (live : Live p) (e : Vertex (Tables p) × Vertex (Tables p))
    (same : owner (Tables p) e.1=owner (Tables p) e.2)
    (guard : DeletionCliqueBudget.protectedEdge (baseEdges (Tables p)) (owner (Tables p)) e)
    (alone : isolated (Tables p) e=true) : False := by
  let f := Tables p
  obtain ⟨i,other,edges⟩ := guard
  obtain ⟨x,block⟩ := inhabited_block p live i
  have first : x≠e.1 := fun equal => other (block.symm.trans (congrArg (owner f) equal))
  have second : x≠e.2 := fun equal => other
    (block.symm.trans ((congrArg (owner f) equal).trans same.symm))
  have only := (Bool.and_eq_true _ _).mp alone
  rcases edges x block with left | right
  · exact second ((only_neighbor_iff f _ _).mp only.1 x ((conflict_iff f _ _).mp left))
  · exact first ((only_neighbor_iff f _ _).mp only.2 x ((conflict_iff f _ _).mp right))

theorem incidence_or_same_block (p : FiniteDomainTables.Instance) (u v : Vertex p)
    (edge : (conflict p).adjacent u v=true) :
    owner p u=owner p v ∨ needed p (owner p u) (owner p v) ∨ needed p (owner p v) (owner p u) := by
  classical
  by_cases same : owner p u=owner p v
  · exact Or.inl same
  by_cases outward : needed p (owner p u) (owner p v)
  · exact Or.inr (Or.inl outward)
  by_cases inward : needed p (owner p v) (owner p u)
  · exact Or.inr (Or.inr inward)
  have absent := no_conflict_between_blocks p (candidate p u) (candidate p v) same outward inward
  rw [vertex_candidate,vertex_candidate] at absent
  rw [absent] at edge
  contradiction

theorem variable_has_other (p : CNF) (u : Vertex (Tables p)) (v : Fin p.n)
    (own : owner (Tables p) u=variableId (Tables p) v) :
    ∃ x,owner (Tables p) x=owner (Tables p) u ∧ x≠u := by
  by_cases first : u=variableVertex p v false
  · exact ⟨variableVertex p v true,(variable_owner p v true).trans own.symm,
      fun eq => variable_vertices_differ p v (first.symm.trans eq.symm)⟩
  · exact ⟨variableVertex p v false,(variable_owner p v false).trans own.symm,Ne.symm first⟩

theorem isolated_within_block (p : CNF) (e : Vertex (Tables p) × Vertex (Tables p))
    (edge : e∈baseEdges (Tables p)) (alone : isolated (Tables p) e=true) :
    owner (Tables p) e.1=owner (Tables p) e.2 := by
  let f := Tables p
  have linked := (edge_member_iff f e.1 e.2).mp edge
  have only := (Bool.and_eq_true _ _).mp alone
  have impossible (u v : Vertex f) (one : onlyNeighbor f u v=true) (req : needed f (owner f u) (owner f v)) :
      False := by
    obtain ⟨a,b,varOwner,tableOwner,_⟩ := req
    obtain ⟨x,own,distinct⟩ := variable_has_other p u a varOwner
    have joined := (conflict_iff f _ _).mp (clique_blocks f u x distinct.symm own.symm)
    have equal := (only_neighbor_iff f u v).mp one x joined
    have same := varOwner.symm.trans (own.symm.trans ((congrArg (owner f) equal).trans tableOwner))
    exact (Nat.ne_of_lt (left_before_right f a b)) (congrArg Fin.val same)
  rcases incidence_or_same_block f e.1 e.2 linked.2 with same | forward | backward
  · exact same
  · exact (impossible e.1 e.2 only.1 forward).elim
  · exact (impossible e.2 e.1 only.2 backward).elim

theorem isolated_edge_is_unused_pair (p : CNF) (live : Live p)
    (e : Vertex (Tables p) × Vertex (Tables p)) (member : e∈baseEdges (Tables p))
    (alone : isolated (Tables p) e=true) :
    ∃ v,¬used (Tables p) v ∧ owner (Tables p) e.1=variableId (Tables p) v ∧
      owner (Tables p) e.2=variableId (Tables p) v := by
  let f := Tables p
  have same := isolated_within_block p e member alone
  have distinct := (fan f).loopless e member
  rcases different_block_cases f (owner f e.1) with ⟨v,first⟩ | ⟨t,first⟩
  · have last := same.symm.trans first
    refine ⟨v,?_,first,last⟩
    rintro ⟨t,uses⟩
    obtain ⟨a,left⟩ := in_block f e.1 (variableId f v) first
    obtain ⟨b,right⟩ := in_block f e.2 (variableId f v) last
    have diff := same_block f _ a b (fun eq => distinct (left.symm.trans (eq.trans right)))
    have pair : (vertex f ⟨variableId f v,a⟩,vertex f ⟨variableId f v,b⟩)=e := Prod.ext left right
    exact protector_excludes_isolation p live e same (pair ▸ protect_variable_pair f v a b diff t uses) alone
  · obtain ⟨a,left⟩ := in_block f e.1 (tableId f t) first
    obtain ⟨b,right⟩ := in_block f e.2 (tableId f t) (same.symm.trans first)
    have diff := same_block f _ a b (fun eq => distinct (left.symm.trans (eq.trans right)))
    have pair : (vertex f ⟨tableId f t,a⟩,vertex f ⟨tableId f t,b⟩)=e := Prod.ext left right
    exact False.elim (protector_excludes_isolation p live e same
      (pair ▸ protect_row_pair f (LocalTupleClauses.normal p) t a b diff) alone)

def variableEdge (p : CNF) (v : Fin p.n) : Vertex (Tables p) × Vertex (Tables p) :=
  let a := variableVertex p v false
  let b := variableVertex p v true
  if a.val<b.val then (a,b) else (b,a)

theorem variable_edge_cases (p : CNF) (v : Fin p.n) :
    (variableEdge p v=(variableVertex p v false,variableVertex p v true) ∧
      (variableVertex p v false).val<(variableVertex p v true).val) ∨
    (variableEdge p v=(variableVertex p v true,variableVertex p v false) ∧
      (variableVertex p v true).val<(variableVertex p v false).val) := by
  have ne : (variableVertex p v false).val≠(variableVertex p v true).val :=
    fun eq => variable_vertices_differ p v (Fin.ext eq)
  rcases Nat.lt_or_gt_of_ne ne with forward | reverse
  · exact Or.inl ⟨ite_eq_left forward,forward⟩
  · exact Or.inr ⟨ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt reverse)),reverse⟩

theorem variable_edge_member (p : CNF) (v : Fin p.n) : variableEdge p v∈baseEdges (Tables p) := by
  let f := Tables p
  have join := (conflict_iff f _ _).mp (clique_blocks f _ _ (variable_vertices_differ p v)
    ((variable_owner p v false).trans (variable_owner p v true).symm))
  rcases variable_edge_cases p v with ⟨pair,less⟩ | ⟨pair,less⟩ <;> rw [pair]
  · exact (edge_member_iff f _ _).mpr ⟨less,join⟩
  · exact (edge_member_iff f _ _).mpr ⟨less,((conflict f).symmetric _ _).trans join⟩

theorem variable_edge_injective (p : CNF) : Function.Injective (variableEdge p) := by
  intro a b equal
  have own (v : Fin p.n) : owner (Tables p) (variableEdge p v).1=variableId (Tables p) v := by
    rcases variable_edge_cases p v with ⟨pair,_⟩ | ⟨pair,_⟩
    · rw [pair]; exact variable_owner p v false
    · rw [pair]; exact variable_owner p v true
  apply variable_injective (Tables p)
  exact (own a).symm.trans ((congrArg (fun e => owner (Tables p) e.1) equal).trans (own b))

theorem variable_edge_isolated (p : CNF) (v : Fin p.n) (unused : ¬used (Tables p) v) :
    isolated (Tables p) (variableEdge p v)=true := by
  rcases variable_edge_cases p v with ⟨pair,_⟩ | ⟨pair,_⟩
  · rw [pair]
    exact unused_isolated (Tables p) v rfl _ _ (variable_labels_differ p v) unused
  · rw [pair]
    exact unused_isolated (Tables p) v rfl _ _ (variable_labels_differ p v).symm unused

theorem variable_edge_unique (p : CNF) (v : Fin p.n) (e : Vertex (Tables p) × Vertex (Tables p))
    (member : e∈baseEdges (Tables p)) (first : owner (Tables p) e.1=variableId (Tables p) v)
    (last : owner (Tables p) e.2=variableId (Tables p) v) : variableEdge p v=e := by
  let f := Tables p
  have alternatives (x : Vertex f) (block : owner f x=variableId f v) :
      x=variableVertex p v false ∨ x=variableVertex p v true := by
    obtain ⟨a,rfl⟩ := in_block f x (variableId f v) block
    rcases binary_labels f v rfl _ _ a (variable_labels_differ p v) with same | same
    · exact Or.inl (congrArg (fun b => vertex f ⟨variableId f v,b⟩) same)
    · exact Or.inr (congrArg (fun b => vertex f ⟨variableId f v,b⟩) same)
  have order := (edge_member_iff f e.1 e.2).mp member
  rcases alternatives e.1 first with a | a <;> rcases alternatives e.2 last with b | b
  · exact False.elim ((fan f).loopless e member (a.trans b.symm))
  · have increasing : (variableVertex p v false).val<(variableVertex p v true).val := by
      rw [← a,← b]; exact order.1
    exact (ite_eq_left increasing).trans (Prod.ext a.symm b.symm)
  · have decreasing : (variableVertex p v true).val<(variableVertex p v false).val := by
      rw [← a,← b]; exact order.1
    exact (ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt decreasing))).trans (Prod.ext a.symm b.symm)
  · exact False.elim ((fan f).loopless e member (a.trans b.symm))

end NPFormal.DeletionSatIsolation
