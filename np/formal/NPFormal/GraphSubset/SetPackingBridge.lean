import NPFormal.SubsetBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SetPackingBridge
open VertexSubsets

/-- Row positions stay distinct, including identical rows and empty rows. -/
structure Instance where
  elements : Nat
  rows : Nat
  has : Fin rows → Fin elements → Bool
  bound : Int

def row (p : Instance) (v : Fin p.rows) : List (Fin p.elements) :=
  (List.finRange p.elements).filter (p.has v)

def overlap (p : Instance) (u v : Fin p.rows) : Bool :=
  (List.finRange p.elements).any (fun e => p.has u e && p.has v e)

theorem overlap_iff (p : Instance) (u v : Fin p.rows) :
    overlap p u v=true ↔ ∃ e,p.has u e=true ∧ p.has v e=true := by
  simp only [overlap,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]

theorem overlap_symmetric (p : Instance) (u v : Fin p.rows) : overlap p u v=overlap p v u := by
  unfold overlap
  congr 1
  funext e
  exact Bool.and_comm _ _

def valid (p : Instance) (w : Fin p.rows → Bool) : Prop :=
  p.bound≤(card w : Int) ∧
    ∀ u v,u≠v → overlap p u v=true → ¬(w u=true ∧ w v=true)

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.rows → Bool
  valid := valid

def graph (p : Instance) : SymmetricGraphs.Instance where
  n := p.rows
  adjacent u v := if u=v then false else overlap p u v
  symmetric u v := by
    by_cases same : u=v
    · subst v
      rfl
    · simp only [ite_eq_right same,ite_eq_right (Ne.symm same),overlap_symmetric p u v]

theorem graph_overlap (p : Instance) (u v : Fin p.rows) (different : u≠v) :
    (graph p).adjacent u v=overlap p u v :=
  ite_eq_right different

def toIndependent : ParsimoniousReduction problem (SubsetDuality.problem .independent) where
  map p := ⟨graph p,p.bound⟩
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (fun w => by
    change valid p w ↔ p.bound≤(card w : Int) ∧ independent (graph p) w
    unfold valid independent
    constructor
    · intro accepted
      exact ⟨accepted.1,fun u v different edge => accepted.2 u v different ((graph_overlap p u v different).symm.trans edge)⟩
    · intro accepted
      exact ⟨accepted.1,fun u v different both => accepted.2 u v different ((graph_overlap p u v different).trans both)⟩)

abbrev edgeList (g : SymmetricGraphs.Instance) := FiniteGraphCounts.edges g.adjacent

def edgeIndex (g : SymmetricGraphs.Instance) : Vector (Fin g.n × Fin g.n) (edgeList g).length :=
  ⟨(edgeList g).toArray,by simp⟩

def includesVertex {n m : Nat} (table : Vector (Fin n × Fin n) m) (u : Fin n) (e : Fin m) : Bool :=
  let pair := table[e.val]
  (pair.1==u) || (pair.2==u)

def incident (g : SymmetricGraphs.Instance) : Fin g.n → Fin (edgeList g).length → Bool :=
  includesVertex (edgeIndex g)

theorem incident_eq (g : SymmetricGraphs.Instance) (u : Fin g.n) (e : Fin (edgeList g).length) :
    incident g u e=((((edgeList g).get e).1==u) || (((edgeList g).get e).2==u)) := by
  simp only [incident,includesVertex,edgeIndex,Vector.getElem_mk,List.getElem_toArray,List.get_eq_getElem]

theorem edge_member (g : SymmetricGraphs.Instance) (u v : Fin g.n) :
    (u,v)∈edgeList g ↔ u.val<v.val ∧ g.adjacent u v=true := by
  simp only [FiniteGraphCounts.edges,List.mem_filter,PermutationMatrix.mem_pairs]

theorem edge_data (g : SymmetricGraphs.Instance) (e : Fin (edgeList g).length) :
    ((edgeList g).get e).1.val<((edgeList g).get e).2.val ∧
    g.adjacent ((edgeList g).get e).1 ((edgeList g).get e).2=true :=
  (edge_member g _ _).mp (List.get_mem _ _)

def incidence (p : SubsetDuality.Instance) : Instance :=
  let table := edgeIndex p.graph
  ⟨(edgeList p.graph).length,p.graph.n,includesVertex table,p.bound⟩

theorem incidence_has (p : SubsetDuality.Instance) (u : Fin p.graph.n) (e : Fin (edgeList p.graph).length) :
    (incidence p).has u e=incident p.graph u e := rfl

theorem shared_edge (p : SubsetDuality.Instance) (u v : Fin p.graph.n) (different : u≠v) :
    overlap (incidence p) u v=true ↔ p.graph.adjacent u v=true := by
  constructor
  · intro shared
    obtain ⟨e,first,second⟩ := (overlap_iff (incidence p) u v).mp shared
    let a := ((edgeList p.graph).get e).1
    let b := ((edgeList p.graph).get e).2
    have h : ((a==u) || (b==u))=true := (incident_eq p.graph u e).symm.trans first
    have j : ((a==v) || (b==v))=true := (incident_eq p.graph v e).symm.trans second
    have linked : p.graph.adjacent a b=true := (edge_data p.graph e).2
    rcases (Bool.or_eq_true _ _).mp h with left | right <;>
      rcases (Bool.or_eq_true _ _).mp j with fst | snd
    · exact (different ((eq_of_beq left).symm.trans (eq_of_beq fst))).elim
    · simpa only [eq_of_beq left,eq_of_beq snd] using linked
    · have reverse := (p.graph.symmetric u v)
      rw [reverse,← eq_of_beq right,← eq_of_beq fst]
      exact linked
    · exact (different ((eq_of_beq right).symm.trans (eq_of_beq snd))).elim
  · intro link
    apply (overlap_iff (incidence p) u v).mpr
    rcases Nat.lt_or_gt_of_ne (fun equal => different (Fin.ext equal)) with before | after
    · have member := (edge_member p.graph u v).mpr ⟨before,link⟩
      obtain ⟨e,id⟩ := List.mem_iff_get.mp member
      exact ⟨e,by simp only [incidence_has,incident_eq,id,beq_self_eq_true,Bool.true_or],
        by simp only [incidence_has,incident_eq,id,beq_self_eq_true,Bool.or_true]⟩
    · have member := (edge_member p.graph v u).mpr ⟨after,(p.graph.symmetric v u).trans link⟩
      obtain ⟨e,id⟩ := List.mem_iff_get.mp member
      exact ⟨e,by simp only [incidence_has,incident_eq,id,beq_self_eq_true,Bool.or_true],
        by simp only [incidence_has,incident_eq,id,beq_self_eq_true,Bool.true_or]⟩

def toPacking : ParsimoniousReduction (SubsetDuality.problem .independent) problem where
  map := incidence
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (fun w => by
    change (p.bound≤(card w : Int) ∧ independent p.graph w) ↔ valid (incidence p) w
    unfold valid independent
    constructor
    · intro accepted
      exact ⟨accepted.1,fun u v different both => accepted.2 u v different ((shared_edge p u v different).mp both)⟩
    · intro accepted
      exact ⟨accepted.1,fun u v different link => accepted.2 u v different ((shared_edge p u v different).mpr link)⟩)

theorem round_graph (p : SubsetDuality.Instance) (u v : Fin p.graph.n) (different : u≠v) :
    (graph (incidence p)).adjacent u v=p.graph.adjacent u v := by
  change (if u=v then false else overlap (incidence p) u v)=p.graph.adjacent u v
  rw [ite_eq_right different]
  exact Bool.eq_iff_iff.mpr (shared_edge p u v different)

end NPFormal.SetPackingBridge
