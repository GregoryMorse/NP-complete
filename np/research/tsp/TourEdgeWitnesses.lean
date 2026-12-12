import DegreeTwoTour
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourEdgeWitnesses
open PermutationMatrix HamiltonianMatrix
open SortedTourMask (key key_mem pairs_distinct)
open WalkComponents (Connected)

abbrev Bits (n : Nat) := Fin (pairs n).length → Bool

def edgeIndex {n : Nat} (u v : Fin n) (different : u≠v) : Fin (pairs n).length :=
  ⟨(pairs n).idxOf (key u v), List.idxOf_lt_length_of_mem (key_mem u v different)⟩

def adj {n : Nat} (bits : Bits n) (u v : Fin n) : Bool :=
  if different : u≠v then bits (edgeIndex u v different) else false

theorem loopless {n : Nat} (bits : Bits n) (u : Fin n) : adj bits u u=false := by
  simp [adj]

theorem symmetric {n : Nat} (bits : Bits n) (u v : Fin n) : adj bits u v=adj bits v u := by
  by_cases same : u=v
  · subst v
    rfl
  · rw [adj,adj,dite_eq_left same,dite_eq_left (Ne.symm same)]
    congr 1
    apply Fin.ext
    simp only [edgeIndex,SortedTourMask.key_symm u v]

theorem adj_on_index {n : Nat} (bits : Bits n) (i : Fin (pairs n).length) :
    adj bits ((pairs n).get i).1 ((pairs n).get i).2=bits i := by
  let e := (pairs n).get i
  have less := (mem_pairs n e.1 e.2).mp (List.get_mem (pairs n) i)
  have different : e.1≠e.2 := fun same => Nat.ne_of_lt less (congrArg Fin.val same)
  change adj bits e.1 e.2=bits i
  rw [adj,dite_eq_left different]
  congr 1
  apply Fin.ext
  change (pairs n).idxOf (key e.1 e.2)=i.val
  rw [key,ite_eq_left less]
  exact (pairs_distinct n).idxOf_getElem i.val i.isLt

def encode {n : Nat} (p : Permutation n) : Bits n :=
  fun i => (SortedTourMask.edges p).contains ((pairs n).get i)

theorem selected_loopless {n : Nat} (large : 3≤n) (p : Permutation n) (u : Fin n) :
    SortedTourMask.adjacent p u u=false := by
  cases h : SortedTourMask.adjacent p u u
  · rfl
  · have member := ((SortedTourMask.selected_perm large p).mem_iff).mpr (List.contains_iff_mem.mp h)
    have pair := (List.mem_filter.mp member).1
    have bad : u.val<u.val := (mem_pairs n u u).mp (by simpa [key] using pair)
    exact False.elim (Nat.lt_irrefl _ bad)

theorem adj_encode {n : Nat} (large : 3≤n) (p : Permutation n) :
    adj (encode p)=SortedTourMask.adjacent p := by
  funext u v
  by_cases same : u=v
  · subst v
    rw [loopless,selected_loopless large]
  · rw [adj,dite_eq_left same]
    unfold encode SortedTourMask.adjacent edgeIndex
    rw [List.get_eq_getElem,List.getElem_idxOf]

theorem adjacent_degree {n : Nat} (large : 3≤n) (p : Permutation n) :
    ∀ v, DegreeTwoWeights.degree (SortedTourMask.adjacent p) v=2 := by
  intro v
  obtain ⟨i,rfl⟩ := p.property.2 v
  let a := p.val (next i)
  let b := p.val (TraversalNeighbors.previous i)
  have distinct : a≠b := fun same =>
    TraversalNeighbors.next_ne_previous large i (p.property.1 _ _ same)
  have forward : p.val i≠a := fun same => next_ne (by omega) i (p.property.1 _ _ same).symm
  have backward : p.val i≠b := by
    intro same
    have prev := p.property.1 _ _ same
    have step := congrArg next prev
    rw [TraversalNeighbors.next_previous (by omega)] at step
    exact next_ne (by omega) i step
  unfold DegreeTwoWeights.degree
  have perm : ((List.finRange n).filter
      (fun u => p.val i != u && SortedTourMask.adjacent p (p.val i) u)).Perm [a,b] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (by simp [distinct])).mpr
    intro u
    simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,bne_iff_ne,
      SortedTourMask.neighbors large,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨And.right,fun h => ⟨h.elim (fun f => f.symm ▸ forward) (fun f => f.symm ▸ backward),h⟩⟩
  exact perm.length_eq

theorem adjacent_connected {n : Nat} (large : 3≤n) (p : Permutation n) (rooted : Rooted (by omega) p.val) :
    ∀ v, Connected (SortedTourMask.adjacent p) (zero n (by omega)) v := by
  have initial (k : Nat) : ∀ bound : k<n,
      Connected (SortedTourMask.adjacent p) (zero n (by omega)) (p.val ⟨k,bound⟩) := by
    induction k with
    | zero =>
      intro _
      change Connected _ _ (p.val (zero n (by omega)))
      rw [rooted]
      exact Connected.self _
    | succ k ih =>
      intro bound
      have step := SortedTourMask.edge_step p ⟨k,by omega⟩
      rw [SortedTourMask.at_next bound] at step
      exact Connected.join (ih (by omega)) (Connected.edge step)
  intro v
  obtain ⟨i,rfl⟩ := p.property.2 v
  exact initial i.val i.isLt

theorem selected_edges {n : Nat} (p : Permutation n) :
    FiniteGraphCounts.edges (SortedTourMask.adjacent p)=SortedTourMask.selected p := by
  unfold FiniteGraphCounts.edges SortedTourMask.selected
  apply List.filter_congr
  intro e member
  have less := (mem_pairs n e.1 e.2).mp member
  simp [SortedTourMask.adjacent,key,less]

theorem selected_cost (g : WeightedTours.Instance) (large : 3≤g.n) (p : Permutation g.n) :
    DegreeTwoWeights.edgeCost g (SortedTourMask.adjacent p)=WeightedTours.cost g p := by
  rw [DegreeTwoWeights.edgeCost,selected_edges]
  exact SortedTourMask.weighted_sum g large p

structure Valid (g : WeightedTours.Instance) (bits : Bits g.n) : Prop where
  large : 3≤g.n
  degrees : ∀ v, DegreeTwoWeights.degree (adj bits) v=2
  connected : ∀ v, Connected (adj bits) (zero g.n (by omega)) v
  budget : DegreeTwoWeights.edgeCost g (adj bits)≤g.budget

def problem : Problem where
  Instance := WeightedTours.Instance
  Witness g := Bits g.n
  valid := Valid

def graph (g : WeightedTours.Instance) (w : Solutions problem g) : DegreeTwoWalk.Graph g.n :=
  ⟨adj w.val,symmetric w.val,loopless w.val,w.property.degrees⟩

def toMask (g : WeightedTours.Instance) (w : Solutions WeightedTours.problem g) : Solutions problem g := by
  have large : 3≤g.n := Decidable.byContradiction (fun small => WeightedTours.small_source g small w)
  have good : WeightedTours.Valid g large w.val := by
    have source := w.property
    change WeightedTours.accepts g w.val at source
    simpa [WeightedTours.accepts,large] using source
  refine ⟨encode w.val,large,?_,?_,?_⟩
  · rw [adj_encode large w.val]
    exact adjacent_degree large w.val
  · rw [adj_encode large w.val]
    exact adjacent_connected large w.val good.1
  · rw [adj_encode large w.val,selected_cost g large w.val]
    exact good.2.1

def fromMask (g : WeightedTours.Instance) (w : Solutions problem g) : Solutions WeightedTours.problem g := by
  let large := w.property.large
  let p := DegreeTwoTour.decode (graph g w) (zero g.n (by omega)) w.property.connected
  have edges := DegreeTwoTour.decode_edges large (graph g w) _ w.property.connected
  refine ⟨p,?_⟩
  change WeightedTours.accepts g p
  rw [WeightedTours.accepts,dite_eq_left large]
  refine ⟨DegreeTwoTour.rooted large (graph g w) w.property.connected,?_,
    DegreeTwoTour.oriented large (graph g w) _ w.property.connected⟩
  rw [← selected_cost g large p,edges]
  exact w.property.budget

theorem fromMask_value (g : WeightedTours.Instance) (w : Solutions problem g) :
    (fromMask g w).val=DegreeTwoTour.decode (graph g w) (zero g.n (by have := w.property.large; omega))
      w.property.connected := rfl

theorem toMask_value (g : WeightedTours.Instance) (w : Solutions WeightedTours.problem g) :
    (toMask g w).val=encode w.val := rfl

theorem fromMask_edges (g : WeightedTours.Instance) (w : Solutions problem g) :
    SortedTourMask.adjacent (fromMask g w).val=adj w.val :=
  DegreeTwoTour.decode_edges w.property.large (graph g w) _ w.property.connected

theorem masks_inverse (g : WeightedTours.Instance) (w : Solutions problem g) :
    toMask g (fromMask g w)=w := by
  apply Subtype.ext
  funext i
  have large := w.property.large
  rw [toMask_value g _,← adj_on_index (encode (fromMask g w).val) i,adj_encode large (fromMask g w).val,
    fromMask_edges g w,adj_on_index w.val i]

theorem tours_inverse (g : WeightedTours.Instance) (w : Solutions WeightedTours.problem g) :
    fromMask g (toMask g w)=w := by
  have large := (toMask g w).property.large
  have good : WeightedTours.Valid g large w.val := by
    have source := w.property
    change WeightedTours.accepts g w.val at source
    simpa [WeightedTours.accepts,large] using source
  apply Subtype.ext
  apply SortedTourMask.selected_injective large _ _
  · exact DegreeTwoTour.rooted large (graph g (toMask g w)) (toMask g w).property.connected
  · exact good.1
  · exact DegreeTwoTour.oriented large (graph g (toMask g w)) _ (toMask g w).property.connected
  · exact good.2.2
  · rw [← selected_edges (fromMask g (toMask g w)).val,← selected_edges w.val,
      fromMask_edges g (toMask g w),toMask_value g w,adj_encode large w.val]

/-- Every connected budget-feasible degree-two edge prefix represents exactly one canonical tour. -/
def reduction : ParsimoniousReduction WeightedTours.problem problem where
  map g := g
  witnesses g := ⟨toMask g,fromMask g,tours_inverse g,masks_inverse g⟩

end NPFormal.TourEdgeWitnesses
