import DegreeTwoHamiltonian

namespace NPFormal.DegreeTwoMinimum

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry TraversalNeighbors DegreeTwoHamiltonian

private def reflect {n : Nat} (anchor : Fin n) (arc : Fin n × Fin n) : Fin n × Fin n :=
  if arc.1 = anchor ∨ arc.2 = anchor then arc.swap else arc

private theorem reflect_twice {n : Nat} (anchor : Fin n) (arc : Fin n × Fin n) :
    reflect anchor (reflect anchor arc) = arc := by
  obtain ⟨u,v⟩ := arc
  by_cases hu : u = anchor <;> by_cases hv : v = anchor <;> simp [reflect, hu, hv]

private theorem retained_shape {n : Nat} (a : Adj n) (anchor left right u v : Fin n)
    (edge : (u,v) ∈ HamiltonianBounds.arcs (masked (permission anchor left right) a)) :
    (u ≠ v ∧ u ≠ anchor ∧ v ≠ anchor ∧ a u v = true) ∨
      ((u,v) = (anchor,left) ∧ u ≠ v) ∨ ((u,v) = (right,anchor) ∧ u ≠ v) := by
  obtain ⟨different, valid⟩ := (PairLocalSizes.arc_mem _ u v).mp edge
  have bits : a u v = true ∧ permission anchor left right u v = true :=
    Bool.and_eq_true_iff.mp valid
  have port : (u = anchor → v = left) ∧ (v = anchor → u = right) :=
    of_decide_eq_true bits.2
  by_cases tail : u = anchor
  · exact Or.inr (Or.inl ⟨Prod.ext tail (port.1 tail), different⟩)
  · by_cases head : v = anchor
    · exact Or.inr (Or.inr ⟨Prod.ext (port.2 head) head, different⟩)
    · exact Or.inl ⟨different, tail, head, bits.1⟩

theorem arc_minimum {n : Nat} (large : 3 ≤ n) (a b : Adj n)
    (sym : ∀ u v, a u v = a v u) (anchor left right : Fin n)
    (neighbors : Neighbors a anchor left right)
    (sourceFaithful : ∀ u v, b u v = true → a u v = true)
    (keepsOthers : ∀ u v, u ≠ anchor → v ≠ anchor → a u v = true → b u v = true)
    (positive : Nonempty (RootedCycles (show 2 ≤ n by omega) b)) :
    (HamiltonianBounds.arcs (masked (permission anchor left right) a)).length ≤
      (HamiltonianBounds.arcs b).length := by
  have short : 2 ≤ n := by omega
  obtain ⟨p, _, walk⟩ := positive
  have sourceWalk : Traversal a p.val := fun i => sourceFaithful _ _ (walk i)
  obtain ⟨i,atAnchor⟩ := p.property.2 anchor
  have only : ∀ v, a (p.val i) v = true → v = left ∨ v = right := by
    simpa only [atAnchor] using neighbors.only
  have leave := walk i
  have arrive := walk (previous i)
  rw [atAnchor] at leave
  rw [next_previous short, atAnchor] at arrive
  let out := HamiltonianBounds.arcs (masked (permission anchor left right) a)
  have embed (f : Fin n × Fin n → Fin n × Fin n)
      (inj : ∀ x y, f x = f y → x = y)
      (inside : ∀ e ∈ out, f e ∈ HamiltonianBounds.arcs b) :
      out.length ≤ (HamiltonianBounds.arcs b).length := by
    have unique : out.Nodup := by
      change (HamiltonianBounds.arcs _).Nodup
      rw [PairLocalSizes.arcs_as_pairs]
      exact (FiniteGraphCounts.allPairs n).nodup.filter _
    have mapUnique : (out.map f).Nodup := by
      change (out.map f).Pairwise (· ≠ ·)
      rw [List.pairwise_map]
      exact unique.imp (fun ne same => ne (inj _ _ same))
    simpa only [List.length_map] using
      mapUnique.length_le_of_subset (fun e mem => by
        obtain ⟨pre, belongs, rfl⟩ := List.mem_map.mp mem
        exact inside pre belongs)
  rcases degree_two large a sym p sourceWalk i left right only with front | back
  · rw [front.1] at leave
    rw [front.2] at arrive
    apply embed id (fun _ _ h => h)
    rintro ⟨u,v⟩ belongs
    rcases retained_shape a anchor left right u v belongs with away | ⟨edge, ne⟩ | ⟨edge, ne⟩
    · exact (PairLocalSizes.arc_mem b u v).mpr ⟨away.1, keepsOthers u v away.2.1 away.2.2.1 away.2.2.2⟩
    · cases edge
      exact (PairLocalSizes.arc_mem b anchor left).mpr ⟨ne, leave⟩
    · cases edge
      exact (PairLocalSizes.arc_mem b right anchor).mpr ⟨ne, arrive⟩
  · rw [back.1] at leave
    rw [back.2] at arrive
    apply embed (reflect anchor) (fun x y h => by
      simpa only [reflect_twice] using congrArg (reflect anchor) h)
    rintro ⟨u,v⟩ belongs
    rcases retained_shape a anchor left right u v belongs with away | ⟨edge, ne⟩ | ⟨edge, ne⟩
    · simpa [reflect, away.2.1, away.2.2.1] using
        (PairLocalSizes.arc_mem b u v).mpr ⟨away.1, keepsOthers u v away.2.1 away.2.2.1 away.2.2.2⟩
    · cases edge
      simpa [reflect] using (PairLocalSizes.arc_mem b left anchor).mpr ⟨ne.symm, arrive⟩
    · cases edge
      simpa [reflect] using (PairLocalSizes.arc_mem b anchor right).mpr ⟨ne.symm, leave⟩


theorem strict_factor_and_size (g : SymmetricGraphs.Instance) (large : 3 ≤ g.n)
    (anchor left right : Fin g.n) (neighbors : Neighbors g.adjacent anchor left right)
    (source : Enumeration (Solutions BidirectedHamiltonian.problem g))
    (ordinary : Enumeration (RootedCycles (show 2 ≤ g.n by omega) g.adjacent))
    (b : Adj g.n) (candidate : Enumeration (RootedCycles (show 2 ≤ g.n by omega) b))
    (within : Subgraph b g.adjacent)
    (keepsOthers : ∀ u v, u ≠ anchor → v ≠ anchor → g.adjacent u v = true → b u v = true)
    (positive : 0 < source.values.length) (q : Nat) (strict : 1 < q)
    (factor : candidate.values.length = source.values.length * q) :
    q = 2 ∧ (HamiltonianBounds.arcs b).length = 2 * (FiniteGraphCounts.edges g.adjacent).length := by
  obtain ⟨eq, supported⟩ := h04d_strict_factor g large source ordinary b candidate within positive q strict factor
  have short : 2 ≤ g.n := by omega
  have available : ordinary.values ≠ [] := by
    intro empty
    have count := factor_two_count g large source ordinary
    simp [empty] at count
    omega
  let w := ordinary.values.head available
  obtain ⟨i,atAnchor⟩ := w.val.property.2 anchor
  have only : ∀ v, g.adjacent (w.val.val i) v = true → v = left ∨ v = right := by
    simpa only [atAnchor] using neighbors.only
  have directions := degree_two large g.adjacent g.symmetric w.val w.property.2 i left right only
  have touching v (edge : g.adjacent anchor v = true) : support ordinary anchor v = true := by
    have adjacentOnCycle : w.val.val (next i) = v ∨ w.val.val (previous i) = v := by
      rcases neighbors.only v edge with rfl | rfl <;> rcases directions with f | f <;>
        simp [f.1, f.2]
    rcases adjacentOnCycle with after | before
    · exact (support_iff ordinary _ _).mpr ⟨w, i, atAnchor, after⟩
    · rw [support_symmetric large g.symmetric ordinary]
      exact (support_iff ordinary _ _).mpr ⟨w, previous i, before, by rw [next_previous short, atAnchor]⟩
  have contains : Subgraph g.adjacent b := by
    intro u v edge
    by_cases tail : u = anchor
    · subst u
      exact supported _ _ (touching v edge)
    · by_cases head : v = anchor
      · subst v
        have side := touching u (by rwa [g.symmetric])
        rw [support_symmetric large g.symmetric ordinary] at side
        exact supported _ _ side
      · exact keepsOthers u v tail head edge
  have same := Nat.le_antisymm (retained_arc_count within) (retained_arc_count contains)
  rw [FiniteGraphCounts.doubled g.adjacent g.symmetric, Nat.mul_comm] at same
  exact ⟨eq, same⟩

end NPFormal.DegreeTwoMinimum
