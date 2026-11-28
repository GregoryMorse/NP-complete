import NPFormal.TraversalSymmetry
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.TraversalNeighbors
open PermutationMatrix HamiltonianMatrix

def previous {n : Nat} (i : Fin n) : Fin n := -(next (-i))

theorem next_previous {n : Nat} (large : 2≤n) (i : Fin n) : next (previous i)=i := by
  change next (-(next (-i)))=i
  rw [CyclicPositions.next_opposite_next large,CyclicPositions.neg_neg]

theorem previous_next {n : Nat} (large : 2≤n) (i : Fin n) : previous (next i)=i := by
  change -(next (-(next i)))=i
  rw [CyclicPositions.next_opposite_next large,CyclicPositions.neg_neg]

theorem next_zero {n : Nat} (large : 2≤n) : next (zero n large)=first n large := by
  apply Fin.ext
  change (0+1)%n=1
  exact Nat.mod_eq_of_lt (by omega)

theorem previous_zero {n : Nat} (large : 2≤n) : previous (zero n large)=last n large := by
  change -(next (-(CyclicPositions.zero n (by omega))))=last n large
  rw [CyclicPositions.neg_zero]
  change -(next (zero n large))=last n large
  rw [next_zero large,CyclicPositions.opposite_first large]

theorem next_next_ne {n : Nat} (large : 3≤n) (i : Fin n) : next (next i)≠i := by
  intro same
  have values := congrArg Fin.val same
  change ((i.val+1)%n+1)%n=i.val at values
  have bound := i.isLt
  by_cases before : i.val+1<n
  · rw [Nat.mod_eq_of_lt before] at values
    by_cases beforeTwo : i.val+1+1<n
    · rw [Nat.mod_eq_of_lt beforeTwo] at values
      omega
    · have last : i.val+1+1=n := by omega
      rw [last,Nat.mod_self] at values
      omega
  · have last : i.val+1=n := by omega
    have one : 1<n := by omega
    simp only [last,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt one] at values
    omega

theorem next_ne_previous {n : Nat} (large : 3≤n) (i : Fin n) : next i≠previous i := by
  intro same
  have twice : next (next i)=i := by rw [same,next_previous (by omega)]
  exact next_next_ne large i twice

theorem traversal_previous {n : Nat} (large : 2≤n)
    (adjacent : Fin n → Fin n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (p : Permutation n) (valid : Traversal adjacent p.val) (i : Fin n) :
    adjacent (p.val i) (p.val (previous i))=true := by
  have edge := valid (previous i)
  rw [next_previous large] at edge
  rw [symmetric]
  exact edge

theorem degree_two {n : Nat} (large : 3≤n)
    (adjacent : Fin n → Fin n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (p : Permutation n) (valid : Traversal adjacent p.val) (i a b : Fin n)
    (neighbors : ∀ v, adjacent (p.val i) v=true → v=a ∨ v=b) :
    (p.val (next i)=a ∧ p.val (previous i)=b) ∨
    (p.val (next i)=b ∧ p.val (previous i)=a) := by
  have different : p.val (next i)≠p.val (previous i) := by
    intro same
    exact next_ne_previous large i (p.property.1 _ _ same)
  have front := neighbors _ (valid i)
  have back := neighbors _ (traversal_previous (by omega) adjacent symmetric p valid i)
  rcases front with front | front <;> rcases back with back | back
  · exact False.elim (different (front.trans back.symm))
  · exact Or.inl ⟨front,back⟩
  · exact Or.inr ⟨front,back⟩
  · exact False.elim (different (front.trans back.symm))

theorem degree_one_impossible {n : Nat} (large : 3≤n)
    (adjacent : Fin n → Fin n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (vertex neighbor : Fin n) (only : ∀ v, adjacent vertex v=true → v=neighbor)
    (p : Permutation n) (valid : Traversal adjacent p.val) : False := by
  obtain ⟨i,atVertex⟩ := p.property.2 vertex
  have front := valid i
  have back := traversal_previous (by omega) adjacent symmetric p valid i
  rw [atVertex] at front back
  have same := (only _ front).trans (only _ back).symm
  exact next_ne_previous large i (p.property.1 _ _ same)

theorem next_incidence {n : Nat} (large : 2≤n) (p : Permutation n) (i j : Fin n)
    (same : p.val (next i)=p.val j) : p.val (previous j)=p.val i := by
  have positions := p.property.1 _ _ same
  rw [← positions,previous_next large]

theorem previous_incidence {n : Nat} (large : 2≤n) (p : Permutation n) (i j : Fin n)
    (same : p.val (previous i)=p.val j) : p.val (next j)=p.val i := by
  have positions := p.property.1 _ _ same
  rw [← positions,next_previous large]

theorem forced_incidence {n : Nat} (large : 3≤n)
    (adjacent : Fin n → Fin n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (p : Permutation n) (valid : Traversal adjacent p.val) (middle a b : Fin n)
    (neighbors : ∀ v, adjacent middle v=true → v=a ∨ v=b)
    (i : Fin n) (atPort : p.val i=a) :
    p.val (next i)=middle ∨ p.val (previous i)=middle := by
  obtain ⟨j,atMiddle⟩ := p.property.2 middle
  have localNeighbors : ∀ v, adjacent (p.val j) v=true → v=a ∨ v=b := by
    simpa only [atMiddle] using neighbors
  rcases degree_two large adjacent symmetric p valid j a b localNeighbors with forward | backward
  · have incident := next_incidence (by omega) p j i (forward.1.trans atPort.symm)
    exact Or.inr (incident.trans atMiddle)
  · have incident := previous_incidence (by omega) p j i (backward.2.trans atPort.symm)
    exact Or.inl (incident.trans atMiddle)

theorem forced_forward {n : Nat} (large : 3≤n)
    (adjacent : Fin n → Fin n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (p : Permutation n) (valid : Traversal adjacent p.val) (middle a b : Fin n)
    (neighbors : ∀ v, adjacent middle v=true → v=a ∨ v=b)
    (i : Fin n) (atPort : p.val i=a) (previousOther : p.val (previous i)≠middle) :
    p.val (next i)=middle := by
  rcases forced_incidence large adjacent symmetric p valid middle a b neighbors i atPort with forward | backward
  · exact forward
  · exact False.elim (previousOther backward)

end NPFormal.TraversalNeighbors
