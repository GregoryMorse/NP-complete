import RowOrientation

namespace NPFormal.TourDecoding

open PermutationMatrix HamiltonianMatrix TraversalNeighbors GuardedRowIncidence RowOrientation

/-- The order of the four positions is measured in the literal's direction.
    The caller reverses the order for a negative literal. -/
theorem signed_occurrence {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output before after clause : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) (p.val before) (p.val after) clause)
    (truth : Bool) (boundary : BoundaryArcs p before after input output truth) :
    (p.val (next input) = clause → truth = true) ∧
      (a (p.val input) (p.val output) = false → truth = true → p.val (next input) = clause) := by
  have short : 2 ≤ n := by omega
  cases truth
  · have out := previous_incidence short p before input boundary.1
    exact ⟨fun step => (shape.clause_ne_before (step.symm.trans out)).elim,
      fun _ h => by cases h⟩
  · refine ⟨fun _ => rfl, fun missing _ => ?_⟩
    have into := next_incidence short p before input boundary.1
    rcases shape.toInput _ (walk input) with guard | direct | detour
    · exact (adjacent_vertices_distinct large p input (guard.trans into.symm)).elim
    · have edge := walk input
      rw [direct, missing] at edge
      cases edge
    · exact detour

/-- A clause visit determines one occurrence index, even with repeated literals. -/
theorem clause_has_unique_visit {n : Nat} {ι : Type} (short : 2 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input : ι → Fin n)
    (differentInputs : Function.Injective input) (clause : Fin n)
    (incoming : ∀ u, a u clause = true → ∃ j, u = p.val (input j)) :
    ∃ i, p.val (next (input i)) = clause ∧
      ∀ j, p.val (next (input j)) = clause → j = i := by
  obtain ⟨c, hc⟩ := p.property.2 clause
  have edge := predecessor_arc short a p walk c
  rw [hc] at edge
  obtain ⟨i, hi⟩ := incoming _ edge
  have index : previous c = input i := p.property.1 _ _ hi
  refine ⟨i, ?_, ?_⟩
  · rw [← index, next_previous short, hc]
  · intro j visit
    apply differentInputs
    have same := p.property.1 _ _ (visit.trans hc.symm)
    have back := congrArg previous same
    simpa only [previous_next short, index] using back

/-- Satisfying occurrences in a closed clause. In the mandatory gadget the
    visit is its only true occurrence. In the optional gadget it is a choice. -/
theorem decode_clause {n : Nat} {ι : Type} (short : 2 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input : ι → Fin n)
    (differentInputs : Function.Injective input) (clause : Fin n)
    (incoming : ∀ u, a u clause = true → ∃ j, u = p.val (input j))
    (trueLiteral : ι → Prop) (mandatory : Prop)
    (visit_true : ∀ j, p.val (next (input j)) = clause → trueLiteral j)
    (true_visit : mandatory → ∀ j, trueLiteral j → p.val (next (input j)) = clause) :
    ∃ i, trueLiteral i ∧ p.val (next (input i)) = clause ∧
      (∀ j, p.val (next (input j)) = clause → j = i) ∧
      (mandatory → ∀ j, trueLiteral j → j = i) := by
  obtain ⟨i, taken, unique⟩ := clause_has_unique_visit short a p walk input differentInputs clause incoming
  exact ⟨i, visit_true i taken, taken, unique, fun required j truth =>
    unique j (true_visit required j truth)⟩

/-- An open clause port can use external arcs only as a pair. With mandatory
    detours it is available outside the row exactly when its literal is false. -/
theorem open_port_available {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output before after clause : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) (p.val before) (p.val after) clause)
    (truth : Bool) (boundary : BoundaryArcs p before after input output truth)
    (mandatory : a (p.val input) (p.val output) = false) :
    (p.val (next input) ≠ clause ∧ p.val (previous output) ≠ clause) ↔ truth = false := by
  have short : 2 ≤ n := by omega
  have forceIn : p.val (previous input) = p.val before ∨ p.val (next input) = p.val before := by
    cases truth
    · exact Or.inr (previous_incidence short p before input boundary.1)
    · exact Or.inl (next_incidence short p before input boundary.1)
  have forceOut : p.val (previous output) = p.val after ∨ p.val (next output) = p.val after := by
    cases truth
    · exact Or.inl (next_incidence short p after output boundary.2)
    · exact Or.inr (previous_incidence short p after output boundary.2)
  have paired := paired_detour large a p walk input output _ _ clause shape forceIn forceOut
  have signed := signed_occurrence large a p walk input output before after clause shape truth boundary
  constructor
  · intro absent
    cases truth
    · rfl
    · exact (absent.1 (signed.2 mandatory rfl)).elim
  · intro isFalse
    have absent : p.val (next input) ≠ clause := by
      intro visit
      have isTrue := signed.1 visit
      simp only [isFalse, Bool.false_eq_true] at isTrue
    exact ⟨absent, fun h => absent (paired.mpr h)⟩

/-- A complete tour attaches the endpoints to different connectors.
    This also covers a row consisting only of its two endpoints. -/
theorem row_attaches {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (left right : Fin n) (distinct : left ≠ right)
    (innerLeft innerRight entry exit : Fin n)
    (fromLeft : ∀ u, a u (p.val left) = true → u = innerLeft ∨ u = entry)
    (toLeft : ∀ u, a (p.val left) u = true → u = innerLeft ∨ u = exit)
    (fromRight : ∀ u, a u (p.val right) = true → u = innerRight ∨ u = entry)
    (toRight : ∀ u, a (p.val right) u = true → u = innerRight ∨ u = exit) :
    (p.val (previous left) = entry ∧ p.val (next left) = innerLeft ∧
      p.val (previous right) = innerRight ∧ p.val (next right) = exit) ∨
    (p.val (previous right) = entry ∧ p.val (next right) = innerRight ∧
      p.val (previous left) = innerLeft ∧ p.val (next left) = exit) := by
  have short : 2 ≤ n := by omega
  have apartLeft := adjacent_vertices_distinct large p left
  have apartRight := adjacent_vertices_distinct large p right
  have prevLeft := fromLeft _ (predecessor_arc short a p walk left)
  have nextLeft := toLeft _ (walk left)
  have prevRight := fromRight _ (predecessor_arc short a p walk right)
  have nextRight := toRight _ (walk right)
  rcases row_endpoint large a p walk left right distinct innerLeft innerRight entry exit
      fromLeft toLeft fromRight toRight with leftBack | leftFront
  · have leftExit := nextLeft.resolve_left (fun h => apartLeft (h.trans leftBack.symm))
    have rightFront := nextRight.resolve_right (fun h => by
      have same := p.property.1 _ _ (leftExit.trans h.symm)
      exact distinct (by simpa only [previous_next short] using congrArg previous same))
    have rightEntry := prevRight.resolve_left (fun h => apartRight (rightFront.trans h.symm))
    exact Or.inr ⟨rightEntry, rightFront, leftBack, leftExit⟩
  · have leftEntry := prevLeft.resolve_left (fun h => apartLeft (leftFront.trans h.symm))
    have rightBack := prevRight.resolve_right (fun h => by
      have same := p.property.1 _ _ (leftEntry.trans h.symm)
      exact distinct (by simpa only [next_previous short] using congrArg next same))
    have rightExit := nextRight.resolve_left (fun h => apartRight (h.trans rightBack.symm))
    exact Or.inl ⟨leftEntry, leftFront, rightBack, rightExit⟩

end NPFormal.TourDecoding
