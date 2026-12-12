import NPFormal.TraversalNeighbors

namespace NPFormal.GuardedRowIncidence

open PermutationMatrix HamiltonianMatrix TraversalNeighbors

abbrev Adj (n : Nat) := Fin n → Fin n → Bool

theorem predecessor_arc {n : Nat} (short : 2 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (i : Fin n) :
    a (p.val (previous i)) (p.val i) = true := by
  have used := walk (previous i)
  rwa [next_previous short] at used

theorem adjacent_vertices_distinct {n : Nat} (large : 3 ≤ n)
    (p : Permutation n) (i : Fin n) : p.val (next i) ≠ p.val (previous i) := by
  intro same
  exact next_ne_previous large i (p.property.1 _ _ same)

theorem two_neighbors {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (i l r : Fin n)
    (incoming : ∀ u, a u (p.val i) = true → u = l ∨ u = r)
    (outgoing : ∀ v, a (p.val i) v = true → v = l ∨ v = r) :
    (p.val (next i) = l ∧ p.val (previous i) = r) ∨
      (p.val (next i) = r ∧ p.val (previous i) = l) := by
  have different := adjacent_vertices_distinct large p i
  have front := outgoing _ (walk i)
  have back := incoming _ (predecessor_arc (by omega) a p walk i)
  rcases front with f | f <;> rcases back with b | b
  · exact (different (f.trans b.symm)).elim
  · exact Or.inl ⟨f,b⟩
  · exact Or.inr ⟨f,b⟩
  · exact (different (f.trans b.symm)).elim

theorem guarded_neighbor {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (guard port : Fin n)
    (other : Fin n)
    (incoming : ∀ u, a u (p.val guard) = true → u = p.val port ∨ u = other)
    (outgoing : ∀ u, a (p.val guard) u = true → u = p.val port ∨ u = other) :
    p.val (previous port) = p.val guard ∨ p.val (next port) = p.val guard := by
  have short : 2 ≤ n := by omega
  rcases two_neighbors large a p walk guard (p.val port) other incoming outgoing with forward | backward
  · exact Or.inl (next_incidence short p guard port forward.1)
  · exact Or.inr (previous_incidence short p guard port backward.2)

private theorem before_injective {n : Nat} (short : 2 ≤ n) (p : Permutation n)
    {i j : Fin n} (same : p.val (previous i) = p.val (previous j)) : i = j := by
  have eq := congrArg next (p.property.1 _ _ same)
  simpa only [next_previous short] using eq

private theorem after_injective {n : Nat} (short : 2 ≤ n) (p : Permutation n)
    {i j : Fin n} (same : p.val (next i) = p.val (next j)) : i = j := by
  have eq := congrArg previous (p.property.1 _ _ same)
  simpa only [previous_next short] using eq

/-- Two endpoints with the same predecessor and successor connector options
    must each use their one available interior neighbor. -/
theorem row_endpoint {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (left right : Fin n) (distinct : left ≠ right)
    (innerLeft innerRight entry exit : Fin n)
    (fromLeft : ∀ u, a u (p.val left) = true → u = innerLeft ∨ u = entry)
    (toLeft : ∀ u, a (p.val left) u = true → u = innerLeft ∨ u = exit)
    (fromRight : ∀ u, a u (p.val right) = true → u = innerRight ∨ u = entry)
    (toRight : ∀ u, a (p.val right) u = true → u = innerRight ∨ u = exit) :
    p.val (previous left) = innerLeft ∨ p.val (next left) = innerLeft := by
  have short : 2 ≤ n := by omega
  rcases fromLeft _ (predecessor_arc short a p walk left) with interior | entryUsed
  · exact Or.inl interior
  rcases toLeft _ (walk left) with interior | exitUsed
  · exact Or.inr interior
  have beforeRight : p.val (previous right) = innerRight := by
    rcases fromRight _ (predecessor_arc short a p walk right) with interior | connector
    · exact interior
    · exact (distinct (before_injective short p (entryUsed.trans connector.symm))).elim
  have afterRight : p.val (next right) = innerRight := by
    rcases toRight _ (walk right) with interior | connector
    · exact interior
    · exact (distinct (after_injective short p (exitUsed.trans connector.symm))).elim
  exact (adjacent_vertices_distinct large p right (afterRight.trans beforeRight.symm)).elim

theorem row_endpoints {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (left right : Fin n) (distinct : left ≠ right)
    (innerLeft innerRight entry exit : Fin n)
    (fromLeft : ∀ u, a u (p.val left) = true → u = innerLeft ∨ u = entry)
    (toLeft : ∀ u, a (p.val left) u = true → u = innerLeft ∨ u = exit)
    (fromRight : ∀ u, a u (p.val right) = true → u = innerRight ∨ u = entry)
    (toRight : ∀ u, a (p.val right) u = true → u = innerRight ∨ u = exit) :
    (p.val (previous left) = innerLeft ∨ p.val (next left) = innerLeft) ∧
      (p.val (previous right) = innerRight ∨ p.val (next right) = innerRight) :=
  ⟨row_endpoint large a p walk left right distinct innerLeft innerRight entry exit
      fromLeft toLeft fromRight toRight,
    row_endpoint large a p walk right left distinct.symm innerRight innerLeft entry exit
      fromRight toRight fromLeft toLeft⟩

structure OccurrenceShape {n : Nat} (a : Adj n)
    (input output beforeGuard afterGuard clause : Fin n) : Prop where
  clause_ne_before : clause ≠ beforeGuard
  clause_ne_after : clause ≠ afterGuard
  clause_ne_in : clause ≠ input
  clause_ne_out : clause ≠ output
  before_ne_output : beforeGuard ≠ output
  after_ne_input : afterGuard ≠ input
  fromInput : ∀ u, a u input = true → u = beforeGuard ∨ u = output
  toInput : ∀ v, a input v = true → v = beforeGuard ∨ v = output ∨ v = clause
  fromOutput : ∀ u, a u output = true → u = afterGuard ∨ u = input ∨ u = clause
  toOutput : ∀ v, a output v = true → v = afterGuard ∨ v = input

/-- A shared clause visit connects both ends of a single occurrence.
    The edges incident to the clause vertex may include external alternatives. -/
theorem paired_detour {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output : Fin n)
    (beforeGuard afterGuard clause : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) beforeGuard afterGuard clause)
    (forceInput : p.val (previous input) = beforeGuard ∨ p.val (next input) = beforeGuard)
    (forceOutput : p.val (previous output) = afterGuard ∨ p.val (next output) = afterGuard) :
    p.val (next input) = clause ↔ p.val (previous output) = clause := by
  have short : 2 ≤ n := by omega
  have distinctInput := adjacent_vertices_distinct large p input
  have distinctOutput := adjacent_vertices_distinct large p output
  have inBefore := shape.fromInput _ (predecessor_arc short a p walk input)
  have inAfter := shape.toInput _ (walk input)
  have outBefore := shape.fromOutput _ (predecessor_arc short a p walk output)
  have outAfter := shape.toOutput _ (walk output)
  constructor
  · intro step
    have beforeInput := forceInput.resolve_right (fun g => shape.clause_ne_before (step.symm.trans g))
    have afterOutput : p.val (next output) = afterGuard := by
      rcases outAfter with guard | detour
      · exact guard
      · have equal := next_incidence short p output input detour
        exact (shape.before_ne_output (beforeInput.symm.trans equal)).elim
    rcases outBefore with guard | detour | isClause
    · exact (distinctOutput (afterOutput.trans guard.symm)).elim
    · have equal := previous_incidence short p output input detour
      exact (shape.clause_ne_out (step.symm.trans equal)).elim
    · exact isClause
  · intro step
    have afterOutput := forceOutput.resolve_left (fun g => shape.clause_ne_after (step.symm.trans g))
    have beforeInput : p.val (previous input) = beforeGuard := by
      rcases inBefore with guard | detour
      · exact guard
      · have equal := previous_incidence short p input output detour
        exact (shape.after_ne_input (afterOutput.symm.trans equal)).elim
    rcases inAfter with guard | detour | isClause
    · exact (distinctInput (guard.trans beforeInput.symm)).elim
    · have equal := next_incidence short p input output detour
      exact (shape.clause_ne_in (step.symm.trans equal)).elim
    · exact isClause


theorem occurrence_traverses {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output : Fin n)
    (beforeGuard afterGuard clause : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) beforeGuard afterGuard clause)
    (forceInput : p.val (previous input) = beforeGuard ∨ p.val (next input) = beforeGuard)
    (forceOutput : p.val (previous output) = afterGuard ∨ p.val (next output) = afterGuard) :
    (p.val (previous input) = beforeGuard ∧ p.val (next output) = afterGuard ∧
      (p.val (next input) = p.val output ∨
        (p.val (next input) = clause ∧ p.val (previous output) = clause))) ∨
    (p.val (next input) = beforeGuard ∧ p.val (previous output) = afterGuard ∧
      p.val (previous input) = p.val output ∧ p.val (next output) = p.val input) := by
  have short : 2 ≤ n := by omega
  have distinct := adjacent_vertices_distinct large p input
  have paired := paired_detour large a p walk input output beforeGuard afterGuard clause
    shape forceInput forceOutput
  rcases forceInput with begins | ends
  · rcases shape.toInput _ (walk input) with invalid | direct | detour
    · exact (distinct (invalid.trans begins.symm)).elim
    · have beforeOutput := next_incidence short p input output direct
      have afterOutput := forceOutput.resolve_left (fun h => shape.after_ne_input (h.symm.trans beforeOutput))
      exact Or.inl ⟨begins, afterOutput, Or.inl direct⟩
    · have beforeOutput := paired.mp detour
      have afterOutput := forceOutput.resolve_left (fun h => shape.clause_ne_after (beforeOutput.symm.trans h))
      exact Or.inl ⟨begins, afterOutput, Or.inr ⟨detour,beforeOutput⟩⟩
  · rcases shape.fromInput _ (predecessor_arc short a p walk input) with invalid | beforeInput
    · exact (distinct (ends.trans invalid.symm)).elim
    · have afterOutput := previous_incidence short p input output beforeInput
      have beforeOutput := forceOutput.resolve_right (fun h => shape.after_ne_input (h.symm.trans afterOutput))
      exact Or.inr ⟨ends, beforeOutput, beforeInput, afterOutput⟩

end NPFormal.GuardedRowIncidence
