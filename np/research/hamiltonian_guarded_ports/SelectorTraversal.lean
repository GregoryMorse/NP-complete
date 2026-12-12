import TourDecoding

namespace NPFormal.SelectorTraversal

open PermutationMatrix HamiltonianMatrix TraversalNeighbors GuardedRowIncidence RowOrientation TourDecoding

/-- A mandatory unary clause either lies wholly inside its occurrence or
    uses its two specified external arcs. -/
theorem unary_port_routes {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output before after port : Fin n)
    (outerIn outerOut : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) (p.val before) (p.val after) (p.val port))
    (truth : Bool) (boundary : BoundaryArcs p before after input output truth)
    (mandatory : a (p.val input) (p.val output) = false)
    (incoming : ∀ u, a u (p.val port) = true → u = p.val input ∨ u = outerIn)
    (outgoing : ∀ v, a (p.val port) v = true → v = p.val output ∨ v = outerOut) :
    if truth then
      p.val (previous port) = p.val input ∧ p.val (next port) = p.val output
    else
      p.val (previous port) = outerIn ∧ p.val (next port) = outerOut := by
  have short : 2 ≤ n := by omega
  cases truth
  · have absent := (open_port_available large a p walk input output before after _ shape false boundary mandatory).mpr rfl
    refine ⟨?_, ?_⟩
    · exact (incoming _ (predecessor_arc short a p walk port)).resolve_left
        (fun h => absent.1 (previous_incidence short p port input h))
    · exact (outgoing _ (walk port)).resolve_left
        (fun h => absent.2 (next_incidence short p port output h))
  · have arrived := (signed_occurrence large a p walk input output before after _ shape true boundary).2 mandatory rfl
    have leaves := (paired_detour large a p walk input output _ _ _ shape
      (Or.inl (next_incidence short p before input boundary.1))
      (Or.inr (previous_incidence short p after output boundary.2))).mp arrived
    exact ⟨next_incidence short p input port arrived, previous_incidence short p output port leaves⟩

/-- When both unary ports carry the negative of a selected bit, the external
    first and last vertices come from the same ordered pair. -/
theorem selected_pair_routes {n : Nat} (short : 2 ≤ n) (p : Permutation n)
    (entry exit first last : α → Fin n) (terminal root : Fin n)
    (select : α → Bool) (i : α) (selected : select i = true)
    (entryRoute : ∀ j, select j = true →
      p.val (previous (entry j)) = p.val terminal ∧ p.val (next (entry j)) = p.val (first j))
    (exitRoute : ∀ j, select j = true →
      p.val (previous (exit j)) = p.val (last j) ∧ p.val (next (exit j)) = p.val root) :
    p.val (next terminal) = p.val (entry i) ∧
    p.val (next (entry i)) = p.val (first i) ∧
    p.val (previous (exit i)) = p.val (last i) ∧
    p.val (previous root) = p.val (exit i) := by
  obtain ⟨enter, firstVertex⟩ := entryRoute i selected
  obtain ⟨lastVertex, leave⟩ := exitRoute i selected
  exact ⟨previous_incidence short p (entry i) terminal enter, firstVertex,
    lastVertex, next_incidence short p (exit i) root leave⟩

/-- The terminal's one successor enforces a single selected bit whenever
    each negative unary entry port uses it exactly when the bit is true. -/
theorem terminal_enforces_one_choice {n : Nat} {ι : Type} (short : 2 ≤ n)
    (p : Permutation n) (terminal : Fin n) (entry : ι → Fin n) (select : ι → Bool)
    (entriesDistinct : Function.Injective entry)
    (terminalExit : ∃ i, p.val (next terminal) = p.val (entry i))
    (portUse : ∀ i, select i = true ↔ p.val (previous (entry i)) = p.val terminal) :
    ∃ i, select i = true ∧ ∀ j, select j = true → j = i := by
  obtain ⟨i, enters⟩ := terminalExit
  refine ⟨i, (portUse i).mpr (next_incidence short p terminal (entry i) enters), ?_⟩
  intro j chosen
  have arrives := (portUse j).mp chosen
  have entersJ := previous_incidence short p (entry j) terminal arrives
  exact entriesDistinct (p.property.1 _ _ (entersJ.symm.trans enters))

/-- A rooted tour that enters a region only immediately after the terminal and
    exits it only into the root visits that region as a single suffix. -/
theorem rooted_suffix {n : Nat} (short : 2 ≤ n) (region : Fin n → Bool)
    (terminal : Fin n) (startsOutside : region (zero n short) = false)
    (terminalEnters : region (next terminal) = true)
    (enters : ∀ i, region i = false → region (next i) = true → i = terminal)
    (leaves : ∀ i, region i = true → region (next i) = false → (next i).val = 0) :
    ∀ i : Fin n, region i = true ↔ terminal.val < i.val := by
  have segments (k : Nat) (inside : k < n) :
      region ⟨k, inside⟩ = true ↔ terminal.val < k := by
    induction k with
    | zero =>
      have outside : region ⟨0, inside⟩ = false := startsOutside
      simp [outside]
    | succ k ih =>
      have bound : k < n := by omega
      let i : Fin n := ⟨k, bound⟩
      have step : next i = ⟨k+1, inside⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt inside
      have prev := ih bound
      change (region i = true ↔ terminal.val < k) at prev
      rw [← step]
      by_cases afterTerminal : terminal.val < k
      · have wasInside := prev.mpr afterTerminal
        have isInside : region (next i) = true := by
          cases h : region (next i)
          · have atRoot := leaves i wasInside h
            rw [step] at atRoot
            change k + 1 = 0 at atRoot
            omega
          · rfl
        simp [isInside, show terminal.val < k+1 by omega]
      · by_cases atTerminal : k = terminal.val
        · have eq : i = terminal := Fin.ext atTerminal
          rw [eq, terminalEnters]
          simp [show terminal.val < k+1 by omega]
        · have wasOutside : region i = false := by
            cases h : region i
            · rfl
            · exact (afterTerminal (prev.mp h)).elim
          have isOutside : region (next i) = false := by
            cases h : region (next i)
            · rfl
            · have same := congrArg Fin.val (enters i wasOutside h)
              exact (atTerminal same).elim
          simp [isOutside, show ¬ terminal.val < k+1 by omega]
  exact fun i => segments i.val i.isLt


/-- With mandatory detours the signed direction determines the next vertex
    at each occurrence port, including the clause vertex when it is visited. -/
theorem mandatory_successors {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output before after clause : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) (p.val before) (p.val after) (p.val clause))
    (truth : Bool) (boundary : BoundaryArcs p before after input output truth)
    (mandatory : a (p.val input) (p.val output) = false) :
    if truth then
      p.val (next input) = p.val clause ∧ p.val (next clause) = p.val output ∧
        p.val (next output) = p.val after
    else
      p.val (next input) = p.val before ∧ p.val (next output) = p.val input := by
  have short : 2 ≤ n := by omega
  cases truth
  · have forward := previous_incidence short p before input boundary.1
    have arriving := shape.fromInput _ (predecessor_arc short a p walk input)
    have back := arriving.resolve_left
      (fun h => adjacent_vertices_distinct large p input (forward.trans h.symm))
    exact ⟨forward, previous_incidence short p input output back⟩
  · have firstStep := (signed_occurrence large a p walk input output before after _ shape true boundary).2 mandatory rfl
    have lastStep := previous_incidence short p after output boundary.2
    have entered := (paired_detour large a p walk input output _ _ _ shape
      (Or.inl (next_incidence short p before input boundary.1)) (Or.inr lastStep)).mp firstStep
    exact ⟨firstStep, previous_incidence short p output clause entered, lastStep⟩

/-- Root and pointwise successor choices determine the entire permutation. -/
theorem rooted_reconstruction_unique {n : Nat} (short : 2 ≤ n) (p q : Permutation n)
    (root : p.val (zero n short) = q.val (zero n short))
    (step : ∀ i j, p.val i = q.val j → p.val (next i) = q.val (next j)) :
    p = q := by
  apply Subtype.ext
  funext i
  have agreement (k : Nat) (inside : k < n) :
      p.val ⟨k,inside⟩ = q.val ⟨k,inside⟩ := by
    induction k with
    | zero => exact root
    | succ k ih =>
      have bound : k < n := by omega
      have move : next (⟨k,bound⟩ : Fin n) = ⟨k+1,inside⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt inside
      have after := step _ _ (ih bound)
      simpa only [move] using after
  exact agreement i.val i.isLt
end NPFormal.SelectorTraversal
