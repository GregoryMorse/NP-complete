import NPFormal.Counting

/- Pairwise intersecting directed arcs with at most one incoming and one
   outgoing arc at each vertex form a subgraph of a directed triangle. -/
namespace NPFormal.IntersectingArcs

structure System (V : Type) where
  arc : V → V → Prop
  loopless : ∀ u, ¬arc u u
  noReverse : ∀ u v, arc u v → ¬arc v u
  outgoing : ∀ u v w, arc u v → arc u w → v = w
  incoming : ∀ u v w, arc v u → arc w u → v = w
  intersects : ∀ a b u v, arc a b → arc u v → a = u ∨ a = v ∨ b = u ∨ b = v

inductive Shape (V : Type) where
  | empty
  | single (u v : V) (distinct : u ≠ v)
  | path (u v w : V) (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w)
  | triangle (u v w : V) (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w)

def Shape.arc {V : Type} : Shape V → V → V → Prop
  | .empty, _, _ => False
  | .single u v _, a, b => a = u ∧ b = v
  | .path u v w _ _ _, a, b => (a = u ∧ b = v) ∨ (a = v ∧ b = w)
  | .triangle u v w _ _ _, a, b =>
      (a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u)

theorem chain_distinct {V : Type} (s : System V) {u v w : V}
    (first : s.arc u v) (second : s.arc v w) : u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  refine ⟨?_, ?_, ?_⟩
  · intro same
    subst v
    exact s.loopless u first
  · intro same
    subst w
    exact s.loopless v second
  · intro same
    subst w
    exact s.noReverse u v first second

theorem on_chain {V : Type} (s : System V) {u v w a b : V}
    (first : s.arc u v) (second : s.arc v w) (edge : s.arc a b) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u) := by
  classical
  by_cases atStart : a = v
  · subst a
    exact Or.inr (Or.inl ⟨rfl, s.outgoing v b w edge second⟩)
  by_cases atEnd : b = v
  · subst b
    exact Or.inl ⟨s.incoming v a u edge first, rfl⟩
  have reachesU : b = u := by
    rcases s.intersects a b u v edge first with hit | hit | hit | hit
    · subst a
      exact (atEnd (s.outgoing _ _ _ edge first)).elim
    · exact (atStart hit).elim
    · exact hit
    · exact (atEnd hit).elim
  have startsW : a = w := by
    rcases s.intersects a b v w edge second with hit | hit | hit | hit
    · exact (atStart hit).elim
    · exact hit
    · exact (atEnd hit).elim
    · exact ((chain_distinct s first second).2.2 (reachesU.symm.trans hit)).elim
  exact Or.inr (Or.inr ⟨startsW, reachesU⟩)

theorem classify {V : Type} (s : System V) :
    ∃ shape : Shape V, ∀ a b, s.arc a b ↔ shape.arc a b := by
  classical
  by_cases chain : ∃ u v w, s.arc u v ∧ s.arc v w
  · obtain ⟨u, v, w, first, second⟩ := chain
    obtain ⟨uv, vw, uw⟩ := chain_distinct s first second
    by_cases closed : s.arc w u
    · refine ⟨.triangle u v w uv vw uw, fun a b => ⟨on_chain s first second, ?_⟩⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact first
      · exact second
      · exact closed
    · refine ⟨.path u v w uv vw uw, ?_⟩
      intro a b
      constructor
      · intro edge
        rcases on_chain s first second edge with this | this | ⟨rfl, rfl⟩
        · exact Or.inl this
        · exact Or.inr this
        · exact (closed edge).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact first
        · exact second
  · by_cases nonempty : ∃ u v, s.arc u v
    · obtain ⟨u, v, first⟩ := nonempty
      have different : u ≠ v := by
        intro same
        subst v
        exact s.loopless u first
      refine ⟨.single u v different, ?_⟩
      intro a b
      constructor
      · intro edge
        rcases s.intersects a b u v edge first with hit | hit | hit | hit
        · subst a
          exact ⟨rfl, s.outgoing _ _ _ edge first⟩
        · subst a
          exact (chain ⟨u, v, b, first, edge⟩).elim
        · subst b
          exact (chain ⟨a, u, v, edge, first⟩).elim
        · subst b
          exact ⟨s.incoming _ _ _ edge first, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact first
    · exact ⟨.empty, fun a b => ⟨fun edge => nonempty ⟨a, b, edge⟩, False.elim⟩⟩

end NPFormal.IntersectingArcs
