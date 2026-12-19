import Std

set_option autoImplicit false
set_option warningAsError true

/-! The semantic rule for returning a negated trail prefix to a SAT solver.
    LRAT replay on the original instance is still required. -/
namespace NPFormal.LiveGuard

variable {V A : Type}

/-- Evaluating a list of decisions as a conjunction, including the empty root. -/
def holds (v : V) (gs : List (V → Prop)) : Prop := ∀ g ∈ gs, g v

/-- A returned clause is the disjunction of the opposite decision literals. -/
def block (v : V) (gs : List (V → Prop)) : Prop := ∃ g ∈ gs, ¬g v

theorem opposite (v : V) (gs : List (V → Prop)) :
    ¬holds v gs ↔ block v gs := by
  simp [holds, block]

/-- A snapshot may omit clauses, and its extended model need only exist
under the selected prefix. Refuting that relaxation excludes the prefix. -/
theorem discharge (live : V → Prop) (gs : List (V → Prop)) (snapshot : V → A → Prop)
    (lift : ∀ v, live v → holds v gs → ∃ a, snapshot v a)
    (refute : ∀ v a, snapshot v a → False)
    (v : V) (hv : live v) : block v gs := by
  apply (opposite v gs).mp
  intro h
  obtain ⟨a, ha⟩ := lift v hv h
  exact refute v a ha

theorem root (v : V) : ¬block v [] := by simp [block]

/-- A committed clause cannot discard any live model. -/
theorem learn (live : V → Prop) (gs : List (V → Prop))
    (valid : ∀ v, live v → block v gs) (v : V) :
    (live v ∧ block v gs) ↔ live v := by
  exact ⟨And.left, fun h => ⟨h, valid v h⟩⟩

/-- Outside the prefix every guard-augmented extension clause is
automatically true. Inside it, we can use the original extension witness. -/
theorem guardExtension [Nonempty A] (v : V) (gs : List (V → Prop))
    (clauses : List (A → Prop))
    (inside : holds v gs → ∃ a, ∀ c ∈ clauses, c a) :
    ∃ a, ∀ c ∈ clauses, c a ∨ block v gs := by
  by_cases h : holds v gs
  · obtain ⟨a, ha⟩ := inside h
    exact ⟨a, fun c hc => Or.inl (ha c hc)⟩
  · exact ⟨Classical.choice (inferInstance : Nonempty A), fun _ _ => Or.inr ((opposite v gs).mp h)⟩

end NPFormal.LiveGuard
