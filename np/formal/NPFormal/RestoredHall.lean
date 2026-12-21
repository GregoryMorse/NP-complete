import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RestoredHall

/-- Resolving out a choice from a demand and all its exclusions.
The demand tail need not be exclusive. -/
theorem eliminate {I : Type} (tail : Prop) (others : I → Prop) :
    (∃ x : Prop, (x ∨ tail) ∧ ∀ i, x → ¬ others i) ↔
    (∀ i, tail ∨ ¬ others i) := by
  classical
  constructor
  · rintro ⟨x, h, exclude⟩ i
    exact h.elim (fun hx => Or.inr (exclude i hx)) Or.inl
  · intro h
    refine ⟨¬ tail, (Classical.em tail).symm, ?_⟩
    intro i ht
    exact (h i).resolve_left ht

/-- Only use a missing slot if the surviving choices in that row are all false. -/
theorem restored {k : Nat} (old hole : Fin (k+1) → Fin k → Prop)
    (demand : ∀ i, (∃ j, old i j) ∨ ∃ j, hole i j)
    (mutex : ∀ i r j, old i j → old r j → i = r)
    (separate : ∀ i r j, hole i j → hole r j → i = r)
    (resolvent : ∀ i r j, hole i j → old r j → ∃ t, old i t) : False := by
  classical
  let x := fun i j => old i j ∨ (hole i j ∧ ¬ ∃ t, old i t)
  apply HallPrefix.rectangle x
  · intro i
    by_cases h : ∃ t, old i t
    · obtain ⟨t, ht⟩ := h
      exact ⟨t, Or.inl ht⟩
    · obtain ⟨j, hj⟩ := (demand i).resolve_left h
      exact ⟨j, Or.inr ⟨hj, h⟩⟩
  · intro i r j a b
    rcases a with hi | ⟨hi, ni⟩ <;> rcases b with hr | ⟨hr, nr⟩
    · exact mutex i r j hi hr
    · exact False.elim (nr (resolvent r i j hr hi))
    · exact False.elim (ni (resolvent i r j hi hr))
    · exact separate i r j hi hr

/-- One new row plus k exclusions per eliminated cell. -/
def additions (k e : Nat) := HallPrefix.additions k + e * (k+1)

theorem exact_steps (k e : Nat) :
    3 * additions k e + 6*k^2 + 2*k = 11*k^3 + 3*e*(k+1) := by
  unfold additions
  have := HallPrefix.exact_steps k
  grind

example : additions 12 12 = 6196 := by decide

end NPFormal.RestoredHall
