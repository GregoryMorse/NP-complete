import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

/-! Signed choices may include mandatory singleton rows. Only the occupied
cells of the alternating witness participate. LRAT checks the actual premise IDs. -/
namespace NPFormal.ComponentHall

/-- Slot recovery needs exclusions across different rows. Neither within-row
exclusivity nor intersection of every two rows is required. -/
theorem witness {n : Nat} {L : Type} (owns : Fin (n+1) → L → Prop)
    (chosen : L → Prop) (slot : L → Fin n)
    (alo : ∀ i, ∃ a, owns i a ∧ chosen a)
    (excl : ∀ i j a b, i ≠ j → owns i a → owns j b → slot a = slot b →
      chosen a → chosen b → False) : False := by
  apply HallPrefix.rectangle (n := n) (fun i c => ∃ a, owns i a ∧ chosen a ∧ slot a = c)
  · intro i
    obtain ⟨a, ha, h⟩ := alo i
    exact ⟨slot a, a, ha, h, rfl⟩
  · intro i j c h k
    obtain ⟨a, ha, hx, hc⟩ := h
    obtain ⟨b, hb, hy, hd⟩ := k
    by_cases ij : i = j
    · exact ij
    exact False.elim (excl i j a b ij ha hb (hc.trans hd.symm) hx hy)

variable {R C : Type} (x : R → C → Prop) (r : R) (c : C)

/-- Missing cells denote False. Only a neighbour of the removed column
crossed with a neighbour of the removed row needs a new variable. -/
def shrink (i : R) (j : C) : Prop := x i j ∨ (x i c ∧ x r j)

theorem preserveRow (row : ∀ i, ∃ j, x i j)
    (mutex : ∀ i k j, x i j → x k j → i = k) (i : R) (hi : i ≠ r) :
    ∃ j, j ≠ c ∧ shrink x r c i j := by
  obtain ⟨a, ha⟩ := row i
  by_cases h : a = c
  · subst a
    obtain ⟨b, hb⟩ := row r
    have ne : b ≠ c := by
      intro eq
      subst b
      exact hi (mutex i r c ha hb)
    exact ⟨b, ne, Or.inr ⟨ha, hb⟩⟩
  · exact ⟨a, h, Or.inl ha⟩

theorem preserveMutex (mutex : ∀ i k j, x i j → x k j → i = k)
    (i k : R) (hi : i ≠ r) (hk : k ≠ r) (j : C)
    (a : shrink x r c i j) (b : shrink x r c k j) : i = k := by
  rcases a with ia | ⟨ic, ra⟩ <;> rcases b with kb | ⟨kc, rb⟩
  · exact mutex i k j ia kb
  · exact False.elim (hi (mutex i r j ia rb))
  · exact False.elim (hk (mutex k r j kb ra))
  · exact mutex i k c ic kc

/-- A neighbour loses its only column when the pivot row is a unit. -/
theorem forced (mutex : ∀ i k j, x i j → x k j → i = k)
    (unit : x r c) (i : R) (hi : i ≠ r) : ¬x i c := by
  intro h
  exact hi (mutex i r c h unit)

end NPFormal.ComponentHall
