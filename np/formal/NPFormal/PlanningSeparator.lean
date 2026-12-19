import NPFormal.PlanningProjection

set_option autoImplicit false
set_option warningAsError true

/-! Local correctness of the meet separator. These results concern
propositions, independently of numbering, trace syntax and search. -/

namespace NPFormal.PlanningSeparator

variable {I A B : Type}

/-- An accepting branch needs its test and its continuation. A rejecting
clause chooses one obstruction from each branch. The second implication
does not require a one-hot assumption, even on unrealizable states. -/
def Accept (tag child : I → Prop) : Prop := ∃ i, tag i ∧ child i

theorem introduce (tag child : I → Prop) (i : I) (t : tag i) (c : child i) :
    Accept tag child := ⟨i, t, c⟩

theorem reject (tag child : I → Prop) (obstruct : ∀ i, ¬ tag i ∨ ¬ child i) :
    ¬ Accept tag child := by
  rintro ⟨i, ht, hc⟩
  exact (obstruct i).elim (fun h => h ht) (fun h => h hc)

/-- Each negative clause selects one factor of every term. Its
resolvent with the positive clause for term i has complementary
occurrences of that factor. -/
theorem reverseClause (tag child pick : I → Prop)
    (choice : ∀ i, pick i = tag i ∨ pick i = child i) :
    Accept tag child → ∃ i, pick i := by
  rintro ⟨i, ht, hc⟩
  refine ⟨i, ?_⟩
  rcases choice i with h | h
  · exact h.symm ▸ ht
  · exact h.symm ▸ hc

/-- A conditional implication chain supports the two polarities used
at the meet, including the negative case by contraposition. -/
theorem transport (guard first mid last : Prop)
    (left : guard → mid → first) (right : guard → last → mid) (h : guard) :
    (last → first) ∧ (¬ first → ¬ last) := by
  have f := fun t => left h (right h t)
  exact ⟨f, fun n t => n (f t)⟩

/-- Concrete conflicts let a shared signature retain the disjunction
of the still possible future words. -/
theorem sharedLeaf (past : Prop) (future : B → Prop)
    (conflict : ∀ b, past → future b → False) :
    past → ¬ ∃ b, future b := by
  rintro h ⟨b, hb⟩
  exact conflict b h hb

/-- Only one disagreeing retained bit per forward state is required.
No assumption is made on bits outside the retained set. -/
theorem distinguish (actual target : I → Bool) (keep : I → Prop)
    (diff : ∃ i, keep i ∧ actual i ≠ target i) :
    ¬ ∀ i, keep i → actual i = target i := by
  obtain ⟨i, k, ne⟩ := diff
  exact fun h => ne (h i k)

/-- Discharge a guarded split. An excluded branch can use the adjacent
move restriction, and a live one can use its recursively proved clause. -/
theorem split (guard goal : Prop) (turn : I → Prop)
    (cover : ∃ i, turn i)
    (branch : ∀ i, (guard → ¬ turn i) ∨ (guard → turn i → goal)) :
    guard → goal := by
  intro h
  obtain ⟨i, hi⟩ := cover
  rcases branch i with no | yes
  · exact False.elim (no h hi)
  · exact yes h hi

theorem meet (past : A → Prop) (future : B → Prop) (gate : Prop)
    (left : ∃ a, past a) (right : ∃ b, future b)
    (negative : ∀ a, past a → ¬ gate)
    (positive : ∀ b, future b → gate) : False := by
  obtain ⟨a, ha⟩ := left
  obtain ⟨b, hb⟩ := right
  exact negative a ha (positive b hb)

end NPFormal.PlanningSeparator
