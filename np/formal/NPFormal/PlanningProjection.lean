import NPFormal.MatchingDiscovery

set_option autoImplicit false
set_option warningAsError true

/-! Sufficient conditions for the two Atlas 2.2 interfaces. The finite
tables, search coverage and extraction from DIMACS require separate checks. -/

namespace NPFormal.PlanningProjection

open MatchingDiscovery

/-- Pairwise implication paths suffice for uniqueness of a decoded digit.
The actual elimination proof may use only the demand and forbidden tuples. -/
theorem oneHot {L : Type} (arc : L → L → Prop) (holds row : L → Prop)
    (neg : L → L) (edge : ∀ a b, arc a b → holds a → holds b)
    (opposite : ∀ x, holds (neg x) → ¬ holds x)
    (alo : ∃ a, row a ∧ holds a)
    (paths : ∀ a b, row a → row b → a ≠ b → Path arc a (neg b)) :
    ∃ a, row a ∧ holds a ∧ ∀ b, row b → holds b → a = b := by
  obtain ⟨a, ha, live⟩ := alo
  refine ⟨a, ha, live, ?_⟩
  intro b hb h
  apply Classical.byContradiction
  intro ne
  exact opposite b (reach (paths a b ha hb ne) holds edge live) h

variable {S T : Type}

/-- At most n transitions. Early stopping is permitted in either phase. -/
inductive Within (step : S → S → Prop) : Nat → S → S → Prop where
  | stop (n : Nat) (s : S) : Within step n s s
  | next {n : Nat} {s u v : S} : step s u → Within step n u v → Within step (n+1) s v

variable {a b : S → S → Prop} {x y z : S} {k n : Nat}

/-- Dropping side conditions and projecting to fewer pieces are both
forward simulations. A missing pair is enough to rule out a plan. -/
theorem project {r : T → T → Prop} (f : S → T)
    (sim : ∀ u v, a u v → r (f u) (f v)) (h : Within a n x y) :
    Within r n (f x) (f y) := by
  induction h with
  | stop => exact .stop _ _
  | next step _ ih => exact .next (sim _ _ step) ih

theorem appendStep (h : Within a n x y) (step : a y z) :
    Within a (n+1) x z := by
  induction h with
  | stop => exact .next step (.stop _ _)
  | next edge _ ih => exact .next edge (ih step)

theorem backwards (h : Within a n x y) :
    Within (fun u v => a v u) n y x := by
  induction h with
  | stop => exact .stop _ _
  | next edge _ ih => exact appendStep ih edge

/-- The extension search checks a suffix of at most n+k by taking
up to n forward steps before meeting the reverse ball of radius k. -/
theorem split (h : Within a (n+k) x y) :
    ∃ s, Within a n x s ∧ Within (fun u v => a v u) k y s := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨x, .stop _ _, backwards h⟩
  | succ n ih =>
    rw [Nat.succ_add] at h
    cases h with
    | stop => exact ⟨_, .stop _ _, .stop _ _⟩
    | next step rest =>
      obtain ⟨s, left, right⟩ := ih rest
      exact ⟨s, .next step left, right⟩

/-- A position that can finish by restricted moves is already in the
goal fibre of every coordinate preserved by those moves. -/
theorem fixedAtCut (f : S → T) (fix : ∀ u v, b u v → f u = f v)
    (h : Within b k y z) : f y = f z := by
  induction h with
  | stop => rfl
  | next step _ ih => exact (fix _ _ step).trans ih

/-- Every table satisfying the one-step inequalities gives safe pruning,
even if it underestimates distance. -/
theorem lowerBound (d : S → Nat) (lip : ∀ u v, a u v → d u ≤ d v + 1)
    (h : Within a n x y) : d x ≤ d y + n := by
  induction h with
  | stop => omega
  | next step _ ih => exact Nat.le_trans (lip _ _ step) (Nat.add_le_add_right ih 1)

theorem prune (f : S → T) (d : T → Nat)
    (lip : ∀ u v, a u v → d (f u) ≤ d (f v) + 1)
    (fix : ∀ u v, b u v → f u = f v) (zero : d (f z) = 0)
    (left : Within a n x y) (right : Within b k y z) : d (f x) ≤ n := by
  have bound := lowerBound (fun u => d (f u)) lip left
  rw [fixedAtCut f fix right, zero, Nat.zero_add] at bound
  exact bound

/-- Both searches may overapproximate their targets. Filtering the
forward side by an invariant preserved on the reverse side is sound. -/
theorem disjoint (f : S → T) (fix : ∀ u v, b u v → f u = f v)
    (front back : S → Prop)
    (cover : ∀ s, Within a n x s → f s = f z → front s)
    (reverseCover : ∀ s, Within (fun u v => b v u) k z s → back s)
    (empty : ∀ s, front s → back s → False) :
    ¬ ∃ s, Within a n x s ∧ Within b k s z := by
  rintro ⟨s, left, right⟩
  exact empty s (cover s left (fixedAtCut f fix right)) (reverseCover s (backwards right))

end NPFormal.PlanningProjection
