import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

/-! Semantics and size of the binary-choice adapter. LRAT separately
checks actual clauses, extension pivots and their numbered reasons. -/
namespace NPFormal.BinaryHall

variable {S : Type} {k : Nat}

/-- A pruned branch carries an impossibility proof. Internal splits
only need forward coverage, including at the always-active root. -/
inductive Cover (leaf : S → Prop) : Prop → Prop where
  | dead {p} : (¬ p) → Cover leaf p
  | point {p} (s : S) : (p → leaf s) → Cover leaf p
  | branch {p l r} : (p → l ∨ r) → Cover leaf l → Cover leaf r → Cover leaf p

theorem rowALO {leaf : S → Prop} {p : Prop} (d : Cover leaf p) :
    p → ∃ s, leaf s := by
  induction d with
  | dead h => exact fun a => False.elim (h a)
  | point s h => exact fun a => ⟨s,h a⟩
  | branch h _ _ left right => exact fun a => (h a).elim left right

theorem split (p bit : Prop) :
    p → (p ∧ ¬ bit) ∨ (p ∧ bit) := by
  intro h
  by_cases b : bit
  · exact Or.inr ⟨h,b⟩
  · exact Or.inl ⟨h,b⟩

/-- A mismatch at the first differing bit also proves within-row mutex. -/
theorem rowAMO {x y bit : Prop} (l : x → ¬ bit) (r : y → bit) :
    x → y → False := fun a b => l a (r b)

variable {I : Type} {x y : Prop} {a b : I → Bool}

theorem direct {u v : I → Bool}
    (l : x → a = u) (r : y → b = v) (ban : a = u → b = v → False) :
    x → y → False := fun h g => ban (l h) (r g)

/-- The difference bits need only imply a difference. Signed permutations
are absorbed into the two bit readers for the current pair. -/
theorem difference (d : I → Prop) (someBit : ∃ t, d t)
    (lo : ∀ t, d t → a t = false → b t = false → False)
    (hi : ∀ t, d t → a t = true → b t = true → False)
    (aligned : x → y → ∀ t, a t = b t) : x → y → False := by
  intro l r
  obtain ⟨t, h⟩ := someBit
  have eq := aligned l r t
  cases v : a t with
  | false => exact lo t h v (eq.symm.trans v)
  | true => exact hi t h v (eq.symm.trans v)

theorem refute (leaf : Fin (k+1) → Fin k → Prop)
    (rows : ∀ i, Cover (leaf i) True)
    (mutex : ∀ i j s, i ≠ j → leaf i s → leaf j s → False) : False := by
  apply HallPrefix.rectangle leaf (fun i => rowALO (rows i) trivial)
  intro i j s a' b'
  exact Classical.byContradiction (fun h => mutex i j s h a' b')

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

theorem pairs_exact (n : Nat) : 2 * pairs (n+1) = n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pairs]
    grind

/-- Across the selected rows, a root child takes two definitions,
a deeper wire takes three, and every internal node needs one cover.
The two trees in a pair share no wires. -/
def decoder (children deeper internal : Nat) := 2*children + 3*deeper + internal

def additions (n cost : Nat) :=
  cost + n * pairs (n+1) + HallPrefix.additions n

theorem exact_steps (n cost : Nat) :
    6 * additions n cost + 9*n^2 + 4*n = 6*cost + 25*n^3 := by
  have e := HallPrefix.exact_steps n
  have h := congrArg (fun x : Nat => n*x) (pairs_exact n)
  unfold additions
  grind

/-- The measured 23-row, 22-slot direct input. -/
example : additions 22 (23 * decoder 2 50 31) = 47881 := by decide
example : 23 * 52 + HallPrefix.fresh 22 = 8280 := by decide
set_option maxRecDepth 8192 in
example : additions 64 0 = 1086080 := by decide
set_option maxRecDepth 8192 in
example : additions 64 (65 * decoder 2 124 63) = 1114615 := by decide

end NPFormal.BinaryHall
