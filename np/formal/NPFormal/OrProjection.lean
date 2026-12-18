import Std

set_option autoImplicit false
set_option warningAsError true

/-! Local semantics and proof-addition counts for the OR substitution in
Atlas. The C++ recognizer must supply every leaf. LRAT checks their IDs. -/
namespace NPFormal.OrProjection

def gate (a b z : Bool) : Prop :=
  (z = true ∨ a = false) ∧ (z = true ∨ b = false) ∧
  (z = false ∨ a = true ∨ b = true)

theorem gate_iff (a b z : Bool) : gate a b z ↔ z = (a || b) := by
  unfold gate
  cases a <;> cases b <;> cases z <;> decide

/-- All expansions of negative ORs below a common disjunction d. -/
def leaves : List (Bool × Bool) → Prop → Prop
  | [], d => d
  | (a,b) :: xs, d =>
      leaves xs (d ∨ a = false) ∧ leaves xs (d ∨ b = false)

def negative (xs : List (Bool × Bool)) : Prop :=
  ∃ x ∈ xs, (x.1 || x.2) = false

theorem collapse (xs : List (Bool × Bool)) (d : Prop) :
    leaves xs d ↔ d ∨ negative xs := by
  induction xs generalizing d with
  | nil => simp [leaves, negative]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have split : negative ((a,b)::xs) ↔ (a || b) = false ∨ negative xs := by
      simp [negative]
    rw [leaves, ih, ih, split]
    cases a <;> cases b <;> simp <;> grind

/-- Positive coordinates require both source literals in the same clause. -/
theorem positive (a b z : Bool) (g : gate a b z) (d : Prop) :
    (d ∨ a = true ∨ b = true) ↔ d ∨ z = true := by
  rw [(gate_iff a b z).mp g]
  simp

/-- An all-negative leaf already has an input ID. Otherwise the positive
coordinates cost a single RUP addition at that leaf. -/
def additions : Nat → Nat → Nat
  | 0, c => c
  | n+1, c => 2 * additions n c + 1

theorem tree_count (n c : Nat) :
    additions n c + 1 = 2^n * (c+1) := by
  induction n with
  | zero => simp [additions]
  | succ n ih =>
    rw [additions, Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc, ← ih]
    omega

theorem ternary_counts :
    additions 0 1 + 3 * additions 2 1 = 22 ∧
    3 * additions 1 1 + additions 3 0 = 16 := by decide

end NPFormal.OrProjection
