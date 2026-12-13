import NPFormal.FiniteGraphCounts
import NPFormal.Sat3

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasIdentity

/-- Each kind of counted position survives at a distinct position of the same kind.
    This permits arbitrary reordering and adding new positions. -/
def Retains {I K : Type} (size : I → K → Nat) (f : I → I) : Prop :=
  ∀ x k, ∃ place : Fin (size x k) → Fin (size (f x) k), Function.Injective place

/-- The diagonal attains the simultaneous lower bounds and keeps the ordinary
    solutions. No hypothesis about the competing map's witness count is needed. -/
theorem identity_optimal {I K : Type} (size : I → K → Nat) (solutions : I → Type) :
    (∀ x, Nonempty (WitnessEquiv (solutions x) (solutions (id x)))) ∧
    Retains size id ∧
    ∀ f, Retains size f → ∀ x k, size (id x) k ≤ size (f x) k := by
  refine ⟨fun x => ⟨WitnessEquiv.refl (solutions x)⟩,
          fun _ _ => ⟨id, fun _ _ h => h⟩, ?_⟩
  intro f h x k
  obtain ⟨place, inj⟩ := h x k
  exact FiniteGraphCounts.retained_vertices place (fun _ _ same => inj same)

abbrev Three := {p : CNF // ∀ c ∈ p.clauses, c.length ≤ 3}

def solutions (p : Three) := {w : Fin p.val.n → Bool // p.val.Satisfied w}

inductive Kind where
  | variable | clause | occurrence

def cost (p : Three) : Kind → Nat
  | .variable => p.val.n
  | .clause => p.val.clauses.length
  | .occurrence => (p.val.clauses.map List.length).sum

/-- Includes unused variables, duplicate occurrences and empty clauses.
    Simplification that removes positions is outside this comparison. -/
theorem three_sat_optimal :
    (∀ p, Nonempty (WitnessEquiv (solutions p) (solutions (id p)))) ∧
    Retains cost id ∧
    ∀ f, Retains cost f → ∀ p k, cost (id p) k ≤ cost (f p) k :=
  identity_optimal cost solutions

end NPFormal.AtlasIdentity
