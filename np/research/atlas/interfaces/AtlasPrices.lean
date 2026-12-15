import FixedPathRoutes
import NativePathRoutes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasPrices
open WeightedTours

/-- Bundle the particular source witness space with its final city layout.
    A competing encoder must retain the cities at the input of H05Z. -/
structure Plan where
  source : Type
  cities : SymmetricGraphs.Instance
  encode : WitnessEquiv source (Solutions problem (HamiltonianCosts.output true cities))

def cycle (g : SymmetricGraphs.Instance) : Plan :=
  ⟨Solutions SymmetricGraphs.problem g,g,(HamiltonianCosts.reduction true).witnesses g⟩

def directed (g : DirectedSplit.Instance) : Plan :=
  ⟨Solutions DirectedSplit.problem g,SplitCycleDestinations.split g,
    SplitCycleDestinations.tspWitnesses true g⟩

def pinned (g : FixedCyclePaths.Instance) (d : g.graph.directed = true) : Plan :=
  ⟨FixedPathRoutes.Source g,SplitCycleDestinations.split (FixedPathCycle.target true g),
    FixedPathRoutes.tspWitnesses true g d⟩

def path (g : NativePathPrefix.Input) (d : g.graph.directed = false) : Plan :=
  ⟨NativePathPrefix.Source g,NativePathPrefix.undirected true g d,
    NativePathRoutes.tspWitnesses true g d⟩

abbrev output (a : Plan) := HamiltonianCosts.output true a.cities

theorem parameters (a : Plan) : (output a).n = a.cities.n ∧ (output a).weightBits = 1 ∧
    (output a).budget = 0 ∧ (output a).budgetBits = 1 ∧
    payload (output a) = a.cities.n*(a.cities.n-1)/2+1 :=
  HamiltonianCosts.zero_one_parameters a.cities

theorem minimum (a : Plan) (b : Instance) (f : Fin a.cities.n → Fin b.n)
    (inj : ∀ i j, f i = f j → i = j) :
    (output a).n ≤ b.n ∧ pairs (output a) ≤ pairs b ∧
    (output a).weightBits ≤ b.weightBits ∧ (output a).budgetBits ≤ b.budgetBits ∧
    payload (output a) ≤ payload b :=
  HamiltonianCosts.unsigned_format_optimum a.cities b f inj

/-- When the layout has no off-diagonal entries, the weight width is
    unobservable in the payload. This includes the empty H02 branch. -/
theorem equality (a : Plan) (b : Instance) (same : b.n = a.cities.n) :
    payload b = payload (output a) ↔
      b.budgetBits = 1 ∧ (pairs b = 0 ∨ b.weightBits = 1) := by
  rw [(parameters a).2.2.2.2, ← same]
  change pairs b * b.weightBits + b.budgetBits = pairs b + 1 ↔ _
  have bound := b.budgetBitsPositive
  have pos := b.weightBitsPositive
  constructor
  · intro eq
    have low := Nat.mul_le_mul_left (pairs b) (show 1 ≤ b.weightBits by omega)
    rw [Nat.mul_one] at low
    refine ⟨by omega, ?_⟩
    by_cases zero : pairs b = 0
    · exact Or.inl zero
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left (show 0 < pairs b by omega)
        (show pairs b * b.weightBits = pairs b * 1 by rw [Nat.mul_one]; omega))
  · rintro ⟨budget, zero | one⟩
    · simp [budget,zero]
    · simp [budget,one]

theorem counts (a : Plan) (xs : Enumeration a.source) (ys : Enumeration (Solutions problem (output a))) :
    xs.values.length = ys.values.length := by
  classical
  exact witness_count_eq a.encode xs ys

end NPFormal.AtlasPrices
