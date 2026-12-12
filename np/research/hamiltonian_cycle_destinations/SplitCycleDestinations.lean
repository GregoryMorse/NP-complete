import NPFormal.DirectedSplit
import NPFormal.TemplateCostBounds
import NPFormal.HamiltonianCosts
import SpanningLongestCycle

set_option autoImplicit false

namespace NPFormal.SplitCycleDestinations

/-- View the actual H02 graph as a symmetric source for downstream reducers. -/
def split (g : DirectedSplit.Instance) : SymmetricGraphs.Instance :=
  if 2 ≤ g.n then
    ⟨g.n*3,SplitPathGraph.adjacent g.adjacent,SplitPathGraph.symmetric g.adjacent⟩
  else ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem split_graph (g : DirectedSplit.Instance) :
    SymmetricGraphs.graph (split g) = DirectedSplit.targetGraph g := by
  by_cases live : 2 ≤ g.n
  · simp only [split,DirectedSplit.targetGraph,ite_eq_left live] <;> rfl
  · simp only [split,DirectedSplit.targetGraph,ite_eq_right live] <;> rfl

def splitWitnesses (g : DirectedSplit.Instance) :
    WitnessEquiv (Solutions DirectedSplit.problem g) (Solutions SymmetricGraphs.problem (split g)) := by
  change WitnessEquiv (Solutions DirectedSplit.problem g)
    (Solutions HamiltonianEncoding.problem (SymmetricGraphs.graph (split g)))
  rw [split_graph]
  exact DirectedSplit.reduction.witnesses g

def tspTarget (zeroOne : Bool) (g : DirectedSplit.Instance) : WeightedTours.Instance :=
  HamiltonianCosts.output zeroOne (split g)

def longestTarget (g : DirectedSplit.Instance) : SpanningLongestPath.Instance :=
  SpanningLongestCycle.target (SymmetricGraphs.graph (split g))

def tspWitnesses (zeroOne : Bool) (g : DirectedSplit.Instance) :
    WitnessEquiv (Solutions DirectedSplit.problem g) (Solutions WeightedTours.problem (tspTarget zeroOne g)) :=
  (splitWitnesses g).trans ((HamiltonianCosts.reduction zeroOne).witnesses (split g))

def longestWitnesses (g : DirectedSplit.Instance) :
    WitnessEquiv (Solutions DirectedSplit.problem g) (Solutions SpanningLongestCycle.problem (longestTarget g)) :=
  (splitWitnesses g).trans (SpanningLongestCycle.witnesses (SymmetricGraphs.graph (split g)) rfl)

theorem tsp_count (zeroOne : Bool) (g : DirectedSplit.Instance)
    [BEq (Solutions WeightedTours.problem (tspTarget zeroOne g))]
    [LawfulBEq (Solutions WeightedTours.problem (tspTarget zeroOne g))]
    (source : Enumeration (Solutions DirectedSplit.problem g))
    (target : Enumeration (Solutions WeightedTours.problem (tspTarget zeroOne g))) :
    source.values.length = target.values.length :=
  witness_count_eq (tspWitnesses zeroOne g) source target

theorem longest_count (g : DirectedSplit.Instance)
    [BEq (Solutions SpanningLongestCycle.problem (longestTarget g))]
    [LawfulBEq (Solutions SpanningLongestCycle.problem (longestTarget g))]
    (source : Enumeration (Solutions DirectedSplit.problem g))
    (target : Enumeration (Solutions SpanningLongestCycle.problem (longestTarget g))) :
    source.values.length = target.values.length :=
  witness_count_eq (longestWitnesses g) source target

def order (g : DirectedSplit.Instance) := if 2 ≤ g.n then 3*g.n else 0

theorem split_order (g : DirectedSplit.Instance) : (split g).n = order g := by
  by_cases live : 2 ≤ g.n <;> simp [split,order,live,Nat.mul_comm]

theorem zero_one_parameters (g : DirectedSplit.Instance) :
    let N := order g
    let out := tspTarget true g
    out.n = N ∧ WeightedTours.pairs out = N*(N-1)/2 ∧
      out.weightBits = 1 ∧ out.budget = 0 ∧ out.budgetBits = 1 ∧
      WeightedTours.payload out = N*(N-1)/2+1 := by
  dsimp only
  have size := HamiltonianCosts.zero_one_parameters (split g)
  have pairs : WeightedTours.pairs (tspTarget true g) = (split g).n*((split g).n-1)/2 := rfl
  simpa only [tspTarget,split_order] using
    (show (tspTarget true g).n = (split g).n ∧
      WeightedTours.pairs (tspTarget true g) = (split g).n*((split g).n-1)/2 ∧ _ from
      ⟨size.1,pairs,size.2⟩)

theorem metric_parameters (g : DirectedSplit.Instance) :
    let N := order g
    let out := tspTarget false g
    out.n = N ∧ WeightedTours.pairs out = N*(N-1)/2 ∧
      out.weightBits = 2 ∧ out.budget = N ∧ out.budgetBits = BinaryWidths.width N ∧
      WeightedTours.payload out = N*(N-1)/2*2+BinaryWidths.width N := by
  dsimp only
  have size := HamiltonianCosts.metric_parameters (split g)
  have pairs : WeightedTours.pairs (tspTarget false g) = (split g).n*((split g).n-1)/2 := rfl
  simpa only [tspTarget,split_order] using
    (show (tspTarget false g).n = (split g).n ∧
      WeightedTours.pairs (tspTarget false g) = (split g).n*((split g).n-1)/2 ∧ _ from
      ⟨size.1,pairs,size.2⟩)

theorem longest_order (g : DirectedSplit.Instance) :
    (longestTarget g).n = order g ∧ (longestTarget g).minimum = order g :=
  ⟨split_order g,split_order g⟩

theorem longest_edges (g : DirectedSplit.Instance) :
    (FiniteGraphCounts.edges (longestTarget g).adjacent).length =
      if 2 ≤ g.n then 2*g.n+(HamiltonianBounds.arcs g.adjacent).length else 0 := by
  change (FiniteGraphCounts.edges (SymmetricGraphs.graph (split g)).adjacent).length = _
  rw [split_graph]
  by_cases live : 2 ≤ g.n
  · rw [ite_eq_left live]
    simpa only [Nat.mul_comm g.n 2] using (TemplateCostBounds.split_parameters g live).2
  · rw [ite_eq_right live]
    exact (TemplateCostBounds.small_parameters g live).2

/-- Equal-graph spanning-threshold suffixes preserve both template size
comparisons, with the same vertex comparison for the threshold. -/
theorem longest_minimum {k : Nat} (ports : 2 ≤ k) (t : UniformCycleTemplate.Template k)
    (correct : UniformCycleTemplate.Correct (by omega) t) (g : DirectedSplit.Instance) (live : 2 ≤ g.n) :
    let out := SpanningLongestCycle.target (UniformCycleTemplate.compiledGraph (by omega) t g)
    (longestTarget g).n ≤ out.n ∧
      (FiniteGraphCounts.edges (longestTarget g).adjacent).length ≤ (FiniteGraphCounts.edges out.adjacent).length ∧
      (longestTarget g).minimum ≤ out.minimum := by
  let alt := UniformCycleTemplate.compiledGraph (by omega) t g
  change (SymmetricGraphs.graph (split g)).n ≤ alt.n ∧
    (FiniteGraphCounts.edges (SymmetricGraphs.graph (split g)).adjacent).length ≤
      (FiniteGraphCounts.edges alt.adjacent).length ∧ (SymmetricGraphs.graph (split g)).n ≤ alt.n
  rw [split_graph]
  have size := TemplateCostBounds.simultaneous_optimum k ports t correct g live
  exact ⟨size.1,size.2,size.1⟩

private theorem split_order_le {k : Nat} (ports : 2 ≤ k) (t : UniformCycleTemplate.Template k)
    (correct : UniformCycleTemplate.Correct (by omega) t) (g : DirectedSplit.Instance)
    (target : WeightedTours.Instance) (retain : Fin (g.n*k) → Fin target.n)
    (injective : ∀ a b, retain a = retain b → a = b) : (split g).n ≤ target.n := by
  have template := UniformCycleTemplate.size_lower_bound k ports t correct
  have bound := FiniteGraphCounts.retained_vertices retain injective
  rw [split_order]
  by_cases live : 2 ≤ g.n
  · simp only [order,ite_eq_left live]
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ template) bound
  · simp [order,live]

/-- The zero/one route attains the dense unsigned size minima over
decision-correct uniform two-port split templates followed by vertex retention. -/
theorem zero_one_minimum {k : Nat} (ports : 2 ≤ k) (t : UniformCycleTemplate.Template k)
    (correct : UniformCycleTemplate.Correct (by omega) t) (g : DirectedSplit.Instance)
    (target : WeightedTours.Instance) (retain : Fin (g.n*k) → Fin target.n)
    (injective : ∀ a b, retain a = retain b → a = b) :
    (tspTarget true g).n ≤ target.n ∧ WeightedTours.pairs (tspTarget true g) ≤ WeightedTours.pairs target ∧
      (tspTarget true g).weightBits ≤ target.weightBits ∧ (tspTarget true g).budgetBits ≤ target.budgetBits ∧
      WeightedTours.payload (tspTarget true g) ≤ WeightedTours.payload target := by
  have orderBound := split_order_le ports t correct g target retain injective
  exact HamiltonianCosts.unsigned_format_optimum (split g) target (Fin.castLE orderBound)
    (fun _ _ same => Fin.ext (congrArg (fun u : Fin target.n => u.val) same))

theorem metric_minimum {k : Nat} (ports : 2 ≤ k) (t : UniformCycleTemplate.Template k)
    (correct : UniformCycleTemplate.Correct (by omega) t) (g : DirectedSplit.Instance)
    (target : WeightedTours.Instance) (retain : Fin (g.n*k) → Fin target.n)
    (injective : ∀ a b, retain a = retain b → a = b)
    (bad : Nat) (distinctPositive : 2 ≤ bad) (capacity : bad < 2^target.weightBits)
    (budgetRoom : target.n ≤ target.budget) :
    (tspTarget false g).n ≤ target.n ∧ WeightedTours.pairs (tspTarget false g) ≤ WeightedTours.pairs target ∧
      (tspTarget false g).weightBits ≤ target.weightBits ∧ (tspTarget false g).budgetBits ≤ target.budgetBits ∧
      WeightedTours.payload (tspTarget false g) ≤ WeightedTours.payload target := by
  have orderBound := split_order_le ports t correct g target retain injective
  exact HamiltonianCosts.positive_format_optimum (split g) target (Fin.castLE orderBound)
    (fun _ _ same => Fin.ext (congrArg (fun u : Fin target.n => u.val) same)) bad distinctPositive capacity budgetRoom

end NPFormal.SplitCycleDestinations
