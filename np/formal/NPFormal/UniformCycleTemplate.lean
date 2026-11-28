import NPFormal.TwoPortObstruction
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.UniformCycleTemplate
open PermutationMatrix

/-- Identical simple undirected copies; the designated ports are 0 and k-1. -/
structure Template (k : Nat) where
  adjacent : Fin k → Fin k → Bool
  symmetric : ∀ u v, adjacent u v=adjacent v u
  noLoops : ∀ u, adjacent u u=false

def crossing {n k : Nat} (source : Fin n → Fin n → Bool) (x y : Fin n × Fin k) : Bool :=
  x.2.val == k-1 && y.2.val == 0 && x.1 != y.1 && source x.1 y.1

def portAdjacent {n k : Nat} (t : Template k) (source : Fin n → Fin n → Bool)
    (x y : Fin n × Fin k) : Bool :=
  (x.1 == y.1 && t.adjacent x.2 y.2) || crossing source x y || crossing source y x

def compiledGraph {k : Nat} (positive : 0<k) (t : Template k) (g : DirectedSplit.Instance) : HamiltonianEncoding.Instance :=
  ⟨g.n*k,false,fun x y => portAdjacent t g.adjacent
    ((WitnessEquiv.finProduct g.n k positive).decode x) ((WitnessEquiv.finProduct g.n k positive).decode y)⟩

def Correct {k : Nat} (positive : 0<k) (t : Template k) : Prop :=
  ∀ g : DirectedSplit.Instance, 2≤g.n →
    (Nonempty (Solutions DirectedSplit.problem g) ↔
      Nonempty (Solutions HamiltonianEncoding.problem (compiledGraph positive t g)))

theorem two_port_adjacent {n : Nat} (t : Template 2) (source : Fin n → Fin n → Bool)
    (x y : Fin n × Fin 2) :
    portAdjacent t source x y=TwoPortObstruction.portAdjacent (t.adjacent 0 1) source x y := by
  have inside : (x.1 == y.1 && t.adjacent x.2 y.2)=
      (decide (x.1=y.1 ∧ x.2≠y.2) && t.adjacent 0 1) := by
    rw [TwoPortObstruction.two_vertex_signature t.adjacent t.symmetric t.noLoops]
    by_cases vertices : x.1=y.1 <;> by_cases slots : x.2=y.2 <;> simp [vertices,slots]
  rw [portAdjacent,inside]
  rfl

theorem two_graphs_equal (t : Template 2) (g : DirectedSplit.Instance) :
    compiledGraph (by decide) t g=TwoPortObstruction.targetGraph (t.adjacent 0 1) g := by
  change (⟨g.n*2,false,_⟩ : HamiltonianEncoding.Instance)=⟨g.n*2,false,_⟩
  congr 1
  funext x y
  exact two_port_adjacent t g.adjacent _ _

theorem size_lower_bound (k : Nat) (portsDistinct : 2≤k) (t : Template k)
    (correct : Correct (by omega) t) : 3≤k := by
  by_cases three : 3≤k
  · exact three
  · have two : k=2 := by omega
    subst k
    cases linked : t.adjacent 0 1 with
    | false =>
      have equivalence := correct TwoPortObstruction.twoCycle (by decide)
      rw [two_graphs_equal,linked] at equivalence
      obtain ⟨w⟩ := equivalence.mp TwoPortObstruction.two_cycle_positive
      exact False.elim (TwoPortObstruction.unlinked_negative w)
    | true =>
      have equivalence := correct TwoPortObstruction.star (by decide)
      rw [two_graphs_equal,linked] at equivalence
      obtain ⟨w⟩ := equivalence.mpr TwoPortObstruction.linked_positive
      exact False.elim (TwoPortObstruction.star_negative w)

def threeTemplate : Template 3 where
  adjacent u v := decide (u.val+1=v.val ∨ v.val+1=u.val)
  symmetric u v := by simp only [or_comm]
  noLoops u := by simp

theorem three_port_adjacent {n : Nat} (source : Fin n → Fin n → Bool) (x y : Fin n × Fin 3) :
    portAdjacent threeTemplate source x y=SplitPathGraph.portAdjacent source x y := by
  have inside : (x.1 == y.1 && threeTemplate.adjacent x.2 y.2)=SplitPathGraph.internal x y := by
    apply Bool.eq_iff_iff.mpr
    simp [threeTemplate,SplitPathGraph.internal]
  rw [portAdjacent,inside]
  rfl

theorem three_graphs_equal (g : DirectedSplit.Instance) (large : 2≤g.n) :
    compiledGraph (by decide) threeTemplate g=DirectedSplit.targetGraph g := by
  rw [DirectedSplit.targetGraph,ite_eq_left large]
  change (⟨g.n*3,false,_⟩ : HamiltonianEncoding.Instance)=⟨g.n*3,false,_⟩
  congr 1

theorem three_correct : Correct (by decide) threeTemplate := by
  intro g large
  have equivalence := DirectedSplit.reduction.preserves_decision g
  change Nonempty (Solutions DirectedSplit.problem g) ↔
    Nonempty (Solutions HamiltonianEncoding.problem (DirectedSplit.targetGraph g)) at equivalence
  rw [← three_graphs_equal g large] at equivalence
  exact equivalence

theorem vertex_optimum (k : Nat) (portsDistinct : 2≤k) (t : Template k)
    (correct : Correct (by omega) t) (g : DirectedSplit.Instance) (large : 2≤g.n) :
    (DirectedSplit.targetGraph g).n≤(compiledGraph (by omega) t g).n := by
  rw [DirectedSplit.vertices g large]
  change g.n*3≤g.n*k
  exact Nat.mul_le_mul_left g.n (size_lower_bound k portsDistinct t correct)

end NPFormal.UniformCycleTemplate
