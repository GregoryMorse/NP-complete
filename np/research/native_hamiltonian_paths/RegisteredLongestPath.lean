import SpanningThresholdMinimum
import NPFormal.Hamiltonian.PathCycleConstants
import NPFormal.FiniteGraphCounts

set_option autoImplicit false

namespace NPFormal.RegisteredLongestPath

abbrev Instance := SpanningLongestPath.Instance

/-- Python's longest-path relation always uses at least one vertex. -/
def problem : Problem where
  Instance := Instance
  Witness := SpanningLongestPath.problem.Witness
  valid g w := SpanningLongestPath.problem.valid g w ∧ 0 < w.1

def clamp (g : Instance) : Instance :=
  ⟨g.n,g.adjacent,max 1 g.minimum⟩

def clampedWitnesses (g : Instance) :
    WitnessEquiv (Solutions problem g) (Solutions SpanningLongestPath.problem (clamp g)) where
  encode w := ⟨w.val,Nat.max_le.mpr ⟨w.property.2,w.property.1.1⟩,w.property.1.2⟩
  decode w := ⟨w.val,⟨Nat.le_trans (Nat.le_max_right _ _) w.property.1,w.property.2⟩,
    Nat.le_trans (Nat.le_max_left _ _) w.property.1⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def positiveWitnesses (g : Instance) (positive : 0 < g.minimum) :
    WitnessEquiv (Solutions SpanningLongestPath.problem g) (Solutions problem g) where
  encode w := ⟨w.val,w.property,Nat.le_trans positive w.property.1⟩
  decode w := ⟨w.val,w.property.1⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def singleton : HamiltonianEncoding.Instance := ⟨1,false,fun _ _ => false⟩

def target (g : HamiltonianEncoding.Instance) : Instance :=
  if g.n = 0 then SpanningLongestPath.target singleton else SpanningLongestPath.target g

private def tinyPaths (g h : HamiltonianEncoding.Instance) (gs : g.n ≤ 1) (hs : h.n ≤ 1) :
    WitnessEquiv (Solutions PathCycleSemantics.problem g) (Solutions PathCycleSemantics.problem h) where
  encode _ := PathCycleSemantics.tinySource h hs
  decode _ := PathCycleSemantics.tinySource g gs
  decode_encode w := (PathCycleSemantics.tinySource_unique g gs w).symm
  encode_decode w := (PathCycleSemantics.tinySource_unique h hs w).symm

def witnesses (g : HamiltonianEncoding.Instance) (undirected : g.directed = false) :
    WitnessEquiv (Solutions PathCycleSemantics.problem g) (Solutions problem (target g)) := by
  by_cases empty : g.n = 0
  · rw [target,ite_eq_left empty]
    exact (tinyPaths g singleton (by omega) (by decide)).trans <|
      (SpanningLongestPath.witnesses singleton rfl).trans
        (positiveWitnesses (SpanningLongestPath.target singleton) (by decide))
  · rw [target,ite_eq_right empty]
    exact (SpanningLongestPath.witnesses g undirected).trans
      (positiveWitnesses (SpanningLongestPath.target g) (by change 0 < g.n; omega))

theorem parameters (g : HamiltonianEncoding.Instance) :
    (target g).n = max 1 g.n ∧ (target g).minimum = max 1 g.n ∧
      (FiniteGraphCounts.edges (target g).adjacent).length =
        (FiniteGraphCounts.edges g.adjacent).length := by
  by_cases empty : g.n = 0
  · have noEdges : (FiniteGraphCounts.edges g.adjacent).length = 0 := by
      cases g with
      | mk n d adj => change n = 0 at empty; subst n; rfl
    have out : target g = SpanningLongestPath.target singleton := ite_eq_left empty
    rw [out,noEdges,empty]
    decide
  · have positive : 1 ≤ g.n := by omega
    have out : target g = SpanningLongestPath.target g := ite_eq_right empty
    rw [out,Nat.max_eq_right positive]
    exact ⟨rfl,rfl,rfl⟩

theorem positive_target_vertices (g : Instance) (yes : Nonempty (Solutions problem g)) :
    1 ≤ g.n := by
  obtain ⟨w⟩ := yes
  exact Nat.le_trans w.property.2 w.property.1.2.1

/-- The order-only threshold minimum applies to the actual nonempty relation,
including alternative thresholds of zero. -/
theorem threshold_forced (m threshold : Nat)
    (preserves : ∀ g : HamiltonianEncoding.Instance, g.n = m+2 → g.directed = false →
      (Nonempty (Solutions PathCycleSemantics.problem g) ↔
        Nonempty (Solutions problem ⟨g.n,g.adjacent,threshold⟩))) : threshold = m+2 := by
  have required := SpanningThresholdMinimum.threshold_forced m (max 1 threshold) (by
    intro g order undirected
    exact (preserves g order undirected).trans ⟨
      fun ⟨w⟩ => ⟨(clampedWitnesses ⟨g.n,g.adjacent,threshold⟩).encode w⟩,
      fun ⟨w⟩ => ⟨(clampedWitnesses ⟨g.n,g.adjacent,threshold⟩).decode w⟩⟩)
  omega

end NPFormal.RegisteredLongestPath
