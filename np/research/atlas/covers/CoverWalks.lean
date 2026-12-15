import CoverTours
import RegisteredLongestPath
import SpanningLongestCycle
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverWalks
open CoverLayout CoverSearch PermutationMatrix SpanningLongestPath
open SpanningLongestCycle (around)

variable {n k : Nat}

theorem line (g : Adj n) (w : Fin k → Fin n) (eq : k = n) (simple : Simple w) :
    Consecutive (trim (free n) false g) w ↔ Consecutive g w := by
  subst k
  exact CoverTours.steps false g ⟨w,simple,CompactMapWitnesses.endomap_surjective n w simple⟩

theorem loop (g : Adj n) (w : Fin k → Fin n) (eq : k = n) (large : 3 ≤ k) (simple : Simple w) :
    around (trim (cycle n) false g) w ↔ around g w := by
  subst k
  exact CoverTours.circular (by omega) false g ⟨w,simple,CompactMapWitnesses.endomap_surjective n w simple⟩

def output (g : Instance) {m : Nat} (l : Layout g.n m) : Instance :=
  ⟨g.n,trim l false g.adjacent,g.minimum⟩

theorem path_iff (g : Instance) (span : g.n ≤ g.minimum)
    (w : Σ len : Nat, Fin len → Fin g.n) :
    RegisteredLongestPath.problem.valid (output g (free g.n)) w ↔
      RegisteredLongestPath.problem.valid g w := by
  constructor
  · rintro ⟨⟨low,high,simple,edges,dir⟩,pos⟩
    exact ⟨⟨low,high,simple,(line _ _ (Nat.le_antisymm high (Nat.le_trans span low)) simple).mp edges,
      dir⟩,pos⟩
  · rintro ⟨⟨low,high,simple,edges,dir⟩,pos⟩
    exact ⟨⟨low,high,simple,(line _ _ (Nat.le_antisymm high (Nat.le_trans span low)) simple).mpr edges,
      dir⟩,pos⟩

theorem cycle_iff (g : Instance) (span : g.n ≤ g.minimum)
    (w : Σ len : Nat, Fin len → Fin g.n) :
    SpanningLongestCycle.problem.valid (output g (cycle g.n)) w ↔
      SpanningLongestCycle.problem.valid g w := by
  constructor
  · rintro ⟨large,low,high,simple,edges,canonical⟩
    exact ⟨large,low,high,simple,(loop _ _ (Nat.le_antisymm high (Nat.le_trans span low)) large simple).mp edges,
      canonical⟩
  · rintro ⟨large,low,high,simple,edges,canonical⟩
    exact ⟨large,low,high,simple,(loop _ _ (Nat.le_antisymm high (Nat.le_trans span low)) large simple).mpr edges,
      canonical⟩

/-- Transport the variable-length witness predicates without changing
    shorter-walk inputs, which are outside the atlas comparison class. -/
def paths : ParsimoniousReduction RegisteredLongestPath.problem RegisteredLongestPath.problem where
  map g := if g.n ≤ g.minimum then output g (free g.n) else g
  witnesses g := by
    by_cases h : g.n ≤ g.minimum
    · erw [ite_eq_left h]
      exact (WitnessEquiv.refl (Σ len : Nat, Fin len → Fin g.n)).restrict _ _
        (fun w => (path_iff g h w).symm)
    erw [ite_eq_right h]
    exact WitnessEquiv.refl _

def cycles : ParsimoniousReduction SpanningLongestCycle.problem SpanningLongestCycle.problem where
  map g := if g.n ≤ g.minimum then output g (cycle g.n) else g
  witnesses g := by
    by_cases h : g.n ≤ g.minimum
    · erw [ite_eq_left h]
      exact (WitnessEquiv.refl (Σ len : Nat, Fin len → Fin g.n)).restrict _ _
        (fun w => (cycle_iff g h w).symm)
    erw [ite_eq_right h]
    exact WitnessEquiv.refl _

/-- The suffix can follow any exact prefix without changing the witness
    convention of the destination. Both graph orientations use the same
    cycle and free-path proofs. -/
inductive Mode where
  | cycle | path | specified | longestPath | longestCycle

def destination : Mode → Problem
  | .cycle => HamiltonianEncoding.problem
  | .path => PathCycleSemantics.problem
  | .specified => FixedCyclePaths.problem
  | .longestPath => RegisteredLongestPath.problem
  | .longestCycle => SpanningLongestCycle.problem

def optimize : (m : Mode) → ParsimoniousReduction (destination m) (destination m)
  | .cycle => CoverTours.cycles
  | .path => CoverTours.paths
  | .specified => CoverTours.specified
  | .longestPath => paths
  | .longestCycle => cycles

def append {P : Problem} (m : Mode) (f : ParsimoniousReduction P (destination m)) :
    ParsimoniousReduction P (destination m) := f.trans (optimize m)

theorem counts {P : Problem} (m : Mode) (f : ParsimoniousReduction P (destination m)) (p : P.Instance)
    (a : Enumeration (Solutions P p))
    (b : Enumeration (Solutions (destination m) ((append m f).map p))) :
    a.values.length = b.values.length := by
  classical
  exact witness_count_eq ((append m f).witnesses p) a b

end NPFormal.CoverWalks
