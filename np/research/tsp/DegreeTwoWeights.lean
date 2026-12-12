import SortedTourMask
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DegreeTwoWeights
open FiniteRegions

def degree {n : Nat} (adj : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => v != u && adj v u)).length

theorem arc_sum {n : Nat} (adj : Fin n → Fin n → Bool) :
    (HamiltonianBounds.arcs adj).length=mass (List.finRange n) (degree adj) := by
  simp only [HamiltonianBounds.arcs,List.length_flatMap,List.length_map,degree,mass]
  rfl

theorem edge_count {n : Nat} (adj : Fin n → Fin n → Bool) (symmetric : ∀ a b,adj a b=adj b a)
    (two : ∀ v,degree adj v=2) : (FiniteGraphCounts.edges adj).length=n := by
  have size := FiniteGraphCounts.doubled adj symmetric
  rw [arc_sum,mass_congr _ _ (fun _ => 2) two,mass_const,List.length_finRange] at size
  omega

def edgeCost (g : WeightedTours.Instance) (adj : Fin g.n → Fin g.n → Bool) : Nat :=
  mass (FiniteGraphCounts.edges adj) (fun (u,v) => g.weight u v)

theorem cost_bound (g : WeightedTours.Instance) (adj : Fin g.n → Fin g.n → Bool)
    (symmetric : ∀ a b,adj a b=adj b a) (two : ∀ v,degree adj v=2) :
    edgeCost g adj≤SortedTourMask.maxMass g.n g.weightBits := by
  have maximum := mass_le_const (FiniteGraphCounts.edges adj) (fun (u,v) => g.weight u v)
    (2^g.weightBits-1) (fun e _ => by
      change g.weight e.1 e.2≤2^g.weightBits-1
      have fit := g.weightsFit e.1 e.2
      omega)
  simpa only [edgeCost,edge_count adj symmetric two,SortedTourMask.maxMass,Nat.mul_comm] using maximum

/-- Degree alone supplies the no-overflow premise, including disconnected
    degree-two masks that the reachability circuit will later reject. -/
theorem word_fits (g : WeightedTours.Instance) (adj : Fin g.n → Fin g.n → Bool)
    (symmetric : ∀ a b,adj a b=adj b a) (two : ∀ v,degree adj v=2) :
    edgeCost g adj<2^BinaryWidths.width (SortedTourMask.maxMass g.n g.weightBits) :=
  Nat.lt_of_le_of_lt (cost_bound g adj symmetric two) (BinaryWidths.fits _)

end NPFormal.DegreeTwoWeights
