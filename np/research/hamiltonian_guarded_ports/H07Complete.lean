import CycleRooting
import SelectorSizes
import H07Frontend

namespace NPFormal.H07Complete

open HamiltonianMatrix TraversalSymmetry
open SelectorLabels SelectorSuffix SelectorSource SelectorSourceCycle SelectorPathDecode SelectorRoster
open H07Frontend (SourceSolutions TargetSolutions)

def input {n : Nat} (edges : List (Fin n × Fin n)) : SymmetricGraphs.Instance :=
  ⟨n, undirectedArc edges, by intro u v; simp [undirectedArc, or_comm]⟩

def chosenAnchor {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) : Fin (k+1) :=
  H07Frontend.anchor (input edges).adjacent (by omega)

def selectorTarget {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) (anchor : Fin (k+1)) :
    HamiltonianEncoding.Instance :=
  let arcs := emitFromSource anchor edges
  ⟨TargetOrder (pairTable anchor edges).length k, true, fun u v => decide ((u,v) ∈ arcs)⟩

private theorem selector_large {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (anchor : Fin (k+1)) (room : 2 ≤ k) : 3 ≤ (selectorTarget edges anchor).n := by
  change 3 ≤ TargetOrder (pairTable anchor edges).length k
  unfold TargetOrder
  omega

def targetWitnesses {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) (anchor : Fin (k+1))
    (room : 2 ≤ k) : WitnessEquiv (TargetSolutions (selectorTarget edges anchor))
      (RootedTarget (pairAt anchor edges) (exteriorArcs anchor edges)
        (selector_large edges anchor room)) := by
  let g := selectorTarget edges anchor
  have enough : 2 ≤ g.n := Nat.le_trans (by decide) (selector_large edges anchor room)
  let canonical := (HamiltonianEncoding.sourceWitnesses g
    (by change 2 ≤ g.n; exact enough)).trans (directedWitnesses enough g.adjacent)
  have root : label (.connector (0 : Fin ((pairTable anchor edges).length+1))) =
      zero (TargetOrder (pairTable anchor edges).length k) enough := by
    apply Fin.ext
    simp [label, zero]
  let literalRoot : WitnessEquiv (RootedCycles enough g.adjacent)
      (RootedTarget (pairAt anchor edges) (exteriorArcs anchor edges)
        (selector_large edges anchor room)) :=
    { encode := fun w => ⟨w.val, w.property.2, by rw [root]; exact w.property.1⟩
      decode := fun w => ⟨w.val, w.property.2.trans root, w.property.1⟩
      decode_encode := fun _ => rfl
      encode_decode := fun _ => rfl }
  exact canonical.trans literalRoot

noncomputable def selectorWitnesses {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (anchor : Fin (k+1)) (room : 2 ≤ k) :
    WitnessEquiv (SourceSolutions (input edges)) (TargetSolutions (selectorTarget edges anchor)) :=
  let large : 3 ≤ (input edges).n := by change 3 ≤ k+1; omega
  let canonical := BidirectedHamiltonian.sourceWitnesses (input edges) large
  let atAnchor := CycleRooting.canonicalAtWitnesses large (input edges).adjacent (input edges).symmetric anchor
  ((canonical.trans atAnchor).trans (rosterWitnesses anchor edges room)).trans
    (targetWitnesses edges anchor room).symm

private def smallOutput {n : Nat} (edges : List (Fin n × Fin n)) (small : ¬3 ≤ n) :
    H07Frontend.Output (input edges) :=
  H07Frontend.emptyOutput (input edges)
    (HamiltonianEncoding.small_source (SymmetricGraphs.graph (input edges))
      (by change ¬3 ≤ n; exact small))

private def selectorOrEmpty : (n : Nat) → List (Fin n × Fin n) → HamiltonianEncoding.Instance
  | 0, _ => H07Frontend.emptyTarget
  | k+1, edges =>
    if 2 ≤ k then selectorTarget edges (chosenAnchor edges) else H07Frontend.emptyTarget

def target {n : Nat} (edges : List (Fin n × Fin n)) : HamiltonianEncoding.Instance :=
  match H07Frontend.compile (input edges) with
  | some low => low.target
  | none => selectorOrEmpty n edges

private noncomputable def selectorOrEmptyWitnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions (input edges)) (TargetSolutions (selectorOrEmpty n edges)) := by
  cases n with
  | zero => exact (smallOutput edges (by decide)).witnesses
  | succ k =>
    by_cases room : 2 ≤ k
    · simp only [selectorOrEmpty, ite_eq_left room]
      exact selectorWitnesses edges (chosenAnchor edges) room
    · simp only [selectorOrEmpty, ite_eq_right room]
      exact (smallOutput edges (by omega)).witnesses

/-- Every branch has ordinary public witness inverses, including empty instances. -/
noncomputable def witnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions (input edges)) (TargetSolutions (target edges)) := by
  unfold target
  split
  · next low _ => exact low.witnesses
  · next _ => exact selectorOrEmptyWitnesses edges

theorem target_of_low {n : Nat} (edges : List (Fin n × Fin n)) (low : H07Frontend.Output (input edges))
    (handled : H07Frontend.compile (input edges) = some low) : target edges = low.target := by
  simp only [target, handled]

theorem target_of_selector {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (delegated : H07Frontend.compile (input edges) = none) :
    target edges = selectorTarget edges (chosenAnchor edges) := by
  simp only [target, delegated, selectorOrEmpty, ite_eq_left room]

theorem exact_count {n : Nat} (edges : List (Fin n × Fin n))
    [BEq (SourceSolutions (input edges))] [LawfulBEq (SourceSolutions (input edges))]
    [BEq (TargetSolutions (target edges))] [LawfulBEq (TargetSolutions (target edges))]
    (source : Enumeration (SourceSolutions (input edges)))
    (destination : Enumeration (TargetSolutions (target edges))) :
    source.values.length = destination.values.length :=
  witness_count_eq (witnesses edges) source destination

end NPFormal.H07Complete
