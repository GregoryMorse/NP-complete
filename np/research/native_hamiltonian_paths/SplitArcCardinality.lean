import SplitArcTape
import NPFormal.FiniteGraphCounts

set_option autoImplicit false

namespace NPFormal.SplitArcCardinality

open FiniteGraphCounts

def listed {n : Nat} (a : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (arcEnumeration a).values.map (fun p : Arc a => p.val)

theorem listed_length {n : Nat} (a : Fin n → Fin n → Bool) :
    (listed a).length = (HamiltonianBounds.arcs a).length := by
  rw [listed,List.length_map,arcEnumeration_length]

theorem listed_nodup {n : Nat} (a : Fin n → Fin n → Bool) : (listed a).Nodup :=
  (arcEnumeration a).nodup.map _ (fun _ _ separate equal => separate (Subtype.ext equal))

theorem listed_membership {n : Nat} (a : Fin n → Fin n → Bool) (e : Fin n × Fin n) :
    e ∈ listed a ↔ e.1 ≠ e.2 ∧ a e.1 e.2 = true := by
  constructor
  · intro found
    obtain ⟨entry,_,rfl⟩ := List.mem_map.mp found
    exact entry.property
  · intro valid
    exact List.mem_map.mpr ⟨⟨e,valid⟩,(arcEnumeration a).complete _,rfl⟩

theorem listed_adjacent {n : Nat} (a : Fin n → Fin n → Bool)
    (loopless : ∀ u, a u u = false) : SplitArcTape.edgeAdj (listed a) = a := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    exact ((listed_membership a (u,v)).mp (of_decide_eq_true edge)).2
  · intro edge
    have separate : u ≠ v := by
      intro equal
      subst v
      rw [loopless u] at edge
      contradiction
    exact decide_eq_true ((listed_membership a (u,v)).mpr ⟨separate,edge⟩)

theorem tape_length {n : Nat} (es : List (Fin n × Fin n)) (unique : es.Nodup)
    (loopless : ∀ e ∈ es, e.1 ≠ e.2) :
    (HamiltonianBounds.arcs (SplitArcTape.edgeAdj es)).length = es.length := by
  let a := SplitArcTape.edgeAdj es
  have forward : listed a ⊆ es := by
    intro e member
    exact of_decide_eq_true ((listed_membership a e).mp member).2
  have backward : es ⊆ listed a := by
    intro e present
    exact (listed_membership a e).mpr ⟨loopless e present,decide_eq_true present⟩
  have count := Nat.le_antisymm ((listed_nodup a).length_le_of_subset forward)
    (unique.length_le_of_subset backward)
  rwa [listed_length] at count

theorem preserved (g : DirectedSplit.Instance) (live : 2 ≤ g.n)
    (loopless : ∀ u, g.adjacent u u = false) :
    (HamiltonianBounds.arcs (DirectedCyclePaths.graph g).adjacent).length =
      (HamiltonianBounds.arcs g.adjacent).length := by
  let es := listed g.adjacent
  have original : (⟨g.n,SplitArcTape.edgeAdj es⟩ : DirectedSplit.Instance) = g := by
    cases g with
    | mk n a =>
      change (⟨n,SplitArcTape.edgeAdj (listed a)⟩ : DirectedSplit.Instance) = ⟨n,a⟩
      rw [listed_adjacent a loopless]
  have esLoopless : ∀ e ∈ es, e.1 ≠ e.2 := fun e present => ((listed_membership _ e).mp present).1
  have redirected := SplitArcTape.graph_from_tape live es
  rw [original] at redirected
  rw [redirected]
  change (HamiltonianBounds.arcs (SplitArcTape.edgeAdj (SplitArcTape.tape live es))).length = _
  rw [tape_length _ (SplitArcTape.tape_nodup live es (listed_nodup _))
      (SplitArcTape.tape_loopless live es esLoopless),SplitArcTape.tape_length]
  exact listed_length _

end NPFormal.SplitArcCardinality
