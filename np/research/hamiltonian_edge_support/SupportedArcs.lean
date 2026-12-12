import NPFormal.BidirectedHamiltonian
import FiniteCardinality

/- Minimal same-label subgraphs that preserve the directed traversal count. -/
namespace NPFormal.SupportedArcs

open PermutationMatrix HamiltonianMatrix TraversalSymmetry

abbrev Adj (n : Nat) := Fin n → Fin n → Bool

def Subgraph {n : Nat} (a b : Adj n) : Prop := ∀ u v, a u v = true → b u v = true

def traverses {n : Nat} (p : Permutation n) (u v : Fin n) : Bool :=
  (List.finRange n).any (fun i => (p.val i == u) && (p.val (next i) == v))

theorem traverses_iff {n : Nat} (p : Permutation n) (u v : Fin n) :
    traverses p u v = true ↔ ∃ i, p.val i = u ∧ p.val (next i) = v := by
  simp [traverses, List.any_eq_true, Bool.and_eq_true]

def support {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) : Adj n :=
  fun u v => inventory.values.any (fun w => traverses w.val u v)

theorem support_iff {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) (u v : Fin n) :
    support inventory u v = true ↔
      ∃ (w : RootedCycles large a) (i : Fin n), w.val.val i = u ∧ w.val.val (next i) = v := by
  constructor
  · intro yes
    obtain ⟨w, _, used⟩ := List.any_eq_true.mp yes
    obtain ⟨i, left, right⟩ := (traverses_iff w.val u v).mp used
    exact ⟨w, i, left, right⟩
  · rintro ⟨w, i, left, right⟩
    exact List.any_eq_true.mpr ⟨w, inventory.complete w,
      (traverses_iff w.val u v).mpr ⟨i, left, right⟩⟩

theorem support_subgraph {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) : Subgraph (support inventory) a := by
  intro u v yes
  obtain ⟨w, i, rfl, rfl⟩ := (support_iff inventory u v).mp yes
  exact w.property.2 i

theorem support_loopless {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) (u : Fin n) :
    support inventory u u = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨w, i, left, right⟩ := (support_iff inventory u u).mp yes
  exact next_ne large i (w.val.property.1 _ _ (right.trans left.symm))

def includeCycle {n : Nat} {large : 2 ≤ n} {a b : Adj n}
    (within : Subgraph a b) (w : RootedCycles large a) : RootedCycles large b :=
  ⟨w.val, w.property.1, fun i => within _ _ (w.property.2 i)⟩

theorem include_injective {n : Nat} {large : 2 ≤ n} {a b : Adj n}
    (within : Subgraph a b) : ∀ ⦃x y : RootedCycles large a⦄,
      includeCycle within x = includeCycle within y → x = y := by
  intro x y same
  exact Subtype.ext (congrArg (fun t : RootedCycles large b => t.val) same)

def supportCodec {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) :
    WitnessEquiv (RootedCycles large a) (RootedCycles large (support inventory)) where
  encode w := ⟨w.val, w.property.1, fun i => (support_iff inventory _ _).mpr ⟨w, i, rfl, rfl⟩⟩
  decode := includeCycle (support_subgraph inventory)
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem retained_arc_count {n : Nat} {a b : Adj n} (within : Subgraph a b) :
    (HamiltonianBounds.arcs a).length ≤ (HamiltonianBounds.arcs b).length := by
  rw [← FiniteGraphCounts.arcEnumeration_length, ← FiniteGraphCounts.arcEnumeration_length]
  let embed := fun arc : FiniteGraphCounts.Arc a =>
    (⟨arc.val, arc.property.1, within _ _ arc.property.2⟩ : FiniteGraphCounts.Arc b)
  exact FiniteCardinality.length_le_of_injective embed
    (by
      intro x y same
      exact Subtype.ext (congrArg (fun t : FiniteGraphCounts.Arc b => t.val) same)) _ _

theorem same_count_forces_support {n : Nat} {large : 2 ≤ n} {a b : Adj n}
    (ordinary : Enumeration (RootedCycles large a))
    (candidate : Enumeration (RootedCycles large b))
    (within : Subgraph b a) (same : candidate.values.length = ordinary.values.length) :
    Subgraph (support ordinary) b := by
  intro u v seen
  obtain ⟨w, i, rfl, rfl⟩ := (support_iff ordinary u v).mp seen
  obtain ⟨copy, fit⟩ := FiniteCardinality.onto_of_injective_of_count (includeCycle within)
    (include_injective within) candidate ordinary (Nat.le_of_eq same.symm) w
  have word : copy.val = w.val := congrArg (fun t : RootedCycles large a => t.val) fit
  simpa only [word] using copy.property.2 i

theorem support_minimum {n : Nat} {large : 2 ≤ n} {a b : Adj n}
    (ordinary : Enumeration (RootedCycles large a))
    (candidate : Enumeration (RootedCycles large b))
    (within : Subgraph b a) (same : candidate.values.length = ordinary.values.length) :
    (HamiltonianBounds.arcs (support ordinary)).length ≤ (HamiltonianBounds.arcs b).length :=
  retained_arc_count (same_count_forces_support ordinary candidate within same)

theorem support_iff_same_cycles {n : Nat} {large : 2 ≤ n} {a b : Adj n}
    (ordinary : Enumeration (RootedCycles large a)) (within : Subgraph b a) :
    Subgraph (support ordinary) b ↔
      ∀ p : Permutation n, Rooted large p.val →
        (Traversal a p.val ↔ Traversal b p.val) := by
  constructor
  · intro keeps p root
    exact ⟨fun valid i => keeps _ _ (support_iff ordinary _ _ |>.mpr
      ⟨⟨p, root, valid⟩, i, rfl, rfl⟩), fun valid i => within _ _ (valid i)⟩
  · intro same u v used
    obtain ⟨w, i, rfl, rfl⟩ := (support_iff ordinary u v).mp used
    exact ((same w.val w.property.1).mp w.property.2) i

theorem factor_two_count (g : SymmetricGraphs.Instance) (large : 3 ≤ g.n)
    (source : Enumeration (Solutions BidirectedHamiltonian.problem g))
    (ordinary : Enumeration (RootedCycles (show 2 ≤ g.n by omega) g.adjacent)) :
    ordinary.values.length = 2 * source.values.length := by
  classical
  let Tag := Solutions BidirectedHamiltonian.problem g × Fin 2
  letI : BEq Tag := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq Tag := {eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _}
  let codec := (reversalTags large g.adjacent g.symmetric).trans
    ((BidirectedHamiltonian.sourceWitnesses g large).symm.product (WitnessEquiv.refl (Fin 2)))
  have count := witness_count_eq codec ordinary (source.product (finEnumeration 2))
  rw [Enumeration.product_length] at count
  simpa [finEnumeration, Nat.mul_comm] using count

theorem support_symmetric {n : Nat} (large : 3 ≤ n) {a : Adj n}
    (symmetric : ∀ u v, a u v = a v u)
    (ordinary : Enumeration (RootedCycles (show 2 ≤ n by omega) a)) :
    ∀ u v, support ordinary u v = support ordinary v u := by
  have reversing (u v : Fin n) (used : support ordinary u v = true) : support ordinary v u = true := by
    obtain ⟨w, i, left, right⟩ := (support_iff ordinary u v).mp used
    let rev := flip large a symmetric w
    apply (support_iff ordinary v u).mpr
    refine ⟨rev, -(next i), ?_, ?_⟩
    · change w.val.val (-(-(next i))) = v
      rw [CyclicPositions.neg_neg]
      exact right
    · change w.val.val (-(next (-(next i)))) = u
      rw [CyclicPositions.next_opposite_next (by omega), CyclicPositions.neg_neg]
      exact left
  exact fun u v => Bool.eq_iff_iff.mpr ⟨reversing u v, reversing v u⟩

theorem h04d_strict_factor (g : SymmetricGraphs.Instance) (large : 3 ≤ g.n)
    (source : Enumeration (Solutions BidirectedHamiltonian.problem g))
    (ordinary : Enumeration (RootedCycles (show 2 ≤ g.n by omega) g.adjacent))
    (b : Adj g.n) (candidate : Enumeration (RootedCycles (show 2 ≤ g.n by omega) b))
    (within : Subgraph b g.adjacent) (positive : 0 < source.values.length)
    (q : Nat) (strict : 1 < q) (factor : candidate.values.length = source.values.length * q) :
    q = 2 ∧ Subgraph (support ordinary) b := by
  have subcount := FiniteCardinality.length_le_of_injective (includeCycle within)
    (include_injective within) candidate ordinary
  have full := factor_two_count g large source ordinary
  have upper : q * source.values.length ≤ 2 * source.values.length := by
    rw [Nat.mul_comm q, ← factor, ← full]
    exact subcount
  have atMost : q ≤ 2 := by
    by_cases largeQ : 2 < q
    · have impossible := Nat.mul_lt_mul_of_pos_right largeQ positive
      omega
    · omega
  have eq : q = 2 := by omega
  have same : candidate.values.length = ordinary.values.length := by
    rw [factor, eq, full, Nat.mul_comm]
  exact ⟨eq, same_count_forces_support ordinary candidate within same⟩

theorem h04d_arc_minimum (g : SymmetricGraphs.Instance) (large : 3 ≤ g.n)
    (source : Enumeration (Solutions BidirectedHamiltonian.problem g))
    (ordinary : Enumeration (RootedCycles (show 2 ≤ g.n by omega) g.adjacent))
    (b : Adj g.n) (candidate : Enumeration (RootedCycles (show 2 ≤ g.n by omega) b))
    (within : Subgraph b g.adjacent) (factor : candidate.values.length = 2 * source.values.length)
    (covered : ∀ u v, u ≠ v → g.adjacent u v = true → support ordinary u v = true) :
    (HamiltonianBounds.arcs (BidirectedHamiltonian.targetGraph g).adjacent).length ≤
      (HamiltonianBounds.arcs b).length := by
  have forced := same_count_forces_support ordinary candidate within (factor.trans
    (factor_two_count g large source ordinary).symm)
  have cut : Subgraph (fun u v => (u != v) && g.adjacent u v) b := by
    intro u v yes
    simp only [Bool.and_eq_true, bne_iff_ne] at yes
    exact forced _ _ (covered _ _ yes.1 yes.2)
  have same : BidirectedHamiltonian.targetGraph g = (⟨g.n, true, g.adjacent⟩ : HamiltonianEncoding.Instance) := by
    simp only [BidirectedHamiltonian.targetGraph, ite_eq_left large]
  rw [same]
  have ignoreLoops : HamiltonianBounds.arcs (fun u v => (u != v) && g.adjacent u v) =
      HamiltonianBounds.arcs g.adjacent := by
    have predicate (u v : Fin g.n) : ((u != v) && ((u != v) && g.adjacent u v)) =
        ((u != v) && g.adjacent u v) := by
      cases (u != v) <;> rfl
    simp only [HamiltonianBounds.arcs, predicate]
  simpa only [ignoreLoops] using retained_arc_count cut

end NPFormal.SupportedArcs
