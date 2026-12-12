import SupportedArcs

namespace NPFormal.PairLocalBidirection

open PermutationMatrix HamiltonianMatrix TraversalSymmetry SupportedArcs

def completeAdj (n : Nat) : Adj n := fun u v => u != v

private def swapMap {A : Type} [DecidableEq A] (a b x : A) : A :=
  if x = a then b else if x = b then a else x

private theorem swap_twice {A : Type} [DecidableEq A] (a b x : A) :
    swapMap a b (swapMap a b x) = x := by
  by_cases same : a = b
  · subst b
    by_cases hit : x = a <;> simp [swapMap, hit]
  · by_cases left : x = a
    · simp [swapMap, left, Ne.symm same]
    · by_cases right : x = b <;> simp [swapMap, left, right]

private def swap {A : Type} [DecidableEq A] (a b : A) : WitnessEquiv A A :=
  ⟨swapMap a b, swapMap a b, swap_twice a b, swap_twice a b⟩

private def placePair {n : Nat} (x y u v : Fin n) (xy : x ≠ y) (uv : u ≠ v) :
    {p : Permutation n // p.val x = u ∧ p.val y = v} := by
  let first := swap x u
  have atX : first.encode x = u := by simp [first, swap, swapMap]
  let c := first.encode y
  have cu : c ≠ u := by
    intro same
    exact xy (first.encode_injective (atX.trans same.symm))
  let second := swap c v
  have fixes : second.encode u = u := by simp [second, swap, swapMap, Ne.symm cu, uv]
  let e := first.trans second
  refine ⟨⟨e.encode, (fun _ _ h => e.encode_injective h), (fun v => ⟨e.decode v, e.encode_decode v⟩)⟩,
    ?_, ?_⟩
  · change second.encode (first.encode x) = u
    rw [atX, fixes]
  · change second.encode c = v
    simp [second, swap, swapMap]

theorem complete_support {n : Nat} (large : 2 ≤ n) (u v : Fin n) (different : u ≠ v)
    (ordinary : Enumeration (RootedCycles large (completeAdj n))) :
    support ordinary u v = true := by
  let x := HamiltonianMatrix.zero n large
  let probe := placePair x (next x) u v (Ne.symm (next_ne large x)) different
  let p := probe.val
  have travel : Traversal (completeAdj n) p.val := by
    intro i
    apply bne_iff_ne.mpr
    intro same
    exact next_ne large i (p.property.1 _ _ same.symm)
  let shift := rootPosition large p
  let rooted := rotate p shift
  let i := x + (-shift)
  have original : i + shift = x := (CyclicPositions.shift shift).encode_decode x
  have successor : next i + shift = next x := by
    rw [← CyclicPositions.next_shift large, original]
  apply (support_iff ordinary u v).mpr
  refine ⟨⟨rooted, rotated_root large p, rotate_traversal large _ p travel shift⟩, i, ?_, ?_⟩
  · change p.val (i + shift) = u
    rw [original]
    exact probe.property.1
  · change p.val (next i + shift) = v
    rw [successor]
    exact probe.property.2

/-- Each output arc depends only on the source adjacency at those ordered endpoints. -/
def PairLocal {n : Nat} (f : Adj n → Adj n) : Prop :=
  ∀ a b u v, a u v = b u v → f a u v = f b u v

theorem forced_off_diagonal {n : Nat} (large : 2 ≤ n) (f : Adj n → Adj n) (localRule : PairLocal f)
    (ordinary : Enumeration (RootedCycles large (completeAdj n)))
    (candidate : Enumeration (RootedCycles large (f (completeAdj n))))
    (withinComplete : Subgraph (f (completeAdj n)) (completeAdj n))
    (completeCount : candidate.values.length = ordinary.values.length)
    (a : Adj n) (within : Subgraph (f a) a) (u v : Fin n) (different : u ≠ v) :
    f a u v = a u v := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨within _ _, ?_⟩
  intro real
  have keeps := same_count_forces_support ordinary candidate withinComplete completeCount
    u v (complete_support large u v different ordinary)
  have complete : completeAdj n u v = true := bne_iff_ne.mpr different
  exact (localRule a (completeAdj n) u v (real.trans complete.symm)).trans keeps

theorem pair_local_minimum {n : Nat} (large : 2 ≤ n) (f : Adj n → Adj n) (localRule : PairLocal f)
    (ordinary : Enumeration (RootedCycles large (completeAdj n)))
    (candidate : Enumeration (RootedCycles large (f (completeAdj n))))
    (withinComplete : Subgraph (f (completeAdj n)) (completeAdj n))
    (completeCount : candidate.values.length = ordinary.values.length)
    (a : Adj n) (within : Subgraph (f a) a) :
    HamiltonianBounds.arcs (f a) = HamiltonianBounds.arcs a := by
  have predicates (u v : Fin n) : ((u != v) && f a u v) = ((u != v) && a u v) := by
    by_cases distinct : u = v
    · simp [distinct]
    · rw [forced_off_diagonal large f localRule ordinary candidate withinComplete completeCount a within u v distinct]
  simp only [HamiltonianBounds.arcs, predicates]

end NPFormal.PairLocalBidirection
