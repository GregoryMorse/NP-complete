import HamiltonianRing
import PairLocalBidirection
import IntersectingArcs

namespace NPFormal.PairLocalDecision

open PermutationMatrix HamiltonianMatrix TraversalSymmetry SupportedArcs PairLocalBidirection

/-- A fixed arc mask acts independently on each source adjacency bit. -/
def masked {n : Nat} (mask a : Adj n) : Adj n :=
  fun u v => a u v && mask u v

theorem mask_traversal {n : Nat} (mask a : Adj n) (p : Permutation n) :
    Traversal (masked mask a) p.val ↔ Traversal a p.val ∧ Traversal mask p.val := by
  constructor
  · intro h
    exact ⟨fun i => (Bool.and_eq_true_iff.mp (h i)).1, fun i => (Bool.and_eq_true_iff.mp (h i)).2⟩
  · intro h i
    exact Bool.and_eq_true_iff.mpr ⟨h.1 i, h.2 i⟩

theorem compiler_is_mask {n : Nat} (f : Adj n → Adj n) (localRule : PairLocal f)
    (a : Adj n) (simple : ∀ u, a u u = false) (within : Subgraph (f a) a) :
    f a = masked (f (completeAdj n)) a := by
  funext u v
  cases h : a u v
  · have off : f a u v = false := Bool.eq_false_iff.mpr (fun active => by
      have impossible := within _ _ active
      rw [h] at impossible
      cases impossible)
    simp [masked, h, off]
  · have distinct : u ≠ v := by
      intro same
      subst v
      rw [simple] at h
      cases h
    have both : a u v = completeAdj n u v := h.trans (bne_iff_ne.mpr distinct).symm
    simpa only [masked, h, Bool.true_and] using localRule a _ u v both

def Correct {n : Nat} (large : 3 ≤ n) (mask : Adj n) : Prop :=
  ∀ a : Adj n, (∀ u v, a u v = a v u) → (∀ u, a u u = false) →
    (Nonempty (CanonicalCycles large a) ↔
      Nonempty (RootedCycles (show 2 ≤ n by omega) (masked mask a)))

def Orients {n : Nat} (mask : Adj n) : Prop :=
  ∀ p : Permutation n, Traversal mask p.val ∨ Traversal mask (reverse p).val

theorem correct_iff_orients {n : Nat} (large : 3 ≤ n) (mask : Adj n) :
    Correct large mask ↔ Orients mask := by
  have short : 2 ≤ n := by omega
  constructor
  · intro correct p
    let a := HamiltonianRing.adjacent p
    let root := HamiltonianRing.rooted short p
    have walk : Traversal a root.val :=
      (HamiltonianRing.rooted_acceptance short a p).1.mpr (HamiltonianRing.walks p)
    let ordinary : RootedCycles short a := ⟨root, HamiltonianRing.rooted_root short p, walk⟩
    let canonical := (reversalTags large a (HamiltonianRing.symmetric p)).encode ordinary
    obtain ⟨q⟩ := (correct a (HamiltonianRing.symmetric p) (HamiltonianRing.loopless short p)).mp
      ⟨canonical.1⟩
    obtain ⟨ring, masks⟩ := (mask_traversal mask a q.val).mp q.property.2
    rcases HamiltonianRing.rooted_orientations large p q.val q.property.1 ring with same | same
    · exact Or.inl ((HamiltonianRing.rooted_acceptance short mask p).1.mp (same ▸ masks))
    · exact Or.inr ((HamiltonianRing.rooted_acceptance short mask p).2.mp (same ▸ masks))
  · intro orients a symmetric simple
    constructor
    · rintro ⟨c⟩
      rcases orients c.val.val with forward | backward
      · exact ⟨⟨c.val.val, c.val.property.1,
          (mask_traversal mask a _).mpr ⟨c.val.property.2, forward⟩⟩⟩
      · exact ⟨⟨reverse c.val.val, reverse_rooted short c.val.val c.val.property.1,
          (mask_traversal mask a _).mpr
            ⟨reverse_traversal short a symmetric c.val.val c.val.property.2, backward⟩⟩⟩
    · rintro ⟨q⟩
      let p : RootedCycles short a := ⟨q.val, q.property.1, ((mask_traversal mask a q.val).mp q.property.2).1⟩
      exact ⟨((reversalTags large a symmetric).encode p).1⟩

def CoversPairs {n : Nat} (mask : Adj n) : Prop :=
  ∀ u v, u ≠ v → mask u v = true ∨ mask v u = true

def Single {n : Nat} (mask : Adj n) (u v : Fin n) : Prop :=
  u ≠ v ∧ mask u v = true ∧ mask v u = false

private theorem covers_of_orients {n : Nat} (large : 3 ≤ n) {mask : Adj n}
    (guarantee : Orients mask) : CoversPairs mask := by
  intro u v distinct
  have unique : ([u, v] : List (Fin n)).Nodup := by simp [distinct]
  let p := HamiltonianPrefix.order [u, v] unique
  obtain ⟨i, left, right⟩ := HamiltonianPrefix.order_consecutive [u, v] unique 0 (by simp)
  change p.val i = u at left
  change p.val (next i) = v at right
  rcases guarantee p with forward | backward
  · exact Or.inl (by simpa only [left, right] using forward i)
  · have edge := ((HamiltonianRing.reverse_iff (by omega) mask p).mp backward) i
    exact Or.inr (by simpa only [left, right] using edge)

private theorem conflict {n : Nat} (large : 3 ≤ n) {mask : Adj n}
    (guarantee : Orients mask) (p : Permutation n) (i j : Fin n)
    (forwardMissing : mask (p.val i) (p.val (next i)) = false)
    (reverseMissing : mask (p.val (next j)) (p.val j) = false) : False := by
  rcases guarantee p with forward | backward
  · have hit := forward i
    rw [forwardMissing] at hit
    cases hit
  · have hit := (HamiltonianRing.reverse_iff (by omega) mask p).mp backward j
    change mask (p.val (next j)) (p.val j) = true at hit
    rw [reverseMissing] at hit
    cases hit

private theorem outgoing_unique {n : Nat} (large : 3 ≤ n) {mask : Adj n}
    (guarantee : Orients mask) (u v w : Fin n) (first : Single mask u v) (second : Single mask u w) :
    v = w := by
  by_cases same : v = w
  · exact same
  have unique : ([v, u, w] : List (Fin n)).Nodup :=
    by simp [Ne.symm first.1, second.1, same]
  let p := HamiltonianPrefix.order [v,u,w] unique
  obtain ⟨i, hf, ht⟩ := HamiltonianPrefix.order_consecutive [v,u,w] unique 0 (by simp)
  obtain ⟨j, bf, bt⟩ := HamiltonianPrefix.order_consecutive [v,u,w] unique 1 (by simp)
  change p.val i = v at hf
  change p.val (next i) = u at ht
  change p.val j = u at bf
  change p.val (next j) = w at bt
  exact (conflict large guarantee p i j
    (by simpa only [hf, ht] using first.2.2)
    (by simpa only [bf, bt] using second.2.2)).elim

private theorem incoming_unique {n : Nat} (large : 3 ≤ n) {mask : Adj n}
    (guarantee : Orients mask) (u v w : Fin n) (first : Single mask v u) (second : Single mask w u) :
    v = w := by
  by_cases same : v = w
  · exact same
  have unique : ([v, u, w] : List (Fin n)).Nodup :=
    by simp [first.1, Ne.symm second.1, same]
  let p := HamiltonianPrefix.order [v,u,w] unique
  obtain ⟨i, hf, ht⟩ := HamiltonianPrefix.order_consecutive [v,u,w] unique 0 (by simp)
  obtain ⟨j, bf, bt⟩ := HamiltonianPrefix.order_consecutive [v,u,w] unique 1 (by simp)
  change p.val i = v at hf
  change p.val (next i) = u at ht
  change p.val j = u at bf
  change p.val (next j) = w at bt
  exact (conflict large guarantee p j i
    (by simpa only [bf, bt] using second.2.2)
    (by simpa only [hf, ht] using first.2.2)).elim

private theorem singles_intersect {n : Nat} (large : 3 ≤ n) {mask : Adj n}
    (guarantee : Orients mask) (a b u v : Fin n) (first : Single mask a b) (second : Single mask u v) :
    a = u ∨ a = v ∨ b = u ∨ b = v := by
  by_cases au : a = u
  · exact Or.inl au
  by_cases av : a = v
  · exact Or.inr (Or.inl av)
  by_cases bu : b = u
  · exact Or.inr (Or.inr (Or.inl bu))
  by_cases bv : b = v
  · exact Or.inr (Or.inr (Or.inr bv))
  have unique : ([a,b,v,u] : List (Fin n)).Nodup :=
    by simp [first.1, Ne.symm second.1, au, av, bu, bv]
  let p := HamiltonianPrefix.order [a,b,v,u] unique
  obtain ⟨i, hf, ht⟩ := HamiltonianPrefix.order_consecutive [a,b,v,u] unique 0 (by simp)
  obtain ⟨j, bf, bt⟩ := HamiltonianPrefix.order_consecutive [a,b,v,u] unique 2 (by simp)
  change p.val i = a at hf
  change p.val (next i) = b at ht
  change p.val j = v at bf
  change p.val (next j) = u at bt
  exact (conflict large guarantee p j i
    (by simpa only [bf, bt] using second.2.2)
    (by simpa only [hf, ht] using first.2.2)).elim

def system {n : Nat} (large : 3 ≤ n) (mask : Adj n) (guarantee : Orients mask) :
    IntersectingArcs.System (Fin n) where
  arc := Single mask
  loopless _ s := s.1 rfl
  noReverse _ _ s t := Bool.noConfusion (s.2.2.symm.trans t.2.1)
  outgoing := outgoing_unique large guarantee
  incoming := incoming_unique large guarantee
  intersects := singles_intersect large guarantee

theorem orients_of_system {n : Nat} (large : 3 ≤ n) (mask : Adj n) (covered : CoversPairs mask)
    (s : IntersectingArcs.System (Fin n)) (arcs : ∀ u v, s.arc u v ↔ Single mask u v) :
    Orients mask := by
  classical
  intro p
  let v := p.val
  have short : 2 ≤ n := by omega
  have distinct (i : Fin n) : v i ≠ v (next i) := fun h =>
    next_ne short i (p.property.1 _ _ h).symm
  by_cases forward : Traversal mask p.val
  · exact Or.inl forward
  have miss : ∃ i, mask (v i) (v (next i)) = false := by
    apply Classical.byContradiction
    intro all
    apply forward
    intro i
    cases eq : mask (v i) (v (next i))
    · exact (all ⟨i, eq⟩).elim
    · rfl
  obtain ⟨i, missed⟩ := miss
  have admitted : mask (v (next i)) (v i) = true := by
    rcases covered _ _ (distinct i) with yes | yes
    · rw [missed] at yes
      cases yes
    · exact yes
  have inc := (arcs _ _).mpr ⟨(distinct i).symm, admitted, missed⟩
  apply Or.inr
  apply (HamiltonianRing.reverse_iff short mask p).mpr
  intro j
  change mask (v (next j)) (v j) = true
  have whenNotFalse : (mask (v (next j)) (v j) = false → False) →
      mask (v (next j)) (v j) = true := by cases (mask (v (next j)) (v j)) <;> simp
  apply whenNotFalse
  intro absent
  have admitted2 : mask (v j) (v (next j)) = true := by
    rcases covered _ _ (distinct j) with yes | yes
    · exact yes
    · rw [absent] at yes
      cases yes
  have out := (arcs _ _).mpr ⟨distinct j, admitted2, absent⟩
  have twoCycle (xy : v (next i) = v j) (yx : v i = v (next j)) : False := by
    have step := p.property.1 _ _ xy
    exact TraversalNeighbors.next_next_ne large i
      ((congrArg next step).trans (p.property.1 _ _ yx).symm)
  rcases s.intersects _ _ _ _ inc out with equal | equal | equal | equal
  · have back : v i = v (next j) := s.outgoing _ _ _ inc (equal.symm ▸ out)
    exact twoCycle equal back
  · have same := p.property.1 _ _ equal
    have indices : i = j := by
      simpa only [TraversalNeighbors.previous_next short] using
        congrArg TraversalNeighbors.previous same
    subst j
    exact s.noReverse _ _ inc out
  · have indices := p.property.1 _ _ equal
    subst j
    exact s.noReverse _ _ inc out
  · have ahead : v (next i) = v j := s.incoming _ _ _ inc (equal.symm ▸ out)
    exact twoCycle ahead equal

theorem correct_geometry {n : Nat} (large : 3 ≤ n) (mask : Adj n) :
    Correct large mask ↔ CoversPairs mask ∧
      ∃ s : IntersectingArcs.System (Fin n), ∀ u v, s.arc u v ↔ Single mask u v := by
  rw [correct_iff_orients]
  constructor
  · intro correct
    exact ⟨covers_of_orients large correct, system large mask correct, fun _ _ => Iff.rfl⟩
  · rintro ⟨coverage, s, arcs⟩
    exact orients_of_system large mask coverage s arcs

theorem correct_shapes {n : Nat} (large : 3 ≤ n) (mask : Adj n) (correct : Correct large mask) :
    ∃ shape : IntersectingArcs.Shape (Fin n), ∀ u v, Single mask u v ↔ shape.arc u v := by
  let s := system large mask ((correct_iff_orients large mask).mp correct)
  exact IntersectingArcs.classify s

end NPFormal.PairLocalDecision
