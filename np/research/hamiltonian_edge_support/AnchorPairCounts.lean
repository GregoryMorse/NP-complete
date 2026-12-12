import AnchorPairProbes
import DegreeThreeHamiltonian

namespace NPFormal.AnchorPairCounts

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry TraversalNeighbors AnchorPairContracts AnchorPairProbes

private noncomputable def phases {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (sym : ∀ u v, a u v = a v u) (forward : RootedCycles (show 2 ≤ n by omega) a)
    (covers : ∀ t, t = forward ∨ t = flip large a sym forward) :
    WitnessEquiv Bool (RootedCycles (show 2 ≤ n by omega) a) := by
  classical
  let backward := flip large a sym forward
  have different : backward ≠ forward := by
    intro same
    have once := congrArg Subtype.val same
    change reverse forward.val = forward.val at once
    have toggles := reverse_orientation large forward.val
    rw [once] at toggles
    by_cases test : Oriented (show 2 ≤ n by omega) forward.val.val
    · exact (toggles.mp test) test
    · exact test (toggles.mpr test)
  refine ⟨fun b => if b then backward else forward,
    fun w => if w = forward then false else true, ?_, ?_⟩
  · intro b
    cases b <;> simp [different]
  · intro w
    rcases covers w with same | rev
    · simp [same]
    · change w = backward at rev
      simp [rev, different]

def passes {A : Type} (m : Mask A) (x y : A) (b : Bool) : Bool :=
  if b then (m y).1 && (m x).2 else (m x).1 && (m y).2

theorem single_pair {n : Nat} (large : 3 ≤ n) (anchor : Fin n)
    (row : List (Fin n)) (off : anchor ∉ row) (m : Mask (Fin n))
    (x y : Fin n) (mx : x ∈ row) (my : y ∈ row) (diff : x ≠ y) :
    ∃ a : Adj n, (∀ u v, a u v = a v u) ∧ (∀ u, a u u = false) ∧
      (∀ u, u ∈ row ↔ a anchor u = true) ∧
      ∃ (source : Enumeration (CanonicalCycles large a))
        (target : Enumeration (RootedCycles (show 2 ≤ n by omega)
          (masked (AnchorPairSizes.permission anchor m) a))),
        source.values.length = 1 ∧ target.values.length = orientations m x y := by
  classical
  have short : 2 ≤ n := by omega
  have xa : x ≠ anchor := fun eq => off (eq ▸ mx)
  have ya : y ≠ anchor := fun eq => off (eq ▸ my)
  obtain ⟨p,i,atA,atX,atY⟩ := ring_for_pair large anchor x y xa ya diff
  let a := extend p anchor row
  let sym := symmetric p anchor row
  have preserves (w : Permutation n) : Traversal a w.val ↔ Traversal (HamiltonianRing.adjacent p) w.val :=
    same_tours large p w anchor x y i atA atX atY row off mx my diff
  let root : RootedCycles short a := ⟨HamiltonianRing.rooted short p, HamiltonianRing.rooted_root short p,
    (preserves _).mpr ((HamiltonianRing.rooted_acceptance short _ p).1.mpr (HamiltonianRing.walks p))⟩
  have only (w : RootedCycles short a) : w = root ∨ w = flip large a sym root := by
    rcases HamiltonianRing.rooted_orientations large p w.val w.property.1 ((preserves _).mp w.property.2)
      with same | rev
    · exact Or.inl (Subtype.ext same)
    · exact Or.inr (Subtype.ext rev)
  let normalize (w : CanonicalCycles large a) : CanonicalCycles large (HamiltonianRing.adjacent p) :=
    ⟨⟨w.val.val, w.val.property.1, (preserves _).mp w.val.property.2⟩, w.property⟩
  let canonical := ((reversalTags large a sym).encode root).1
  let source : Enumeration (CanonicalCycles large a) := ⟨[canonical], by simp, fun w => by
    have equal := PairLocalExact.canonicalRingUnique large p (normalize w) (normalize canonical)
    have same : w = canonical := Subtype.ext (Subtype.ext (congrArg (fun c => c.val.val) equal))
    simp [same]⟩
  let turn := phases large a sym root only
  let keep := AnchorPairSizes.permission anchor m
  have equivalent (b : Bool) : passes m x y b = true ↔ Traversal keep (turn.encode b).val.val := by
    cases b
    · change ((m x).1 && (m y).2) = true ↔ Traversal keep (HamiltonianRing.rooted short p).val
      rw [(HamiltonianRing.rooted_acceptance short keep p).1]
      unfold keep AnchorPairSizes.permission
      rw [AnchorArcMask.restriction short anchor _ _ p i atA, atX, atY]
      exact Bool.and_eq_true_iff
    · change ((m y).1 && (m x).2) = true ↔ Traversal keep (reverse (HamiltonianRing.rooted short p)).val
      rw [(HamiltonianRing.rooted_acceptance short keep p).2]
      unfold keep AnchorPairSizes.permission
      rw [AnchorArcMask.reverse_restriction short anchor _ _ p i atA, atX, atY]
      exact Bool.and_eq_true_iff
  let permitted := (turn.restrict _ _ equivalent).trans (PairLocalExact.maskedWitnesses short keep a)
  let words : Enumeration Bool := ⟨[false,true], by decide, fun b => by cases b <;> decide⟩
  let target := (FiniteModels.filterEnumeration words (passes m x y)).map permitted
  refine ⟨a, sym, loopless short p anchor row off, at_anchor short p anchor x y i atA atX atY row mx my,
      source, target, rfl, ?_⟩
  have size := FiniteModels.filterEnumeration_length words (passes m x y)
  dsimp [target, Enumeration.map]
  rw [List.length_map, size]
  simp only [words, List.filter_cons, List.filter_nil, passes, Bool.false_eq_true,
    ↓reduceIte, orientations]
  cases ((m x).1 && (m y).2) <;> cases ((m y).1 && (m x).2) <;> rfl

def CountCorrect {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (m : Mask (Fin n)) (law : Nat → Nat → Prop) : Prop :=
  ∀ (a : Adj n), (∀ u v, a u v = a v u) → (∀ u, a u u = false) →
    (∀ v, v ∈ row ↔ a anchor v = true) →
    ∀ (s : Enumeration (CanonicalCycles large a))
      (t : Enumeration (RootedCycles (show 2 ≤ n by omega) (masked (AnchorPairSizes.permission anchor m) a))),
      law s.values.length t.values.length

theorem transfer_count_contract {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (off : anchor ∉ row) (m : Mask (Fin n)) (law : Nat → Nat → Prop)
    (correct : CountCorrect large anchor row m law) :
    ∀ x ∈ row, ∀ y ∈ row, x ≠ y → law 1 (orientations m x y) := by
  intro x mx y my diff
  obtain ⟨a,sym,simple,spec,source,target,sc,tc⟩ := single_pair large anchor row off m x y mx my diff
  simpa only [sc,tc] using correct a sym simple spec source target

theorem decision_arc_minimum {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (m : Mask (Fin n))
    (ok : CountCorrect large anchor row m (fun s t => 0 < s ↔ 0 < t))
    (a : Adj n) (sym : ∀ u v, a u v = a v u) (simple : ∀ u, a u u = false)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) :
    2 * (FiniteGraphCounts.edges a).length - 2 ≤
      (HamiltonianBounds.arcs (masked (AnchorPairSizes.permission anchor m) a)).length := by
  have off : anchor ∉ row := fun hit => by
    have live := (spec anchor).mp hit
    simp [simple] at live
  have transferred := transfer_count_contract large anchor row off m _ ok
  exact AnchorPairSizes.decision_lower a anchor row unique sym simple spec m
    (fun x mx y my diff => (transferred x mx y my diff).mp (by decide))

theorem exact_degree_limit {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (off : anchor ∉ row) (room : 2 ≤ row.length) (m : Mask (Fin n))
    (ok : CountCorrect large anchor row m (fun s t => t = s)) : row.length ≤ 3 :=
  exact_degree_bound row m unique room (transfer_count_contract large anchor row off m _ ok)

theorem exact_arc_minimum {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (m : Mask (Fin n))
    (ok : CountCorrect large anchor row m (fun s t => t = s))
    (a : Adj n) (sym : ∀ u v, a u v = a v u) (simple : ∀ u, a u u = false)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) :
    2 * (FiniteGraphCounts.edges a).length - 2 ≤
      (HamiltonianBounds.arcs (masked (AnchorPairSizes.permission anchor m) a)).length := by
  apply decision_arc_minimum large anchor row unique m _ a sym simple spec
  intro g sg lg rg s t
  rw [ok g sg lg rg s t]

theorem strict_arc_minimum {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (room : 2 ≤ row.length) (m : Mask (Fin n))
    (ok : CountCorrect large anchor row m (fun s t => 0 < s → ∃ q, 1 < q ∧ t = s*q))
    (a : Adj n) (sym : ∀ u v, a u v = a v u) (simple : ∀ u, a u u = false)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) :
    (HamiltonianBounds.arcs (masked (AnchorPairSizes.permission anchor m) a)).length =
      2 * (FiniteGraphCounts.edges a).length := by
  have off : anchor ∉ row := fun hit => by
    have live := (spec anchor).mp hit
    simp [simple] at live
  have transferred := transfer_count_contract large anchor row off m _ ok
  apply AnchorPairSizes.strict_size a anchor row unique sym simple spec m room
  intro x mx y my diff
  obtain ⟨q, strict, exact⟩ := transferred x mx y my diff (by decide)
  rwa [exact, Nat.one_mul]


theorem walk_pair {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (m : Mask (Fin n)) (a : Adj n) (sym : ∀ u v, a u v = a v u)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) (p : Permutation n)
    (walk : Traversal a p.val) :
    ∃ x ∈ row, ∃ y ∈ row, x ≠ y ∧
      (Traversal (AnchorPairSizes.permission anchor m) p.val ↔ passes m x y false = true) ∧
      (Traversal (AnchorPairSizes.permission anchor m) (reverse p).val ↔ passes m x y true = true) := by
  have short : 2 ≤ n := by omega
  obtain ⟨i,atA⟩ := p.property.2 anchor
  have front := walk i
  have back := traversal_previous short a sym p walk i
  rw [atA] at front back
  refine ⟨_, (spec _).mpr front, _, (spec _).mpr back, ?_, ?_, ?_⟩
  · intro same
    exact next_ne_previous large i (p.property.1 _ _ same)
  · unfold AnchorPairSizes.permission
    rw [AnchorArcMask.restriction short anchor _ _ p i atA]
    exact Bool.and_eq_true_iff.symm
  · unfold AnchorPairSizes.permission
    rw [AnchorArcMask.reverse_restriction short anchor _ _ p i atA]
    exact Bool.and_eq_true_iff.symm

def exact_codec {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (m : Mask (Fin n)) (ok : Exact row m) (a : Adj n) (sym : ∀ u v, a u v = a v u)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) :
    WitnessEquiv (CanonicalCycles large a)
      (RootedCycles (show 2 ≤ n by omega) (masked (AnchorPairSizes.permission anchor m) a)) := by
  apply PairLocalExact.exactOnSource large _ a sym
  intro p valid
  obtain ⟨x,mx,y,my,diff,first,second⟩ := walk_pair large anchor row m a sym spec p valid
  rw [first, second]
  have count : (passes m x y false).toNat + (passes m x y true).toNat = 1 :=
    ok x mx y my diff
  cases h : passes m x y false <;> cases k : passes m x y true <;>
    simp [h,k] at count ⊢

theorem decision_correct {n : Nat} (large : 3 ≤ n) (anchor : Fin n) (row : List (Fin n))
    (m : Mask (Fin n)) (ok : Decision row m) (a : Adj n) (sym : ∀ u v, a u v = a v u)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) :
    Nonempty (CanonicalCycles large a) ↔
      Nonempty (RootedCycles (show 2 ≤ n by omega) (masked (AnchorPairSizes.permission anchor m) a)) := by
  have short : 2 ≤ n := by omega
  let keep := AnchorPairSizes.permission anchor m
  let maskedCodec := PairLocalExact.maskedWitnesses short keep a
  constructor
  · rintro ⟨w⟩
    obtain ⟨x,mx,y,my,diff,first,second⟩ :=
      walk_pair large anchor row m a sym spec w.val.val w.val.property.2
    have count : 0 < (passes m x y false).toNat + (passes m x y true).toNat :=
      ok x mx y my diff
    have enough : passes m x y false = true ∨ passes m x y true = true := by
      cases h : passes m x y false <;> cases k : passes m x y true <;>
        simp [h,k] at count ⊢
    rcases enough with f | b
    · exact ⟨maskedCodec.encode ⟨w.val, first.mpr f⟩⟩
    · exact ⟨maskedCodec.encode ⟨flip large a sym w.val, second.mpr b⟩⟩
  · rintro ⟨w⟩
    exact ⟨((reversalTags large a sym).encode (maskedCodec.decode w).val).1⟩

theorem strict_bidirected {n : Nat} (a : Adj n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (room : 2 ≤ row.length) (m : Mask (Fin n))
    (ok : Strict row m) (sym : ∀ u v, a u v = a v u)
    (spec : ∀ v, v ∈ row ↔ a anchor v = true) :
    masked (AnchorPairSizes.permission anchor m) a = a := by
  have full := strict_full row m unique room ok
  funext u v
  cases edge : a u v
  · simp [masked,edge]
  · have retained : AnchorPairSizes.permission anchor m u v = true := by
      apply decide_eq_true
      constructor
      · intro hit
        have accept := (spec v).mpr (by simpa only [hit] using edge)
        rw [full v accept]
      · intro hit
        have reverseEdge := (sym u v).symm.trans edge
        have accept := (spec u).mpr (by simpa only [hit] using reverseEdge)
        rw [full u accept]
    simp [masked,edge,retained]


def extremeMask {n : Nat} (left right : Fin n) : Mask (Fin n) :=
  fun v => (decide (v ≠ right), decide (v ≠ left))

theorem extreme_representation {n : Nat} (anchor left right : Fin n) :
    AnchorPairSizes.permission anchor (extremeMask left right) =
      DegreeThreeHamiltonian.permission anchor left right := by
  funext u v
  by_cases tail : u = anchor <;> by_cases head : v = anchor <;>
    simp [AnchorPairSizes.permission, DegreeThreeHamiltonian.permission,
      AnchorArcMask.permission, extremeMask, tail, head]

theorem extreme_decision {n : Nat} (row : List (Fin n)) (left right : Fin n)
    (diff : left ≠ right) : Decision row (extremeMask left right) := by
  intro u _ v _ different
  by_cases front : u = right
  · have uLeft : u ≠ left := fun equal => diff (equal.symm.trans front)
    have vRight : v ≠ right := fun same => different (front.trans same.symm)
    simp [orientations, extremeMask, front, vRight, diff.symm]
  · by_cases back : v = left
    · have vRight : v ≠ right := fun same => diff (back.symm.trans same)
      have uLeft : u ≠ left := fun equal => different (equal.trans back.symm)
      simp [orientations, extremeMask, back, uLeft, diff]
    · have guaranteed : ((extremeMask left right u).1 && (extremeMask left right v).2).toNat = 1 := by
        simp [extremeMask, front, back]
      unfold orientations
      rw [guaranteed]
      omega

theorem extreme_exact_three {n : Nat} (left center right : Fin n)
    (lower : left.val < center.val) (upper : center.val < right.val) :
    Exact [left,center,right] (extremeMask left right) := by
  intro u um v vm diff
  have uCase : u = left ∨ u = center ∨ u = right := by simpa using um
  have vCase : v = left ∨ v = center ∨ v = right := by simpa using vm
  have front : passes (extremeMask left right) u v false = true ↔ u.val < v.val := by
    simpa [passes, extremeMask, Bool.and_eq_true] using
      DegreeThreeHamiltonian.pair_order left center right u v lower upper uCase vCase diff
  have back : passes (extremeMask left right) u v true = true ↔ v.val < u.val := by
    simpa [passes, extremeMask, Bool.and_eq_true] using
      DegreeThreeHamiltonian.pair_order left center right v u lower upper vCase uCase diff.symm
  have values : u.val ≠ v.val := fun eq => diff (Fin.ext eq)
  change (passes (extremeMask left right) u v false).toNat +
    (passes (extremeMask left right) u v true).toNat = 1
  cases h : passes (extremeMask left right) u v false <;>
    cases k : passes (extremeMask left right) u v true <;>
    simp [h,k] at front back ⊢ <;> omega

end NPFormal.AnchorPairCounts
