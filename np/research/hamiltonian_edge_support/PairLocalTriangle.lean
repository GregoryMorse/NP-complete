import HamiltonianTriple
import PairLocalExact

namespace NPFormal.PairLocalTriangle

open PermutationMatrix HamiltonianMatrix TraversalSymmetry SupportedArcs PairLocalDecision
open HamiltonianTriple (Member)

def Direction {n : Nat} (u v w a b : Fin n) : Prop :=
  (a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u)

def permission {n : Nat} (u v w : Fin n) : Adj n :=
  fun a b => !(((a == v) && (b == u)) || ((a == w) && (b == v)) || ((a == u) && (b == w)))

theorem permission_false {n : Nat} (u v w a b : Fin n) :
    permission u v w a b = false ↔ Direction u v w b a := by
  let excluded := ((a == v) && (b == u)) || ((a == w) && (b == v)) || ((a == u) && (b == w))
  change (!excluded) = false ↔ Direction u v w b a
  have flip : (!excluded) = false ↔ excluded = true := by cases excluded <;> decide
  rw [flip]
  simp only [excluded, Direction, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_comm, or_assoc]

theorem permission_covers {n : Nat} (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    CoversPairs (permission u v w) := by
  intro a b _
  cases allow : permission u v w a b
  · apply Or.inr
    rcases (permission_false u v w a b).mp allow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [permission, uv, uw, vw, Ne.symm uv, Ne.symm uw, Ne.symm vw]
  · exact Or.inl rfl

theorem single_iff {n : Nat} (u v w a b : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    Single (permission u v w) a b ↔ Direction u v w a b := by
  constructor
  · intro single
    exact (permission_false u v w b a).mp single.2.2
  · intro hit
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [Single, permission, uv, uw, vw, Ne.symm uv, Ne.symm uw, Ne.symm vw]

def system {n : Nat} (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    IntersectingArcs.System (Fin n) where
  arc := Direction u v w
  loopless := by
    intro a hit
    rcases hit with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact uv h
    · exact vw h
    · exact uw h.symm
  noReverse := by
    intro a b first second
    rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [Direction, uv, uw, vw, Ne.symm uv, Ne.symm uw, Ne.symm vw] at second
  outgoing := by
    intro a b c first second
    rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases second with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp_all
  incoming := by
    intro a b c first second
    rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases second with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp_all
  intersects := by
    intro a b c d first second
    rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases second with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem shape_in_triangle {n : Nat} (large : 3 ≤ n) (s : IntersectingArcs.Shape (Fin n)) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ∀ a b, s.arc a b → Direction u v w a b := by
  cases s with
  | empty =>
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    let w : Fin n := ⟨2, by omega⟩
    have uv : u ≠ v := fun eq => by
      have impossible : (0 : Nat) = 1 := congrArg Fin.val eq
      omega
    have uw : u ≠ w := fun eq => by
      have impossible : (0 : Nat) = 2 := congrArg Fin.val eq
      omega
    have vw : v ≠ w := fun eq => by
      have impossible : (1 : Nat) = 2 := congrArg Fin.val eq
      omega
    exact ⟨u,v,w,uv,uw,vw,fun _ _ h => False.elim h⟩
  | single u v uv =>
    obtain ⟨w, outsider⟩ := HamiltonianTriple.outside [u,v] (by simp; omega)
    have uw : u ≠ w := fun eq => outsider (by simp [← eq])
    have vw : v ≠ w := fun eq => outsider (by simp [← eq])
    exact ⟨u,v,w,uv,uw,vw,fun _ _ h => Or.inl h⟩
  | path u v w uv vw uw =>
    refine ⟨u,v,w,uv,uw,vw,?_⟩
    intro a b h
    change (a = u ∧ b = v) ∨ (a = v ∧ b = w) at h
    exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
  | triangle u v w uv vw uw =>
    exact ⟨u,v,w,uv,uw,vw,fun _ _ h => h⟩

theorem decision {n : Nat} (large : 3 ≤ n) (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    PairLocalDecision.Correct large (permission u v w) :=
  (correct_geometry large _).mpr ⟨permission_covers u v w uv uw vw, system u v w uv uw vw,
    fun a b => (single_iff u v w a b uv uw vw).symm⟩

private theorem marked_arc {n : Nat} (u v w a b : Fin n) (different : a ≠ b)
    (left : Member u v w a) (right : Member u v w b) :
    Direction u v w a b ∨ Direction u v w b a := by
  rcases left with rfl | rfl | rfl <;> rcases right with rfl | rfl | rfl <;>
    simp_all [Direction]

theorem unique_small {n : Nat} (large : 3 ≤ n) (small : n ≤ 5)
    (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    PairLocalExact.UniqueOrientation (permission u v w) := by
  intro p
  let mask := permission u v w
  have oriented := (correct_iff_orients large mask).mp (decision large u v w uv uw vw) p
  constructor
  · intro rev forward
    obtain ⟨i, left, right⟩ := HamiltonianTriple.hits large small p u v w uv uw vw
    have distinct : p.val i ≠ p.val (next i) := fun equal =>
      next_ne (by omega) i (p.property.1 _ _ equal).symm
    rcases marked_arc u v w _ _ distinct left right with permit | permit
    · have off := (permission_false u v w _ _).mpr permit
      have good := (HamiltonianRing.reverse_iff (by omega) mask p).mp rev i
      change permission u v w (p.val (next i)) (p.val i) = true at good
      rw [off] at good
      cases good
    · have off := (permission_false u v w _ _).mpr permit
      have good := forward i
      rw [off] at good
      cases good
  · intro rejected
    exact oriented.resolve_left rejected

theorem no_exact_large {n : Nat} (large : 6 ≤ n) (mask : Adj n) :
    ¬ PairLocalExact.Correct (show 3 ≤ n by omega) mask := by
  intro exactness
  have order : 3 ≤ n := by omega
  have dec := PairLocalExact.decision_of_exact order mask exactness
  have coverage := ((correct_geometry order mask).mp dec).1
  obtain ⟨shape, arcs⟩ := correct_shapes order mask dec
  obtain ⟨u,v,w,uv,uw,vw,contained⟩ := shape_in_triangle order shape
  have marked (a b : Fin n) (single : Single mask a b) : Member u v w a ∧ Member u v w b := by
    have hit := contained a b ((arcs a b).mp single)
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Member]
  obtain ⟨p, avoids⟩ := HamiltonianTriple.avoids large u v w uv uw vw
  have both (i : Fin n) :
      mask (p.val i) (p.val (next i)) = true ∧ mask (p.val (next i)) (p.val i) = true := by
    have distinct : p.val i ≠ p.val (next i) := fun equal =>
      next_ne (by omega) i (p.property.1 _ _ equal).symm
    rcases coverage _ _ distinct with yes | yes
    · refine ⟨yes, ?_⟩
      cases other : mask (p.val (next i)) (p.val i)
      · exact (avoids i (marked _ _ ⟨distinct, yes, other⟩)).elim
      · rfl
    · refine ⟨?_, yes⟩
      cases other : mask (p.val i) (p.val (next i))
      · have marks := marked _ _ ⟨distinct.symm, yes, other⟩
        exact (avoids i ⟨marks.2, marks.1⟩).elim
      · rfl
  have front : Traversal mask p.val := fun i => (both i).1
  have back : Traversal mask (reverse p).val :=
    (HamiltonianRing.reverse_iff (by omega) mask p).mpr (fun i => (both i).2)
  exact (PairLocalExact.unique_of_correct order mask exactness p).mp back front

theorem exact_orders {n : Nat} (large : 3 ≤ n) :
    (∃ mask : Adj n, PairLocalExact.Correct large mask) ↔ n ≤ 5 := by
  constructor
  · rintro ⟨mask, exactness⟩
    by_cases small : n ≤ 5
    · exact small
    · exact (no_exact_large (by omega) mask exactness).elim
  · intro small
    obtain ⟨u,v,w,uv,uw,vw,_⟩ := shape_in_triangle large .empty
    exact ⟨permission u v w, (PairLocalExact.correct_iff_unique large _).mpr
      (unique_small large small u v w uv uw vw)⟩

private theorem triangle_within {n : Nat} (mask : Adj n) (u v w : Fin n)
    (covers : CoversPairs mask) (contains : ∀ a b, Single mask a b → Direction u v w a b)
    (x y : Fin n) (different : x ≠ y) (saved : permission u v w x y = true) :
    mask x y = true := by
  cases h : mask x y
  · have other := (covers x y different).resolve_left (by simp [h])
    have side := contains y x ⟨different.symm, other, h⟩
    have missing := (permission_false u v w x y).mpr side
    rw [missing] at saved
    cases saved
  · rfl

theorem correct_iff_shape {n : Nat} (large : 3 ≤ n) (mask : Adj n) :
    PairLocalDecision.Correct large mask ↔ CoversPairs mask ∧
      ∃ s : IntersectingArcs.Shape (Fin n), ∀ u v, Single mask u v ↔ s.arc u v := by
  constructor
  · intro correct
    exact ⟨((correct_geometry large mask).mp correct).1, correct_shapes large mask correct⟩
  · rintro ⟨cover, shape, arcs⟩
    obtain ⟨u,v,w,uv,uw,vw,contained⟩ := shape_in_triangle large shape
    have inside x y := triangle_within mask u v w cover
      (fun a b single => contained a b ((arcs a b).mp single)) x y
    have lift (p : Permutation n) (found : Traversal (permission u v w) p.val) :
        Traversal mask p.val := by
      intro i
      have different : p.val i ≠ p.val (next i) := fun equal =>
        next_ne (by omega) i (p.property.1 _ _ equal).symm
      exact inside _ _ different (found i)
    apply (correct_iff_orients large mask).mpr
    intro p
    have one := (correct_iff_orients large _).mp (decision large u v w uv uw vw) p
    exact one.imp (lift p) (lift (reverse p))

theorem decision_triangle_dominates {n : Nat} (large : 3 ≤ n) (mask : Adj n)
    (correct : PairLocalDecision.Correct large mask) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ∀ a : Adj n, (∀ x, a x x = false) →
        Subgraph (masked (permission u v w) a) (masked mask a) := by
  obtain ⟨shape, arcs⟩ := correct_shapes large mask correct
  obtain ⟨u,v,w,uv,uw,vw,contained⟩ := shape_in_triangle large shape
  have cover := ((correct_geometry large mask).mp correct).1
  refine ⟨u,v,w,uv,uw,vw,?_⟩
  intro a loopless x y admitted
  obtain ⟨present, saved⟩ := Bool.and_eq_true_iff.mp admitted
  have distinct : x ≠ y := by
    intro eq
    subst y
    rw [loopless] at present
    cases present
  exact Bool.and_eq_true_iff.mpr ⟨present, triangle_within mask u v w cover
    (fun a b single => contained a b ((arcs a b).mp single)) x y distinct saved⟩

end NPFormal.PairLocalTriangle
