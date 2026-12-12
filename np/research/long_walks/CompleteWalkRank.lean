import OrientedPermutationRank
import WalkWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompleteWalkRank
open PermutationMatrix (Permutation)
open OrientedPermutationRank (count)

/-- Every pair of different labels is adjacent. Diagonal bits never enter
    a simple path or a simple cycle of the orders below. -/
structure Complete (n : Nat) where
  adjacent : Fin n → Fin n → Bool
  complete : ∀ a b, a≠b → adjacent a b=true

def graph {n : Nat} (g : Complete n) : HamiltonianEncoding.Instance := ⟨n,false,g.adjacent⟩

def pathSource {n : Nat} (g : Complete (n+2)) : RegisteredLongestPath.Instance :=
  SpanningLongestPath.target (graph g)

def cycleSource {n : Nat} (g : Complete (n+3)) : SpanningLongestPath.Instance :=
  SpanningLongestCycle.target (graph g)

def pathProblem : Problem where
  Instance := Σ n : Nat,Complete (n+2)
  Witness g := RegisteredLongestPath.problem.Witness (pathSource g.2)
  valid g w := RegisteredLongestPath.problem.valid (pathSource g.2) w

def cycleProblem : Problem where
  Instance := Σ n : Nat,Complete (n+3)
  Witness g := SpanningLongestCycle.problem.Witness (cycleSource g.2)
  valid g w := SpanningLongestCycle.problem.valid (cycleSource g.2) w

theorem steps {n : Nat} (g : Complete n) (p : Permutation n) :
    PathCycleSemantics.steps g.adjacent p := by
  intro i j step
  apply g.complete
  intro eq
  have same := congrArg Fin.val (p.property.1 _ _ eq)
  omega

theorem around {n : Nat} (g : Complete n) (large : 2≤n) (p : Permutation n) :
    HamiltonianMatrix.Traversal g.adjacent p.val := by
  intro i
  apply g.complete
  intro eq
  exact HamiltonianMatrix.next_ne large i (p.property.1 _ _ eq).symm

abbrev Ends (n : Nat) := {p : Permutation (n+2) // (p.val 0).val<(p.val (Fin.last (n+1))).val}

def pathEnds {n : Nat} (g : Complete (n+2)) :
    WitnessEquiv (Solutions PathCycleSemantics.problem (graph g)) (Ends n) :=
  (WitnessEquiv.refl (Permutation (n+2))).restrict _ _ (by
    intro p
    change PathCycleSemantics.steps g.adjacent p ∧ PathCycleSemantics.direction false p ↔ _
    constructor
    · intro ok
      exact ok.2 rfl 0 (Fin.last (n+1)) rfl rfl (by omega)
    · intro order
      change (p.val 0).val<(p.val (Fin.last (n+1))).val at order
      refine ⟨steps g p,fun _ i j first final _ => ?_⟩
      have a : i=0 := Fin.ext first
      have b : j=Fin.last (n+1) := Fin.ext (by change j.val=n+1; omega)
      simpa only [a,b] using order)

def pathRank {n : Nat} (g : Complete (n+2)) :
    WitnessEquiv (Solutions RegisteredLongestPath.problem (pathSource g)) (Fin (count n)) :=
  (RegisteredLongestPath.positiveWitnesses (pathSource g) (by change 0<n+2; omega)).symm.trans
    ((SpanningLongestPath.witnesses (graph g) rfl).symm.trans
      ((pathEnds g).trans (OrientedPermutationRank.ends n)))

def rootedOrder {n : Nat} (p : RootedPermutation.Rooted (n+2)) : Prop :=
  (p.val.val ((0 : Fin (n+2)).succ)).val<(p.val.val ((Fin.last (n+1)).succ)).val

theorem lift_order {n : Nat} (p : Permutation (n+2)) :
    (p.val 0).val<(p.val (Fin.last (n+1))).val ↔
      rootedOrder ((RootedPermutation.witnesses (n+2)).encode p) := by
  change _ ↔ rootedOrder (RootedPermutation.add p)
  unfold rootedOrder
  rw [RootedPermutation.add_succ,RootedPermutation.add_succ]
  exact Nat.succ_lt_succ_iff.symm

theorem cycle_condition {n : Nat} (p : RootedPermutation.Rooted (n+2)) :
    rootedOrder p ↔ HamiltonianMatrix.Oriented (n:=n+3) (by omega) p.val.val := by
  have a : HamiltonianMatrix.first (n+3) (by omega)=(0 : Fin (n+2)).succ := rfl
  have b : HamiltonianMatrix.last (n+3) (by omega)=(Fin.last (n+1)).succ := by
    apply Fin.ext
    change n+3-1=n+1+1
    omega
  unfold HamiltonianMatrix.Oriented rootedOrder
  rw [a,b]

def rootedCycle {n : Nat} (g : Complete (n+3)) :
    WitnessEquiv {p : RootedPermutation.Rooted (n+2) // rootedOrder p}
      (TraversalSymmetry.CanonicalCycles (n:=n+3) (by omega) g.adjacent) where
  encode p :=
    ⟨⟨p.val.val,p.val.property,around g (by omega) p.val.val⟩,(cycle_condition p.val).mp p.property⟩
  decode p :=
    let root : RootedPermutation.Rooted (n+2) := ⟨p.val.val,p.val.property.1⟩
    ⟨root,(cycle_condition root).mpr p.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def cycleRank {n : Nat} (g : Complete (n+3)) :
    WitnessEquiv (Solutions SpanningLongestCycle.problem (cycleSource g)) (Fin (count n)) :=
  (SpanningLongestCycle.canonicalWitnesses (graph g) (by change 3≤n+3; omega)).symm.trans
    ((rootedCycle g).symm.trans
      ((((RootedPermutation.witnesses (n+2)).restrict _ _ lift_order).symm).trans
        (OrientedPermutationRank.ends n)))

theorem cycle_clamp {n : Nat} (g : Complete (n+3)) (k : Nat) (span : max 3 k=n+3) :
    ∀ w : SpanningLongestCycle.problem.Witness ⟨n+3,g.adjacent,k⟩,
      SpanningLongestCycle.problem.valid ⟨n+3,g.adjacent,k⟩ w ↔
      SpanningLongestCycle.problem.valid (cycleSource g) w := by
  intro w
  constructor
  · rintro ⟨large,low,high,simple,adj,canonical⟩
    have spanLow : max 3 k≤w.1 := Nat.max_le.mpr ⟨large,low⟩
    rw [span] at spanLow
    exact ⟨large,spanLow,high,simple,adj,canonical⟩
  · rintro ⟨large,low,high,simple,adj,canonical⟩
    have lower : k≤n+3 := by rw [←span]; exact Nat.le_max_right _ _
    have floor : n+3≤w.1 := low
    exact ⟨large,Nat.le_trans lower floor,high,simple,adj,canonical⟩

end NPFormal.CompleteWalkRank
