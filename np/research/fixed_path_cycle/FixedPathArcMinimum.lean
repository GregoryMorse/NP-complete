import FixedPathCycle
import FixedPathArcProbes

set_option autoImplicit false

namespace NPFormal.FixedPathArcMinimum

open FixedPathArcMask PermutationMatrix

def chain {n : Nat} (p : Permutation n) (u v : Fin n) : Bool :=
  decide (∃ i j : Fin n, j.val=i.val+1 ∧ p.val i=u ∧ p.val j=v)

theorem chain_loopless {n : Nat} (p : Permutation n) (u : Fin n) : chain p u u = false := by
  apply decide_eq_false
  rintro ⟨i,j,step,left,right⟩
  have same := p.property.1 _ _ (left.trans right.symm)
  have labels := congrArg Fin.val same
  omega

def withAdjacency (g : FixedCyclePaths.Instance) (a : Fin g.graph.n → Fin g.graph.n → Bool) :
    FixedCyclePaths.Instance :=
  ⟨⟨g.graph.n,true,a⟩,g.start,g.finish⟩

def masked (g : FixedCyclePaths.Instance) (a mask : Fin g.graph.n → Fin g.graph.n → Bool) :
    DirectedSplit.Instance :=
  FixedPathCycle.attached g (fun u v => a u v && mask u v)

/-- The labels and the two fresh-vertex arcs are fixed. The same mask is
used on all source adjacencies with these endpoints. -/
def DecisionComplete (g : FixedCyclePaths.Instance) (mask : Fin g.graph.n → Fin g.graph.n → Bool) : Prop :=
  ∀ a : Fin g.graph.n → Fin g.graph.n → Bool, (∀ u, a u u = false) →
    Nonempty (Solutions FixedCyclePaths.problem (withAdjacency g a)) →
    Nonempty (Solutions DirectedSplit.problem (masked g a mask))

theorem retained_forced (g : FixedCyclePaths.Instance) (large : 1 < g.graph.n)
    (apart : g.start ≠ g.finish) (mask : Fin g.graph.n → Fin g.graph.n → Bool)
    (complete : DecisionComplete g mask) (u v : Fin g.graph.n) (nonloop : u ≠ v)
    (legal : Kept true g u v) : mask u v = true := by
  obtain ⟨p,i,j,step,atU,atV⟩ := FixedPathArcProbes.occurs g large apart u v nonloop legal
  have sample : Solutions FixedCyclePaths.problem (withAdjacency g (chain p.val)) := by
    refine ⟨p.val,⟨?_,?_⟩,p.property⟩
    · intro a b consecutive
      exact decide_eq_true ⟨a,b,consecutive,rfl,rfl⟩
    · intro impossible
      contradiction
  obtain ⟨cycle⟩ := complete (chain p.val) (chain_loopless p.val) ⟨sample⟩
  let path := (FixedPathCycle.attachedWitnesses g (fun a b => chain p.val a b && mask a b)).decode cycle
  have endLabels := (FixedPathCycle.root_iff g path.val).mp path.property.2
  obtain ⟨k, hit⟩ := path.val.property.2 u
  have notLast : k.val+1<g.graph.n := by
    have bound := k.isLt
    by_cases final : k.val+1=g.graph.n
    · have last : k=PathCycleSemantics.tail g.graph.n (positive g) :=
        Fin.ext (by change k.val=g.graph.n-1; omega)
      exact (legal.1 (hit.symm.trans ((congrArg path.val.val last).trans endLabels.2))).elim
    · omega
  let l : Fin g.graph.n := ⟨k.val+1,notLast⟩
  have followed := path.property.1 k l rfl
  change (chain p.val (path.val.val k) (path.val.val l) &&
    mask (path.val.val k) (path.val.val l)) = true at followed
  rw [hit] at followed
  obtain ⟨probe, enabled⟩ := Bool.and_eq_true_iff.mp followed
  obtain ⟨a,b,probeStep,probeStart,probeFinish⟩ := of_decide_eq_true probe
  have sameStart := p.val.property.1 _ _ (probeStart.trans atU.symm)
  have sameFinish : b=j := Fin.ext (by rw [probeStep,sameStart,step])
  have found : path.val.val l=v := probeFinish.symm.trans ((congrArg p.val.val sameFinish).trans atV)
  simpa only [found] using enabled

end NPFormal.FixedPathArcMinimum
