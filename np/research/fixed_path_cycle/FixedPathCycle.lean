import FixedPathArcMask
import RootedLastCycle

set_option autoImplicit false

namespace NPFormal.FixedPathCycle

open FixedPathArcMask PermutationMatrix

def outgoing (g : FixedCyclePaths.Instance) (v : Fin g.graph.n) : Bool := v == g.start
def incoming (g : FixedCyclePaths.Instance) (v : Fin g.graph.n) : Bool := v == g.finish

def attached (g : FixedCyclePaths.Instance) (base : Fin g.graph.n → Fin g.graph.n → Bool) :
    DirectedSplit.Instance :=
  ⟨g.graph.n+1,FreshLastCycle.adjacent base (outgoing g) (incoming g)⟩

abbrev emptyCase (g : FixedCyclePaths.Instance) : Prop :=
  1 < g.graph.n ∧ g.start = g.finish

def target (dropDirect : Bool) (g : FixedCyclePaths.Instance) : DirectedSplit.Instance :=
  if emptyCase g then ⟨0,fun _ => Fin.elim0⟩ else attached g (trim dropDirect g)

theorem root_iff (g : FixedCyclePaths.Instance) (p : Permutation g.graph.n) :
    PathCycleSemantics.rootOK (positive g) (outgoing g) (incoming g) p ↔
      FixedCyclePaths.endpoints g p := by
  simp [PathCycleSemantics.rootOK, FixedCyclePaths.endpoints, outgoing, incoming]

def pathWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Solutions FixedCyclePaths.problem g)
      (FreshLastCycle.AttachedPaths (positive g) (trim dropDirect g) (outgoing g) (incoming g)) where
  encode p := ⟨p.val,(steps_iff dropDirect g p.val p.property.2).mpr p.property.1.1,
    (root_iff g p.val).mpr p.property.2⟩
  decode p := by
    have ends := (root_iff g p.val).mp p.property.2
    refine ⟨p.val,⟨(steps_iff dropDirect g p.val ends).mp p.property.1,?_⟩,ends⟩
    simp [PathCycleSemantics.direction,directed]
  decode_encode _ := rfl
  encode_decode _ := rfl

def attachedWitnesses (g : FixedCyclePaths.Instance) (base : Fin g.graph.n → Fin g.graph.n → Bool) :
    WitnessEquiv (FreshLastCycle.AttachedPaths (positive g) base (outgoing g) (incoming g))
      (Solutions DirectedSplit.problem (attached g base)) :=
  (FreshLastCycle.witnesses (positive g) base (outgoing g) (incoming g)).trans <|
    (RootedLastCycle.witnesses (positive g) _).trans <|
      (DirectedSplit.sourceWitnesses (attached g base) (by
        change 2 ≤ g.graph.n+1
        have bound := positive g
        omega)).symm

def witnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Solutions FixedCyclePaths.problem g) (Solutions DirectedSplit.problem (target dropDirect g)) := by
  by_cases impossible : emptyCase g
  · have sourceEmpty (w : Solutions FixedCyclePaths.problem g) : False :=
      same_end_empty g impossible.1 impossible.2 w
    have out : target dropDirect g = ⟨0,fun _ => Fin.elim0⟩ := by
      simp only [target,ite_eq_left impossible]
    rw [out]
    have targetEmpty (w : Solutions DirectedSplit.problem ⟨0,fun _ => Fin.elim0⟩) : False :=
      HamiltonianEncoding.small_source (DirectedSplit.sourceGraph ⟨0,fun _ => Fin.elim0⟩)
        (by decide) w
    exact {
      encode w := (sourceEmpty w).elim
      decode w := (targetEmpty w).elim
      decode_encode w := (sourceEmpty w).elim
      encode_decode w := (targetEmpty w).elim }
  · have out : target dropDirect g = attached g (trim dropDirect g) := by
      simp only [target,ite_eq_right impossible]
    rw [out]
    exact (pathWitnesses dropDirect g directed).trans (attachedWitnesses g _)

theorem vertices (dropDirect : Bool) (g : FixedCyclePaths.Instance) :
    (target dropDirect g).n = if emptyCase g then 0 else g.graph.n+1 := by
  by_cases impossible : emptyCase g
  · simp only [target,ite_eq_left impossible] <;> rfl
  · simp only [target,ite_eq_right impossible,attached] <;> rfl

theorem count_eq (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true)
    [BEq (Solutions DirectedSplit.problem (target dropDirect g))]
    [LawfulBEq (Solutions DirectedSplit.problem (target dropDirect g))]
    (source : Enumeration (Solutions FixedCyclePaths.problem g))
    (output : Enumeration (Solutions DirectedSplit.problem (target dropDirect g))) :
    source.values.length = output.values.length :=
  witness_count_eq (witnesses dropDirect g directed) source output

end NPFormal.FixedPathCycle
