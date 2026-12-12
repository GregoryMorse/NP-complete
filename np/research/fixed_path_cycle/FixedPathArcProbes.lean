import PinPermutation
import FixedPathArcMask

set_option autoImplicit false

namespace NPFormal.FixedPathArcProbes

open FixedPathArcMask PermutationMatrix PinPermutation

private abbrev firstPos (g : FixedCyclePaths.Instance) := PathCycleSemantics.head g.graph.n (positive g)
private abbrev lastPos (g : FixedCyclePaths.Instance) := PathCycleSemantics.tail g.graph.n (positive g)

abbrev Orders (g : FixedCyclePaths.Instance) :=
  {p : Permutation g.graph.n // FixedCyclePaths.endpoints g p}

private def pinEnds (g : FixedCyclePaths.Instance) (large : 1 < g.graph.n)
    (apart : g.start ≠ g.finish) : Orders g := by
  let first := firstPos g
  let last := lastPos g
  let opened := place (identity g.graph.n) first g.start
  have begin := place_hit (identity g.graph.n) first g.start
  have distinct : first ≠ last := by
    intro same
    have labels := congrArg Fin.val same
    change 0=g.graph.n-1 at labels
    omega
  refine ⟨place opened last g.finish,?_,place_hit opened last g.finish⟩
  have keep : opened.val first ≠ g.finish := fun wrong => apart (begin.symm.trans wrong)
  exact (place_keep opened last g.finish first distinct keep).trans begin

private def pinInside (g : FixedCyclePaths.Instance) (p : Orders g) (pos v : Fin g.graph.n)
    (after : 0 < pos.val) (before : pos.val+1 < g.graph.n)
    (notStart : v ≠ g.start) (notFinish : v ≠ g.finish) : Orders g := by
  have left : firstPos g ≠ pos := by
    intro same
    have labels := congrArg Fin.val same
    change 0=pos.val at labels
    omega
  have right : lastPos g ≠ pos := by
    intro same
    have labels := congrArg Fin.val same
    change g.graph.n-1=pos.val at labels
    omega
  refine ⟨place p.val pos v,?_,?_⟩
  · have keep : p.val.val (firstPos g) ≠ v := fun wrong => notStart (wrong.symm.trans p.property.1)
    exact (place_keep p.val pos v (firstPos g) left keep).trans p.property.1
  · have keep : p.val.val (lastPos g) ≠ v := fun wrong => notFinish (wrong.symm.trans p.property.2)
    exact (place_keep p.val pos v (lastPos g) right keep).trans p.property.2

/-- Every retained nonloop arc can occur in an order with the designated
endpoints. Its directed chain supplies a decision lower-bound probe. -/
theorem occurs (g : FixedCyclePaths.Instance) (large : 1 < g.graph.n) (apart : g.start ≠ g.finish)
    (u v : Fin g.graph.n) (nonloop : u ≠ v) (legal : Kept true g u v) :
    ∃ (p : Orders g) (i j : Fin g.graph.n), j.val=i.val+1 ∧ p.val.val i=u ∧ p.val.val j=v := by
  let p := pinEnds g large apart
  have different := Fin.val_ne_iff.mpr nonloop
  have endLabels := Fin.val_ne_iff.mpr apart
  have uNotFinish := Fin.val_ne_iff.mpr legal.1
  have vNotStart := Fin.val_ne_iff.mpr legal.2.1
  have uBound := u.isLt
  have vBound := v.isLt
  have sBound := g.start.isLt
  have tBound := g.finish.isLt
  by_cases starts : u = g.start
  · by_cases finishes : v = g.finish
    · have small : ¬2 < g.graph.n := fun high => legal.2.2 ⟨rfl,high,starts,finishes⟩
      exact ⟨p,firstPos g,lastPos g,by change g.graph.n-1=0+1; omega,
        p.property.1.trans starts.symm,p.property.2.trans finishes.symm⟩
    · have vNotFinish := Fin.val_ne_iff.mpr finishes
      have room : 3 ≤ g.graph.n := by omega
      let second : Fin g.graph.n := ⟨1,by omega⟩
      let q := pinInside g p second v (by change 0<1; decide) (by change 1+1<g.graph.n; omega) legal.2.1 finishes
      exact ⟨q,firstPos g,second,rfl,q.property.1.trans starts.symm,place_hit p.val second v⟩
  · by_cases finishes : v = g.finish
    · have uNotStart := Fin.val_ne_iff.mpr starts
      have room : 3 ≤ g.graph.n := by omega
      let beforeLast : Fin g.graph.n := ⟨g.graph.n-2,by omega⟩
      let q := pinInside g p beforeLast u (by change 0<g.graph.n-2; omega)
        (by change g.graph.n-2+1<g.graph.n; omega) starts legal.1
      exact ⟨q,beforeLast,lastPos g,by change g.graph.n-1=g.graph.n-2+1; omega,
        place_hit p.val beforeLast u,q.property.2.trans finishes.symm⟩
    · have vNotFinish := Fin.val_ne_iff.mpr finishes
      have uNotStart := Fin.val_ne_iff.mpr starts
      have room : 4 ≤ g.graph.n := by omega
      let second : Fin g.graph.n := ⟨1,by omega⟩
      let third : Fin g.graph.n := ⟨2,by omega⟩
      let q := pinInside g p second u (by change 0<1; decide) (by change 1+1<g.graph.n; omega) starts legal.1
      let r := pinInside g q third v (by change 0<2; decide) (by change 2+1<g.graph.n; omega) legal.2.1 finishes
      have apartPositions : second ≠ third := by
        intro same
        have labels := congrArg Fin.val same
        change 1=2 at labels
        omega
      have atSecond : q.val.val second = u := place_hit p.val second u
      have keep : q.val.val second ≠ v := fun wrong => nonloop (atSecond.symm.trans wrong)
      exact ⟨r,second,third,rfl,(place_keep q.val third v second apartPositions keep).trans atSecond,
        place_hit q.val third v⟩

end NPFormal.FixedPathArcProbes
