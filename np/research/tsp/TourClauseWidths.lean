import TourFrontierCircuit
import TourDegreeCounter
import TourArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourClauseWidths
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open PermutationMatrix (pairs)

theorem seed (n : Nat) : Program.Bounded (WordCircuits.falsePrefix n) 3 :=
  ⟨trivial,BooleanCells.false_width n⟩

theorem counterAddTwo {n : Nat} (s : ExactTwoCounter.State n) (x : Signed (Fin n)) (h : Bounded s.script 3) :
    Bounded (ExactTwoCounter.addTwo s x).script 3 :=
  ⟨⟨⟨h,by simp⟩,(BooleanCells.width _ _).1⟩,(BooleanCells.width _ _).2.1⟩

theorem counterAddOne {n : Nat} (s : ExactTwoCounter.State n) (x : Signed (Fin n)) (h : Bounded s.script 3) :
    Bounded (ExactTwoCounter.addOne s x).script 3 :=
  ⟨h,(BooleanCells.width _ _).2.1⟩

theorem counterForce {n : Nat} (s : ExactTwoCounter.State n) (h : Bounded s.script 3) :
    Bounded (ExactTwoCounter.force s).script 3 := by
  change Bounded (.constrain s.script [[s.two]]) 3
  exact ⟨h,by simp⟩

theorem emptyClause (n : Nat) : Bounded (.constrain (.pure (.nil n)) [[]]) 3 :=
  ⟨trivial,by simp⟩

theorem counterFinish {n : Nat} (s : ExactTwoCounter.State n) (xs : List (Signed (Fin n))) (h : Bounded s.script 3) :
    Bounded (ExactTwoCounter.finish s xs).script 3 := by
  induction xs generalizing s with
  | nil => exact counterForce s h
  | cons x tail ih =>
    cases tail with
    | nil => exact counterForce _ (counterAddTwo s x h)
    | cons y ys => exact ih _ (counterAddOne _ x (counterAddTwo s x h))

theorem counterCompile {n : Nat} (xs : List (Signed (Fin n))) : Bounded (ExactTwoCounter.compile xs).script 3 := by
  cases xs with
  | nil => exact emptyClause n
  | cons a xs =>
    cases xs with
    | nil => exact emptyClause n
    | cons b tail =>
      cases tail with
      | nil =>
        change Bounded (.constrain (.pure (.nil n)) [[a],[b]]) 3
        exact ⟨trivial,by simp⟩
      | cons c rest =>
        exact counterFinish (ExactTwoCounter.seed a b) (c::rest)
          ⟨⟨trivial,(BooleanCells.width a b).2.1⟩,(BooleanCells.width (signedInput a) (signedInput b)).1⟩

theorem counterRun {n : Nat} (xs : List (Fin n)) (s : PrefixClauses.Result (pairs n).length) (h : Bounded s.script 3) :
    Bounded (TourDegreeCounter.run xs s).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons u rest ih => exact ih _ (concat_bounded _ _ 3 h (counterCompile _))

theorem degree {n m : Nat} (s : Script (pairs n).length m) (h : Bounded s 3) :
    Bounded (TourDegreeCounter.automatic s true).script 3 := by
  by_cases choice : TourDegreeCounter.chooseCounter n true=true
  · have eq : TourDegreeCounter.automatic s true=TourDegreeCounter.append s := ite_eq_left choice
    rw [eq]
    exact counterRun (List.finRange n) ⟨m,s⟩ h
  · have eq : TourDegreeCounter.automatic s true=TourDegreeRows.append s true := ite_eq_right choice
    rw [eq]
    exact ClausePrograms.run_bounded (TourDegreeRows.raw n) ⟨m,s⟩ h

theorem frontierCollect {n : Nat} (s : TourFrontierTape.Tape n) (u : Fin n) (xs : List (Fin n))
    (h : Bounded s.script 3) : Bounded (TourFrontierCircuit.collect s u xs).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons v rest ih => exact ih _ ⟨h,(BooleanCells.width _ _).1⟩

theorem frontierRows {n : Nat} (s : TourFrontierTape.Tape n) (xs : List (Fin n))
    (h : Bounded s.script 3) : Bounded (TourFrontierCircuit.rowsFor s true xs).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons u rest ih =>
    let c := TourFrontierCircuit.collect s u (TourFrontierCircuit.except u)
    let f := CircuitGateBlocks.orGate true (c.old u::c.incoming)
    exact ih _ (appendProgram_bounded c.script f.program 3 (frontierCollect s u _ h) (f.bounded rfl))

theorem frontierRounds {n : Nat} (s : TourFrontierTape.Tape n) (root : Fin n) (k : Nat)
    (h : Bounded s.script 3) : Bounded (TourFrontierCircuit.run s true root k).script 3 := by
  induction k with
  | zero => exact h
  | succ k ih => exact frontierRows (TourFrontierTape.enter (TourFrontierCircuit.run s true root k) root) _ ih

theorem frontier {n m : Nat} (s : Script (pairs n).length m) (zero : Signed (Fin m)) (root : Fin n) (k : Nat)
    (h : Bounded s 3) : Bounded (TourFrontierCircuit.append s zero root true k).script 3 := by
  let t := TourFrontierCircuit.run (TourFrontierTape.initialized s zero root) true root k
  change Bounded (.constrain t.script (TourFrontierCircuit.checks t root)) 3
  exact ⟨frontierRounds (TourFrontierTape.initialized s zero root) root k h,by simp [TourFrontierCircuit.checks]⟩

end NPFormal.TourClauseWidths
