import SteinerArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerClauseWidths
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open SteinerWires SteinerActivation SteinerReachTape
open WeightedSteiner (Instance)

theorem activate_bounded {p : Instance} (s : Tape p) (u : Fin p.n) (h : Bounded s.script 3) :
    Bounded (activate s true u).script 3 := by
  cases terminal : p.terminal u
  · cases ns : SteinerFrontier.neighbors p u
    · rw [activate,terminal,ns]
      exact h
    · rw [activate,terminal,ns]
      exact gate_bounded _ _ _ h
  · rw [activate,terminal]
    exact h

theorem actives_bounded {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (h : Bounded s.script 3) :
    Bounded (actives s true xs).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons u rest ih => exact ih _ (activate_bounded s u h)

theorem roots_bounded {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (h : Bounded s.script 3) :
    Bounded (roots s xs).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons u rest ih => exact ih _ (gate_bounded _ _ _ (gate_bounded s _ _ h))

theorem products_bounded {p : Instance} (s : Tape p) (xs : List (Arc p)) (h : Bounded s.script 3) :
    Bounded (products s xs).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons u rest ih => exact ih _ (gate_bounded s _ _ h)

theorem rows_bounded {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (h : Bounded s.script 3) :
    Bounded (rows s true xs).script 3 := by
  induction xs generalizing s with
  | nil => exact h
  | cons u rest ih => exact ih _ (gate_bounded _ _ _ (products_bounded s _ h))

theorem run_bounded {p : Instance} (s : Tape p) (k : Nat) (h : Bounded s.script 3) :
    Bounded (run s true k).script 3 := by
  induction k with
  | zero => exact h
  | succ k ih => exact rows_bounded (run s true k) _ ih

theorem topology_bounded (p : Instance) : Bounded (SteinerTopology.compile p true).script 3 := by
  let t := run (SteinerTopology.chooseRoots p true) true (p.n-1)
  change Bounded (.constrain t.script (SteinerTopology.guardRows t)) 3
  refine ⟨run_bounded _ _ (roots_bounded _ _ (actives_bounded _ _
    ⟨trivial,BooleanCells.false_width p.edges.length⟩)),?_⟩
  simp [SteinerTopology.guardRows]

theorem census_bounded {p : Instance} (s : Tape p) (h : Bounded s.script 3) :
    Bounded (SteinerArithmetic.census s).script 3 :=
  concat_bounded _ _ 3 h (prepend_bounded _ _ 3 (WeightedWords.bounded _ _ _) (WordEquality.compare_bounded _ _ _))

theorem cost_bounded {p : Instance} (s : Tape p) (h : Bounded s.script 3) :
    Bounded (SteinerArithmetic.appendCost s).script 3 := by
  let terms := SteinerArithmetic.costTerms s
  by_cases live : p.budget<WeightedWords.mass terms
  · let c := WeightedRows.compile (BinaryWidths.width (WeightedWords.mass terms)) terms (s.wire .zero) p.budget
    have same : SteinerArithmetic.appendCost s=SteinerArithmetic.append s c.script := ite_eq_left live
    rw [same]
    exact concat_bounded _ _ 3 h (WeightedRows.bounded _ _ _ _)
  · have same : SteinerArithmetic.appendCost s=s := ite_eq_right live
    rwa [same]

end NPFormal.SteinerClauseWidths
