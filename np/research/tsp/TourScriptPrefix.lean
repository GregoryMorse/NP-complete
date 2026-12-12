import TourDegreeCounter
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourScriptPrefix
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open PermutationMatrix (pairs)

/-- Every value already emitted remains at its original coordinate. -/
structure Extends {n m k : Nat} (s : Script n m) (t : Script n k) : Prop where
  dimension : m≤k
  value : ∀ (bits : Fin n → Bool) (i : Fin m),
    Program.eval (program t) bits ⟨i.val,Nat.lt_of_lt_of_le i.isLt dimension⟩=Program.eval (program s) bits i

def Extends.wire {n m k : Nat} {s : Script n m} {t : Script n k} (h : Extends s t)
    (l : Signed (Fin m)) : Signed (Fin k) :=
  ⟨⟨l.var.val,Nat.lt_of_lt_of_le l.var.isLt h.dimension⟩,l.positive⟩

theorem Extends.eval {n m k : Nat} {s : Script n m} {t : Script n k} (h : Extends s t)
    (l : Signed (Fin m)) (bits : Fin n → Bool) :
    (h.wire l).eval (Program.eval (program t) bits)=l.eval (Program.eval (program s) bits) := by
  simp only [Extends.wire,Signed.eval,h.value]

theorem refl {n m : Nat} (s : Script n m) : Extends s s :=
  ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem trans {n m k p : Nat} {s : Script n m} {t : Script n k} {r : Script n p}
    (left : Extends s t) (right : Extends t r) : Extends s r :=
  ⟨Nat.le_trans left.dimension right.dimension,fun x i =>
    (right.value x ⟨i.val,Nat.lt_of_lt_of_le i.isLt left.dimension⟩).trans (left.value x i)⟩

theorem appended {n m k : Nat} (s : Script n m) (t : Script m k) : Extends s (concat s t) := by
  refine ⟨source_le_target t,?_⟩
  intro bits i
  rw [concat_program,Program.concat_eval]
  exact Program.source_preserved (program t) _ i

theorem direct {n : Nat} (wide : Bool) (xs : Formula (Fin n)) (s : PrefixClauses.Result n) :
    Extends s.script (ClausePrograms.run wide xs s).script := by
  induction xs generalizing s with
  | nil => exact refl _
  | cons row rest ih =>
    exact trans (appended s.script (PrefixClauses.emit wide (row.map (liftLiteral s.script))).script)
      (ih (ClausePrograms.step wide s row))

theorem counter {n : Nat} (xs : List (Fin n)) (s : PrefixClauses.Result (pairs n).length) :
    Extends s.script (TourDegreeCounter.run xs s).script := by
  induction xs generalizing s with
  | nil => exact refl _
  | cons u rest ih =>
    exact trans (appended s.script (ExactTwoCounter.compile ((TourDegreeRows.incident u).map
      (liftLiteral s.script))).script) (ih (TourDegreeCounter.step s u))

theorem automatic {n m : Nat} (s : Script (pairs n).length m) (wide : Bool) :
    Extends s (TourDegreeCounter.automatic s wide).script := by
  by_cases choice : TourDegreeCounter.chooseCounter n wide=true
  · have eq : TourDegreeCounter.automatic s wide=TourDegreeCounter.append s := ite_eq_left choice
    rw [eq]
    exact counter (List.finRange n) ⟨m,s⟩
  · have eq : TourDegreeCounter.automatic s wide=TourDegreeRows.append s wide := ite_eq_right choice
    rw [eq]
    exact direct wide (TourDegreeRows.raw n) ⟨m,s⟩

end NPFormal.TourScriptPrefix
