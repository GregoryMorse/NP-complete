import NPFormal.BooleanCells
import NPFormal.GuardedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PrefixClauses
open GadgetSubstitution FunctionalBlocks GuardedPrograms

structure Result (n : Nat) where
  dimension : Nat
  script : Script n dimension

def raw {n : Nat} (row : List (Signed (Fin n))) : Result n :=
  ⟨n,.constrain (.pure (.nil n)) [row]⟩

/-- The same binary-OR prefix and raw row order used by CircuitCNF.clause. -/
def compile {n : Nat} (row : List (Signed (Fin n))) : Result n :=
  match row with
  | a::b::c::d::tail =>
    let first : Program n (n+1) := .snoc (.nil n) (BooleanCells.disj a b)
    let rest := compile (helper n 1 0::(c::d::tail).map (signedInput (h:=1)))
    ⟨rest.dimension,prepend first rest.script⟩
  | _ => raw row
termination_by row.length
decreasing_by simp

def Specification {n : Nat} (row : List (Signed (Fin n))) (result : Result n) : Prop :=
  (∀ w,valid result.script w=row.any (fun l => l.eval w)) ∧
  result.dimension=n+(row.length-3) ∧
  (rows result.script).length=1+3*(row.length-3) ∧
  ((rows result.script).map List.length).sum=row.length+6*(row.length-3) ∧
  Bounded result.script 3

theorem specification {n : Nat} (row : List (Signed (Fin n))) : Specification row (compile row) := by
  have claim : ∀ size, ∀ n, ∀ row : List (Signed (Fin n)), row.length=size → Specification row (compile row) := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro n row length
      match row with
      | [] => rw [compile] <;> simp [Specification,raw,valid,guards,program,rows,evaluate,rowTruth,Program.eval,Program.rows,Bounded,Program.Bounded]
      | [a] => rw [compile] <;> simp [Specification,raw,valid,guards,program,rows,evaluate,rowTruth,Program.eval,Program.rows,Bounded,Program.Bounded]
      | [a,b] => rw [compile] <;> simp [Specification,raw,valid,guards,program,rows,evaluate,rowTruth,Program.eval,Program.rows,Bounded,Program.Bounded]
      | [a,b,c] => rw [compile] <;> simp [Specification,raw,valid,guards,program,rows,evaluate,rowTruth,Program.eval,Program.rows,Bounded,Program.Bounded]
      | a::b::c::d::tail =>
        rw [compile]
        let first : Program n (n+1) := .snoc (.nil n) (BooleanCells.disj a b)
        let remaining := helper n 1 0::(c::d::tail).map (signedInput (h:=1))
        have restLength : remaining.length=tail.length+3 := by simp [remaining]
        have smaller : remaining.length<size := by simp only [List.length_cons] at length;omega
        have child := ih remaining.length smaller (n+1) remaining rfl
        change Specification remaining (compile remaining) at child
        rcases child with ⟨semantic,dimension,clauses,literals,bound⟩
        change (∀ w,valid (prepend first (compile remaining).script) w=_ ) ∧ _
        refine ⟨?_,?_,?_,?_,prepend_bounded first (compile remaining).script 3 ?_ bound⟩
        · intro w
          rw [prepend_valid,semantic]
          simp [remaining,first,Program.eval,signedInput_extend,helper_extend,BooleanCells.disj,
            BooleanCells.values,List.any_map,Function.comp_def,Bool.or_assoc]
        · change (compile remaining).dimension=n+((a::b::c::d::tail).length-3)
          rw [restLength] at dimension
          simp only [List.length_cons]
          omega
        · have cost := (prepend_parameters first (compile remaining).script).1
          change (rows (prepend first (compile remaining).script)).length=1+3*((a::b::c::d::tail).length-3)
          have fixed : Program.clauseCost first=3 := by simp [first,Program.clauseCost,BooleanCells.disj,BooleanCells.orRows]
          rw [fixed,clauses,restLength] at cost
          simp only [List.length_cons]
          omega
        · have cost := (prepend_parameters first (compile remaining).script).2
          change ((rows (prepend first (compile remaining).script)).map List.length).sum=
            (a::b::c::d::tail).length+6*((a::b::c::d::tail).length-3)
          have fixed : Program.occurrenceCost first=7 := by simp [first,Program.occurrenceCost,BooleanCells.disj,BooleanCells.orRows]
          rw [fixed,literals,restLength] at cost
          simp only [List.length_cons]
          omega
        · exact ⟨trivial,(BooleanCells.width a b).2.1⟩
  exact claim row.length n row rfl

theorem valid_eq {n : Nat} (row : List (Signed (Fin n))) (w : Fin n → Bool) :
    valid (compile row).script w=row.any (fun l => l.eval w) := (specification row).1 w

theorem parameters {n : Nat} (row : List (Signed (Fin n))) :
    (compile row).dimension=n+(row.length-3) ∧
    (rows (compile row).script).length=1+3*(row.length-3) ∧
    ((rows (compile row).script).map List.length).sum=row.length+6*(row.length-3) :=
  ⟨(specification row).2.1,(specification row).2.2.1,(specification row).2.2.2.1⟩

theorem bounded {n : Nat} (row : List (Signed (Fin n))) : Bounded (compile row).script 3 :=
  (specification row).2.2.2.2

theorem width_eq {n : Nat} (row : List (Signed (Fin n))) :
    ClauseCosts.width (rows (compile row).script)=min 3 row.length := by
  by_cases large : 3≤row.length
  · have sizes := parameters row
    have expensive : 2*(rows (compile row).script).length<((rows (compile row).script).map List.length).sum := by omega
    simpa only [Nat.min_eq_left large] using ClauseCosts.width_three_of_cost _
      (GuardedPrograms.width (compile row).script 3 (bounded row)) expensive
  · cases row with
    | nil => rw [compile] <;> simp [raw,rows,Program.rows,ClauseCosts.width]
    | cons _ rest =>
      cases rest with
      | nil => rw [compile] <;> simp [raw,rows,Program.rows,ClauseCosts.width]
      | cons _ rest =>
        cases rest with
        | nil => rw [compile] <;> simp [raw,rows,Program.rows,ClauseCosts.width]
        | cons _ _ => simp only [List.length_cons] at large;omega

def emit {n : Nat} (widthThree : Bool) (row : List (Signed (Fin n))) : Result n :=
  if widthThree then compile row else raw row

theorem emit_valid {n : Nat} (widthThree : Bool) (row : List (Signed (Fin n))) (w : Fin n → Bool) :
    valid (emit widthThree row).script w=row.any (fun l => l.eval w) := by
  cases widthThree
  · simp [emit,raw,valid,guards,program,evaluate,rowTruth,Program.eval,List.any_map,Function.comp_def]
  · exact valid_eq row w

def extras {n : Nat} (widthThree : Bool) (row : List (Signed (Fin n))) : Nat :=
  if widthThree then row.length-3 else 0

theorem emit_width {n : Nat} (widthThree : Bool) (row : List (Signed (Fin n))) :
    ClauseCosts.width (rows (emit widthThree row).script)=if widthThree then min 3 row.length else row.length := by
  cases widthThree
  · simp [emit,raw,rows,Program.rows,ClauseCosts.width]
  · exact width_eq row

theorem emit_parameters {n : Nat} (widthThree : Bool) (row : List (Signed (Fin n))) :
    (emit widthThree row).dimension=n+extras widthThree row ∧
    (rows (emit widthThree row).script).length=1+3*extras widthThree row ∧
    ((rows (emit widthThree row).script).map List.length).sum=row.length+6*extras widthThree row := by
  cases widthThree
  · simp [emit,extras,raw,rows,Program.rows]
  · exact parameters row

def ordinaryWitnesses {n : Nat} (widthThree : Bool) (row : List (Signed (Fin n))) :
    WitnessEquiv {w : Fin n → Bool // row.any (fun l => l.eval w)=true}
      (Solutions satProblem (GuardedPrograms.output (emit widthThree row).script)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (emit widthThree row).script w=true
    rw [emit_valid])).trans (GuardedPrograms.ordinaryWitnesses (emit widthThree row).script)

end NPFormal.PrefixClauses
