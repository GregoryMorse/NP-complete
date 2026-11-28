import NPFormal.CSP.TableScript
import NPFormal.BooleanCells
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MultiInputOr
open GadgetSubstitution FunctionalBlocks

def rawRows {n : Nat} (inputs : List (Signed (Fin n))) : Formula (Fin (n+1)) :=
  let out := helper n 1 0
  let retained := inputs.map (signedInput (h:=1))
  (retained ++ [out.neg]) :: retained.map (fun existing => [existing.neg,out])

theorem raw_semantics {n : Nat} (inputs : List (Signed (Fin n))) (x : Fin n → Bool)
    (y : Fin 1 → Bool) :
    evaluate .cnf (rawRows inputs) ((PrivateLayout.join n 1 Bool).encode (x,y))=true ↔
      y=BooleanCells.values (inputs.any (fun l => l.eval x)) := by
  rw [BooleanCells.values_iff]
  cases b : y 0
  · simp [rawRows,evaluate,rowTruth,b,List.any_append,List.any_map,List.all_map,
      Function.comp_def,List.any_eq_false,List.all_eq_true]
  · simp [rawRows,evaluate,rowTruth,b,List.any_append,List.any_map,List.all_map,Function.comp_def]

def raw {n : Nat} (inputs : List (Signed (Fin n))) : Block n 1 where
  rows := rawRows inputs
  values w := BooleanCells.values (inputs.any (fun l => l.eval w))
  correct := raw_semantics inputs

theorem raw_lengths {n : Nat} (inputs : List (Signed (Fin n))) :
    (rawRows inputs).map List.length=(inputs.length+1)::List.replicate inputs.length 2 := by
  simp [rawRows,List.map_map,Function.comp_def,List.map_const']

def lower {n : Nat} (widthThree : Bool) (inputs : List (Signed (Fin n))) : PrefixClauses.Result (n+1) :=
  TableScript.compile widthThree ((rawRows inputs).map TableScript.Job.clause)

theorem lower_valid {n : Nat} (widthThree : Bool) (inputs : List (Signed (Fin n)))
    (w : Fin (n+1) → Bool) :
    GuardedPrograms.valid (lower widthThree inputs).script w=evaluate .cnf (rawRows inputs) w := by
  simp [lower,TableScript.compile_valid,evaluate,List.all_map,Function.comp_def,
    TableScript.truth,rowTruth,List.any_map]

theorem lower_cost {n : Nat} (widthThree : Bool) (inputs : List (Signed (Fin n))) :
    let r := lower widthThree inputs
    let d := inputs.length
    let h := if widthThree then d-2 else 0
    r.dimension = n+1+h ∧ (GuardedPrograms.rows r.script).length=d+1+3*h ∧
      ((GuardedPrograms.rows r.script).map List.length).sum=3*d+1+6*h := by
  let big := inputs.map (signedInput (h:=1)) ++ [(helper n 1 0).neg]
  let little : Formula (Fin (n+1)) := inputs.map (fun l => [(signedInput (h:=1) l).neg,helper n 1 0])
  have secondary (xs : List (Signed (Fin n))) :
      TableScript.total widthThree (xs.map (fun l =>
        .clause [(signedInput (h:=1) l).neg,helper n 1 0]))=⟨0,xs.length,2*xs.length⟩ := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      let prior := tail.map (fun l => TableScript.Job.clause [(signedInput (h:=1) l).neg,helper n 1 0])
      change (TableScript.cost widthThree (.clause [(signedInput (h:=1) head).neg,helper n 1 0])).add
        (TableScript.total widthThree prior)=_
      change TableScript.total widthThree prior=_ at ih
      rw [ih]
      cases widthThree <;>
        simp [TableScript.cost,TableScript.Cost.add,PrefixClauses.extras,Nat.mul_succ,Nat.add_comm] <;> omega
  have head : big.length = inputs.length+1 := by simp [big]
  have form : (rawRows inputs).map TableScript.Job.clause =
      .clause big :: little.map TableScript.Job.clause := by
    simp [rawRows,big,little,List.map_map,Function.comp_def]
  let jobs := (rawRows inputs).map TableScript.Job.clause
  have sizing := TableScript.compile_shape widthThree jobs
  have tot :
      TableScript.total widthThree jobs =
        let d := inputs.length
        let h := if widthThree then d-2 else 0
        ⟨h,d+1+3*h,3*d+1+6*h⟩ := by
    change TableScript.total widthThree ((rawRows inputs).map TableScript.Job.clause)=_
    rw [form]
    have short : TableScript.total widthThree (little.map TableScript.Job.clause)=⟨0,inputs.length,2*inputs.length⟩ := by
      simpa only [little,List.map_map,Function.comp_def] using secondary inputs
    change (TableScript.cost widthThree (.clause big)).add
      (TableScript.total widthThree (little.map TableScript.Job.clause))=_
    rw [short]
    have savings : big.length-3=inputs.length-2 := by omega
    cases widthThree <;> simp [TableScript.cost,TableScript.Cost.add,PrefixClauses.extras,head,savings] <;> omega
  dsimp only at sizing
  rw [tot] at sizing
  exact sizing

end NPFormal.MultiInputOr
