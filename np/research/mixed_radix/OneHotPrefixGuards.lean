import GuardedDecisionPrefix
import NPFormal.CSP.VariableOneHot
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotPrefixGuards
open GadgetSubstitution FunctionalBlocks GuardedPrograms

private theorem plainSubstitution {V : Type} (rs : Formula V) :
    substitute (fun i : V => ⟨i,true⟩) rs=rs := by
  have literal (l : Signed V) : substLiteral (fun i : V => ⟨i,true⟩) l=l := by
    rcases l with ⟨i,b⟩
    cases b <;> rfl
  rw [substitute,show substLiteral (fun i : V => ⟨i,true⟩)=id from funext literal]
  simp

private theorem rawLift {n : Nat} (head : List (Signed (Fin n))) (rs : Formula (Fin n)) :
    OneHotPrograms.lift (TerminalOneHot.raw head).script rs=rs := by
  change rs.map (List.map (Program.liftLiteral (.nil n)))=rs
  have literal (l : Signed (Fin n)) : Program.liftLiteral (.nil n) l=l := by cases l; rfl
  rw [show Program.liftLiteral (.nil n)=id from funext literal]
  simp

def appendRaw {a n : Nat} (base : Script a n) (inputs : Formula (Fin n)) : Script a n :=
  inputs.foldl (fun s row => .constrain s (TerminalOneHot.directRows row)) base

theorem append_program {a n : Nat} (base : Script a n) (inputs : Formula (Fin n)) :
    program (appendRaw base inputs)=program base := by
  induction inputs generalizing base with
  | nil => rfl
  | cons row rest ih =>
    exact ih (.constrain base (TerminalOneHot.directRows row))

theorem append_rows {a n : Nat} (base : Script a n) (inputs : Formula (Fin n)) :
    rows (appendRaw base inputs)=rows base++inputs.flatMap TerminalOneHot.directRows := by
  induction inputs generalizing base with
  | nil => simp [appendRaw]
  | cons row rest ih =>
    simp only [appendRaw,List.foldl_cons]
    rw [show rest.foldl _ (.constrain base (TerminalOneHot.directRows row)) =
      appendRaw (.constrain base (TerminalOneHot.directRows row)) rest from rfl,ih]
    simp [rows,List.append_assoc]

private theorem concat_append {a b n : Nat} (first : Script a b) (second : Script b n)
    (inputs : Formula (Fin n)) :
    concat first (appendRaw second inputs)=appendRaw (concat first second) inputs := by
  induction inputs generalizing second with
  | nil => rfl
  | cons row rest ih => exact ih (.constrain second (TerminalOneHot.directRows row))

theorem sequence_raw {n : Nat} (inputs : Formula (Fin n)) :
    VariableOneHot.sequence (fun _ => false) inputs = ⟨n,appendRaw (.pure (.nil n)) inputs⟩ := by
  induction inputs with
  | nil => rw [VariableOneHot.sequence]; rfl
  | cons row rest ih =>
    rw [VariableOneHot.sequence]
    change (let next := VariableOneHot.sequence (fun _ => false) (OneHotPrograms.lift (TerminalOneHot.raw row).script rest)
            (⟨next.dimension,concat (TerminalOneHot.raw row).script next.script⟩ : PrefixClauses.Result n))=_
    rw [rawLift]
    change (fun next : PrefixClauses.Result n =>
      (⟨next.dimension,concat (TerminalOneHot.raw row).script next.script⟩ : PrefixClauses.Result n))
      (VariableOneHot.sequence (fun _ => false) rest)=_
    rw [ih]
    change (⟨n,concat (TerminalOneHot.raw row).script (appendRaw (.pure (.nil n)) rest)⟩ : PrefixClauses.Result n)=_
    rw [concat_append]
    rfl

theorem raw_tape {n : Nat} (inputs assertions : Formula (Fin n)) :
    output (sourceConstraints (VariableOneHot.sequence (fun _ => false) inputs).script assertions)=
      FiniteCNF.formula n (inputs.flatMap TerminalOneHot.directRows++assertions) := by
  rw [sequence_raw]
  change FiniteCNF.formula n (rows (appendRaw (.pure (.nil n)) inputs) ++
    substitute (fun i => Program.liftLiteral (program (appendRaw (.pure (.nil n)) inputs)) ⟨i,true⟩) assertions)=_
  rw [append_rows,append_program]
  simpa only [program,rows,Program.rows,List.nil_append,Program.liftLiteral,Program.sourceIndex] using congrArg
    (fun cs => FiniteCNF.formula n (inputs.flatMap TerminalOneHot.directRows ++ cs))
    (plainSubstitution assertions)

theorem direct_rows {n : Nat} (entries : List (Signed (Fin n))) :
    TerminalOneHot.directRows entries=entries ::
      (PermutationMatrix.pairs entries.length).map (fun (i,j) => [(entries.get i).neg,(entries.get j).neg]) := by
  simp only [TerminalOneHot.directRows,PermutationMatrix.oneRows,substitute,List.map_cons,List.map_map,Function.comp_def]
  congr 1
  · simp only [substLiteral,ite_true,id_eq]
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem

theorem guarded_rows {n : Nat} (inputs assertions : Formula (Fin n))
    (short : ∀ c∈assertions,c.length≤3) :
    GuardedDecisionPrefix.Guard (FiniteCNF.formula n
      (inputs.flatMap TerminalOneHot.directRows++assertions)) := by
  intro a good row present wide
  let w := PalomarBridge.restrict n a
  let tape := inputs.flatMap TerminalOneHot.directRows++assertions
  have sat : evaluate .cnf tape w = true :=
    (FiniteCNF.formula_semantics n tape w).mp ((PalomarBridge.eval_iff _ a).mp good)
  change row∈(FiniteCNF.formula n tape).clauses.map (List.map PalomarBridge.literal) at present
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp present
  obtain ⟨original,existsRow,rfl⟩ := List.mem_map.mp mem
  have len : 3<original.length := by
    change 3<((original.map (fun x => (⟨x.var,x.positive⟩ : Literal n))).map PalomarBridge.literal).length at wide
    rw [List.length_map,List.length_map] at wide
    exact wide
  have form : ∃ ls∈inputs, original=ls := by
    rcases List.mem_append.mp existsRow with tagged | assertion
    · obtain ⟨ls,belongs,hit⟩ := List.mem_flatMap.mp tagged
      rw [direct_rows] at hit
      rcases List.mem_cons.mp hit with same | small
      · exact ⟨ls,belongs,same⟩
      · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp small
        contradiction
    · exact False.elim (Nat.not_lt_of_ge (short _ assertion) len)
  obtain ⟨ls,belongs,same⟩ := form
  subst original
  have localSat : valid (TerminalOneHot.raw ls).script w=true := by
    change evaluate .cnf (TerminalOneHot.directRows ls) w=true
    exact List.all_eq_true.mpr (fun clause mem =>
      List.all_eq_true.mp sat clause (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ls,belongs,mem⟩)))
  rw [TerminalOneHot.raw_valid] at localSat
  have one := of_decide_eq_true localSat
  have literal (x : Signed (Fin n)) :
      Complexity.SAT.evalLiteral a (PalomarBridge.literal ⟨x.var,x.positive⟩)=x.eval w := by
    rcases x with ⟨i,sign⟩
    cases sign <;> rfl
  exact Nat.le_of_eq (by
    change GuardedDecisionPrefix.active a
      ((ls.map (fun x => (⟨x.var,x.positive⟩ : Literal n))).map PalomarBridge.literal)=1
    simpa only [GuardedDecisionPrefix.active,List.map_map,Function.comp_def,literal] using one)

end NPFormal.OneHotPrefixGuards
