import DeletionProgramScore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBareCycleScore
open DeletionFallbackSelector (Score score)
open DeletionProgramScore (fromWidths cnf_score combine combine_widths)

def rowScore (narrow : Bool) (width : Nat) : Score :=
  if narrow then
    let helpers := width-3
    ⟨width+6*helpers,helpers,1+3*helpers,min width 3⟩
  else ⟨width,0,1,width⟩

def rowScores (narrow : Bool) (widths : List Nat) : Score :=
  widths.foldr (fun w later => combine (rowScore narrow w) later) (fromWidths 0 [])

theorem combine_assoc (a b c : Score) : combine (combine a b) c = combine a (combine b c) := by
  simp [combine,Nat.add_assoc] <;> omega

theorem row_scores_append (narrow : Bool) (left right : List Nat) :
    rowScores narrow (left++right) = combine (rowScores narrow left) (rowScores narrow right) := by
  induction left with
  | nil => simp [rowScores,fromWidths,combine]
  | cons w tail ih =>
    change combine (rowScore narrow w) (rowScores narrow (tail++right)) = _
    rw [ih,← combine_assoc] <;> rfl

def copies (count : Nat) (one : Score) : Score :=
  ⟨count*one.literals,count*one.variables,count*one.clauses,if count=0 then 0 else one.width⟩

theorem copies_eq (narrow : Bool) (size count : Nat) :
    copies count (rowScore narrow size) = rowScores narrow (List.replicate count size) := by
  induction count with
  | zero => simp [copies,rowScores,fromWidths]
  | succ k ih =>
    rw [List.replicate_succ]
    change _ = combine (rowScore narrow size) (rowScores narrow (List.replicate k size))
    rw [← ih]
    cases k <;> simp [copies,combine,Nat.succ_mul,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem plain_rows (widths : List Nat) : rowScores false widths = fromWidths 0 widths := by
  induction widths with
  | nil => rfl
  | cons w tail ih =>
    have here : rowScore false w = fromWidths 0 [w] := by simp [rowScore,fromWidths]
    change combine (rowScore false w) (rowScores false tail) = _
    rw [here,ih,combine_widths] <;> rfl

private theorem split_cost (n : Nat) :
    combine (fromWidths 1 [3,2,2]) (rowScore true (n+3)) = rowScore true (n+4) := by
  have less : n+3-3=n := by omega
  have more : n+4-3=n+1 := by omega
  have width₁ : min (n+3) 3=3 := by omega
  have width₂ : min (n+4) 3=3 := by omega
  simp [rowScore,combine,fromWidths,less,more,width₁,width₂] <;> omega

/-- Fresh prefix lowering has one 3-row and two 2-rows per extra wire.
    The final row has the original width capped at three. -/
theorem flat_row (start : Nat) (row : Complexity.SAT.Clause) :
    fromWidths (FlatCompiler.extra row) ((FlatCompiler.clause start row).map List.length) =
      rowScore true row.length := by
  revert start
  induction row using (measure (fun xs : Complexity.SAT.Clause => xs.length)).wf.induction with
  | h row ih =>
    intro start
    rcases row with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
    · simp [FlatCompiler.clause,FlatCompiler.extra,fromWidths,rowScore]
    · simp [FlatCompiler.clause,FlatCompiler.extra,fromWidths,rowScore]
    · simp [FlatCompiler.clause,FlatCompiler.extra,fromWidths,rowScore]
    · simp [FlatCompiler.clause,FlatCompiler.extra,fromWidths,rowScore]
    · let short := FlatCompiler.positive start::c::d::tail
      have lower : short.length < (a::b::c::d::tail).length := by simp [short]
      have helper : FlatCompiler.extra (a::b::c::d::tail) = 1+FlatCompiler.extra short := by
        simp [FlatCompiler.extra,short]; omega
      have emitted : (FlatCompiler.clause start (a::b::c::d::tail)).map List.length =
          [3,2,2] ++ (FlatCompiler.clause (start+1) short).map List.length := by
        rw [FlatCompiler.clause] <;> rfl
      rw [helper,emitted,← combine_widths,ih short lower (start+1)]
      simpa only [short,List.length_cons] using split_cost tail.length

theorem flat_formula (start : Nat) (rows : Complexity.SAT.CNF) :
    fromWidths (FlatCompiler.auxiliaries rows) ((FlatCompiler.formula start rows).map List.length) =
      rowScores true (rows.map List.length) := by
  induction rows generalizing start with
  | nil => rfl
  | cons row later ih =>
    change fromWidths (FlatCompiler.extra row + FlatCompiler.auxiliaries later)
      ((FlatCompiler.clause start row ++ FlatCompiler.formula (start+FlatCompiler.extra row) later).map List.length) = _
    rw [List.map_append,← combine_widths,flat_row,ih] <;> rfl

theorem prefix_score (f : CNF) :
    combine (fromWidths f.n []) (rowScores true (f.clauses.map List.length)) =
      score (TypedCNF.exactPrefix.map f).val := by
  let raw := FlatCompiler.output f
  let target := (TypedCNF.exactPrefix.map f).val
  have converted : PalomarBridge.formula target = raw.2 := by
    change PalomarBridge.formula (TypedCNF.input raw (FlatCompiler.output_parameters f).2.2.2.2) = raw.2
    rw [TypedCNF.formula_round_trip]
  have targetWidths : target.clauses.map List.length = raw.2.map List.length := by
    rw [← converted]
    simp [PalomarBridge.formula,List.map_map,Function.comp_def]
  have sourceWidths : (PalomarBridge.formula f).map List.length = f.clauses.map List.length := by
    simp [PalomarBridge.formula,List.map_map,Function.comp_def]
  have variables : target.n = f.n + FlatCompiler.auxiliaries (PalomarBridge.formula f) := rfl
  rw [← cnf_score, targetWidths, variables]
  change _ = fromWidths _ ((FlatCompiler.formula f.n (PalomarBridge.formula f)).map List.length)
  rw [show (FlatCompiler.formula f.n (PalomarBridge.formula f)).map List.length =
    [] ++ (FlatCompiler.formula f.n (PalomarBridge.formula f)).map List.length from rfl,← combine_widths,
    flat_formula,sourceWidths]

private theorem binomial_zero {s t : Nat} (over : s<t) : SmallOnes.binomial s t = 0 := by
  induction s generalizing t with
  | zero => cases t <;> simp_all [SmallOnes.binomial]
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [SmallOnes.binomial,ih (show s<t by omega),ih (show s<t+1 by omega)]

def budgetRows (s k : Nat) : Nat :=
  if k<s then (DeletionBudgetSelection.binomialRow (k+1) s)[k+1] else 0

theorem budget_rows_eq (s k : Nat) : budgetRows s k = SmallOnes.binomial s (k+1) := by
  unfold budgetRows
  split
  · exact DeletionBudgetSelection.binomial_entry s (k+1) ⟨k+1,by omega⟩
  · exact (binomial_zero (by omega)).symm

theorem direct_widths {s : Nat} (groups : DeletionCyclePrune.Rows s) (k : Nat) :
    (DeletionBudgetAttach.direct groups k).clauses.map List.length =
      List.replicate (budgetRows s k) (k+1) ++ groups.map List.length := by
  have left := DeletionDirectBudget.lengths (DeletionDirectBudget.slots s) k
  rw [show (DeletionDirectBudget.slots s).length=s by simp [DeletionDirectBudget.slots],← budget_rows_eq] at left
  let leftTape : List (List (Literal s)) := (DeletionDirectBudget.output s k).clauses
  let rightTape : List (List (Literal s)) := (FiniteCNF.formula s (DeletionBudgetAttach.rows groups)).clauses
  have leftEq : leftTape.map List.length = List.replicate (budgetRows s k) (k+1) := left
  have rightEq : rightTape.map List.length = groups.map List.length := by
    simp [rightTape,DeletionBudgetAttach.rows,FiniteCNF.formula,List.map_map,Function.comp_def]
  change (leftTape++rightTape).map List.length = _
  rw [List.map_append,leftEq,rightEq]

/-- The uniform direct-bound rows contribute by multiplication, even when
    their explicit inventory would be much larger than the obstruction list. -/
def bareMeasure {s : Nat} (groups : DeletionCyclePrune.Rows s) (k : Nat) (narrow : Bool) : Score :=
  combine (fromWidths s [])
    (combine (copies (budgetRows s k) (rowScore narrow (k+1))) (rowScores narrow (groups.map List.length)))

theorem bare_measure_eq {s : Nat} (groups : DeletionCyclePrune.Rows s) (k : Nat) (narrow : Bool) :
    bareMeasure groups k narrow = score (DeletionCycleAttach.bare groups k narrow) := by
  unfold bareMeasure
  rw [copies_eq,← row_scores_append,← direct_widths]
  cases narrow
  · rw [plain_rows,combine_widths]
    exact cnf_score (DeletionBudgetAttach.direct groups k)
  · exact prefix_score (DeletionBudgetAttach.direct groups k)

end NPFormal.DeletionBareCycleScore
