import NPFormal.PrefixClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ClausePrograms
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def initial (n : Nat) : PrefixClauses.Result n := ⟨n,.pure (.nil n)⟩

def step {n : Nat} (widthThree : Bool) (state : PrefixClauses.Result n)
    (row : List (Signed (Fin n))) : PrefixClauses.Result n :=
  let next := PrefixClauses.emit widthThree (row.map (liftLiteral state.script))
  ⟨next.dimension,concat state.script next.script⟩

def run {n : Nat} (widthThree : Bool) : Formula (Fin n) → PrefixClauses.Result n → PrefixClauses.Result n
  | [],state => state
  | row::rest,state => run widthThree rest (step widthThree state row)

def compile {n : Nat} (widthThree : Bool) (rows : Formula (Fin n)) : PrefixClauses.Result n :=
  run widthThree rows (initial n)

theorem step_valid {n : Nat} (widthThree : Bool) (state : PrefixClauses.Result n)
    (row : List (Signed (Fin n))) (w : Fin n → Bool) : valid (step widthThree state row).script w=
      (valid state.script w && row.any (fun l => l.eval w)) := by
  change valid (concat state.script (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).script) w=_
  rw [concat_valid,PrefixClauses.emit_valid]
  simp [List.any_map,Function.comp_def,liftLiteral_eval]

theorem run_valid {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) (state : PrefixClauses.Result n)
    (w : Fin n → Bool) : valid (run widthThree clauses state).script w=
      (valid state.script w && evaluate .cnf clauses w) := by
  induction clauses generalizing state with
  | nil => simp [run,evaluate]
  | cons row rest ih => simp [run,ih,step_valid,evaluate,rowTruth,Bool.and_assoc,List.any_map,Function.comp_def]

theorem compile_valid {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) (w : Fin n → Bool) :
    valid (compile widthThree clauses).script w=evaluate .cnf clauses w := by
  change valid (run widthThree clauses (initial n)).script w=_
  rw [run_valid]
  rfl

def helpers {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) : Nat :=
  (clauses.map (PrefixClauses.extras widthThree)).sum

theorem step_parameters {n : Nat} (widthThree : Bool) (state : PrefixClauses.Result n)
    (row : List (Signed (Fin n))) :
    (step widthThree state row).dimension=state.dimension+PrefixClauses.extras widthThree row ∧
    (rows (step widthThree state row).script).length=(rows state.script).length+1+3*PrefixClauses.extras widthThree row ∧
    ((rows (step widthThree state row).script).map List.length).sum=
      ((rows state.script).map List.length).sum+row.length+6*PrefixClauses.extras widthThree row := by
  have sizes := PrefixClauses.emit_parameters widthThree (row.map (liftLiteral state.script))
  have costs := concat_parameters state.script (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).script
  simp only [PrefixClauses.extras,List.length_map] at sizes
  change (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).dimension=_ ∧ _
  change (rows (step widthThree state row).script).length=_ ∧
    ((rows (step widthThree state row).script).map List.length).sum=_ at costs
  simp only [PrefixClauses.extras]
  omega

theorem run_parameters {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) (state : PrefixClauses.Result n) :
    (run widthThree clauses state).dimension=state.dimension+helpers widthThree clauses ∧
    (rows (run widthThree clauses state).script).length=(rows state.script).length+clauses.length+3*helpers widthThree clauses ∧
    ((rows (run widthThree clauses state).script).map List.length).sum=
      ((rows state.script).map List.length).sum+(clauses.map List.length).sum+6*helpers widthThree clauses := by
  induction clauses generalizing state with
  | nil => simp [run,helpers]
  | cons row rest ih =>
    have first := step_parameters widthThree state row
    have later := ih (step widthThree state row)
    simp only [run,helpers,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    change (run widthThree rest (step widthThree state row)).dimension=_ ∧ _
    dsimp only [helpers] at first later
    omega

theorem parameters {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) :
    (compile widthThree clauses).dimension=n+helpers widthThree clauses ∧
    (rows (compile widthThree clauses).script).length=clauses.length+3*helpers widthThree clauses ∧
    ((rows (compile widthThree clauses).script).map List.length).sum=
      (clauses.map List.length).sum+6*helpers widthThree clauses := by
  simpa [compile,initial,rows,Program.rows] using run_parameters widthThree clauses (initial n)

theorem run_bounded {n : Nat} (clauses : Formula (Fin n)) (state : PrefixClauses.Result n)
    (prior : Bounded state.script 3) : Bounded (run true clauses state).script 3 := by
  induction clauses generalizing state with
  | nil => exact prior
  | cons row rest ih =>
    exact ih (step true state row) (concat_bounded state.script
      (PrefixClauses.compile (row.map (liftLiteral state.script))).script 3 prior (PrefixClauses.bounded _))

theorem bounded {n : Nat} (clauses : Formula (Fin n)) : Bounded (compile true clauses).script 3 :=
  run_bounded clauses (initial n) trivial

def maximum {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) : Nat :=
  ((clauses.map (fun row => if widthThree then min 3 row.length else row.length))).foldr Nat.max 0

theorem run_width {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) (state : PrefixClauses.Result n) :
    ClauseCosts.width (rows (run widthThree clauses state).script)=
      Nat.max (ClauseCosts.width (rows state.script)) (maximum widthThree clauses) := by
  induction clauses generalizing state with
  | nil => simp [run,maximum]
  | cons row rest ih =>
    rw [run,ih]
    have first : ClauseCosts.width (rows (step widthThree state row).script)=
        Nat.max (ClauseCosts.width (rows state.script)) (if widthThree then min 3 row.length else row.length) := by
      change ClauseCosts.width (rows (concat state.script
        (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).script))=_
      rw [concat_width,PrefixClauses.emit_width]
      simp only [List.length_map]
    rw [first]
    simp only [maximum,List.map_cons,List.foldr_cons,Nat.max_assoc]

theorem compile_width {n : Nat} (widthThree : Bool) (clauses : Formula (Fin n)) :
    ClauseCosts.width (rows (compile widthThree clauses).script)=maximum widthThree clauses := by
  have result := run_width widthThree clauses (initial n)
  simpa [compile,initial,rows,Program.rows,ClauseCosts.width] using result

end NPFormal.ClausePrograms
