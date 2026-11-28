import NPFormal.CSP.TableSupports
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableScript
open GadgetSubstitution FunctionalBlocks GuardedPrograms

inductive Job (n : Nat) where
  | clause (row : List (Signed (Fin n)))
  | supports (rows : List (TableSupports.Term n))

def truth {n : Nat} (w : Fin n → Bool) : Job n → Bool
  | .clause row => row.any (fun l => l.eval w)
  | .supports rows => rows.any (fun row => TableSupports.truth row w)

def lift {n N : Nat} (p : Program n N) : Job n → Job N
  | .clause row => .clause (row.map (Program.liftLiteral p))
  | .supports rows => .supports (rows.map (TableSupports.lifted p))

theorem lift_truth {n N : Nat} (p : Program n N) (w : Fin n → Bool) (job : Job n) :
    truth (Program.eval p w) (lift p job)=truth w job := by
  cases job <;> simp [truth,lift,List.any_map,Function.comp_def,TableSupports.lifted_truth]

def emit {n : Nat} (widthThree : Bool) : Job n → PrefixClauses.Result n
  | .clause row => PrefixClauses.emit widthThree row
  | .supports rows => TableSupports.table widthThree rows

theorem emit_valid {n : Nat} (widthThree : Bool) (job : Job n) (w : Fin n → Bool) :
    valid (emit widthThree job).script w=truth w job := by
  cases job with
  | clause row => exact PrefixClauses.emit_valid widthThree row w
  | supports rows => exact TableSupports.table_valid widthThree rows w

/-- Preserve assertion and gate order while lifting later literal IDs across
    earlier functional extensions. -/
def compile (widthThree : Bool) {n : Nat} (jobs : List (Job n)) : PrefixClauses.Result n :=
  match jobs with
  | [] => ⟨n,.pure (.nil n)⟩
  | head::tail =>
    let first := emit widthThree head
    let rest := compile widthThree (tail.map (lift (program first.script)))
    ⟨rest.dimension,concat first.script rest.script⟩
termination_by jobs.length
decreasing_by simp

theorem compile_valid (widthThree : Bool) {n : Nat} (jobs : List (Job n)) (w : Fin n → Bool) :
    valid (compile widthThree jobs).script w=jobs.all (truth w) := by
  match jobs with
  | [] => rw [compile]; rfl
  | job::tail =>
    let a := emit widthThree job
    let rest := tail.map (lift (program a.script))
    have proof := compile_valid widthThree rest (Program.eval (program a.script) w)
    rw [compile]
    change valid (concat a.script (compile widthThree rest).script) w=_
    rw [concat_valid,emit_valid,proof]
    simp [rest,List.all_map,Function.comp_def,lift_truth]
termination_by jobs.length
decreasing_by simp_all [rest]

structure Cost where
  helpers : Nat
  clauses : Nat
  occurrences : Nat

def Cost.add (a b : Cost) : Cost := ⟨a.helpers+b.helpers,a.clauses+b.clauses,a.occurrences+b.occurrences⟩

def cost {n : Nat} (widthThree : Bool) : Job n → Cost
  | .clause row =>
    let extra := PrefixClauses.extras widthThree row
    ⟨extra,1+3*extra,row.length+6*extra⟩
  | .supports rows =>
    let gates := TableSupports.gates rows
    let extra := if widthThree then rows.length-3 else 0
    ⟨gates+extra,3*gates+1+3*extra,7*gates+rows.length+6*extra⟩

def total {n : Nat} (widthThree : Bool) (jobs : List (Job n)) : Cost :=
  jobs.foldr (fun job sum => (cost widthThree job).add sum) ⟨0,0,0⟩

theorem lift_cost {n N : Nat} (widthThree : Bool) (p : Program n N) (job : Job n) :
    cost widthThree (lift p job)=cost widthThree job := by
  cases job <;> simp [cost,lift,PrefixClauses.extras,TableSupports.lifted_gates]

theorem total_lift {n N : Nat} (widthThree : Bool) (p : Program n N) (jobs : List (Job n)) :
    total widthThree (jobs.map (lift p))=total widthThree jobs := by
  induction jobs with
  | nil => rfl
  | cons job tail ih =>
    change (cost widthThree (lift p job)).add (total widthThree (tail.map (lift p)))=
      (cost widthThree job).add (total widthThree tail)
    rw [lift_cost,ih]

theorem emit_shape {n : Nat} (widthThree : Bool) (job : Job n) :
    let r := emit widthThree job
    let c := cost widthThree job
    r.dimension=n+c.helpers ∧ (rows r.script).length=c.clauses ∧
      ((rows r.script).map List.length).sum=c.occurrences := by
  cases job with
  | clause row => exact PrefixClauses.emit_parameters widthThree row
  | supports terms =>
    simpa only [emit,cost,Nat.add_assoc] using TableSupports.table_shape widthThree terms

theorem compile_shape (widthThree : Bool) {n : Nat} (jobs : List (Job n)) :
    let r := compile widthThree jobs
    let c := total widthThree jobs
    r.dimension=n+c.helpers ∧ (rows r.script).length=c.clauses ∧
      ((rows r.script).map List.length).sum=c.occurrences := by
  match jobs with
  | [] => rw [compile]; exact ⟨rfl,rfl,rfl⟩
  | job::tail =>
    let a := emit widthThree job
    let rest := tail.map (lift (program a.script))
    let b := compile widthThree rest
    have left := emit_shape widthThree job
    have right := compile_shape widthThree rest
    have joined := concat_parameters a.script b.script
    have same := total_lift widthThree (program a.script) tail
    change a.dimension=n+(cost widthThree job).helpers ∧
      (rows a.script).length=(cost widthThree job).clauses ∧
      ((rows a.script).map List.length).sum=(cost widthThree job).occurrences at left
    change b.dimension=a.dimension+(total widthThree rest).helpers ∧
      (rows b.script).length=(total widthThree rest).clauses ∧
      ((rows b.script).map List.length).sum=(total widthThree rest).occurrences at right
    change total widthThree rest=total widthThree tail at same
    rw [same] at right
    rw [compile]
    change b.dimension=n+((cost widthThree job).add (total widthThree tail)).helpers ∧
      (rows (concat a.script b.script)).length=((cost widthThree job).add (total widthThree tail)).clauses ∧
      ((rows (concat a.script b.script)).map List.length).sum=
        ((cost widthThree job).add (total widthThree tail)).occurrences
    refine ⟨right.1.trans ?_,joined.1.trans ?_,joined.2.trans ?_⟩
    · rw [left.1]
      exact Nat.add_assoc _ _ _
    · rw [left.2.1,right.2.1]
      rfl
    · rw [left.2.2,right.2.2]
      rfl
termination_by jobs.length
decreasing_by simp_all [rest]

theorem emit_width {n : Nat} (job : Job n) : Bounded (emit true job).script 3 := by
  cases job with
  | clause row => exact PrefixClauses.bounded row
  | supports terms => exact TableSupports.table_width terms

theorem compile_width {n : Nat} (jobs : List (Job n)) : Bounded (compile true jobs).script 3 := by
  match jobs with
  | [] => rw [compile]; trivial
  | job::tail =>
    let a := emit true job
    let rest := tail.map (lift (program a.script))
    have child := compile_width rest
    rw [compile]
    exact concat_bounded a.script (compile true rest).script 3 (emit_width job) child
termination_by jobs.length
decreasing_by simp_all [rest]

end NPFormal.TableScript
