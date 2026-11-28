import NPFormal.CSP.TableLabels
import NPFormal.CSP.TableScript
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CSPCNF
open FiniteDomainTables GadgetSubstitution OneHotTables TableLabels

def bad (p : Instance) : Bool :=
  (List.finRange p.n).any (fun i => (p.domain i).isEmpty) || p.tables.any (fun t => t.tuples.isEmpty)

theorem bad_impossible (p : Instance) (early : bad p=true) (w : Solutions problem p) : False := by
  simp only [bad,Bool.or_eq_true] at early
  rcases early with domain|table
  · obtain ⟨i,_,zero⟩ := List.any_eq_true.mp domain
    have belongs := w.property.1 i
    rw [List.isEmpty_iff.mp zero] at belongs
    exact List.not_mem_nil belongs
  · obtain ⟨t,found,zero⟩ := List.any_eq_true.mp table
    have belongs := w.property.2 t found
    rw [List.isEmpty_iff.mp zero] at belongs
    exact List.not_mem_nil belongs

theorem table_not_empty (p : Instance) (live : bad p=false) (t : Table p.n)
    (found : t∈p.tables) : t.tuples ≠ [] := by
  intro empty
  have trueTable : p.tables.any (fun t => t.tuples.isEmpty)=true :=
    List.any_eq_true.mpr ⟨t,found,by simp [empty]⟩
  unfold bad at live
  rw [trueTable,Bool.or_true] at live
  contradiction

def nonemptyTerm {n : Nat} (row : List (Signed (Fin n))) (positive : 0<row.length) : TableSupports.Term n :=
  match row with
  | a::tail => (a,tail)
  | [] => False.elim (Nat.not_lt_zero _ positive)

theorem term_matches {n : Nat} (w : Fin n → Bool) (row : List (Signed (Fin n)))
    (positive : 0<row.length) :
    TableSupports.truth (nonemptyTerm row positive) w=row.all (fun l => l.eval w) := by
  cases row with
  | nil => exact False.elim (Nat.not_lt_zero _ positive)
  | cons a tail => rfl

theorem term_length {n : Nat} (row : List (Signed (Fin n))) (positive : 0<row.length) :
    (nonemptyTerm row positive).2.length=row.length-1 := by
  cases row with
  | nil => exact False.elim (Nat.not_lt_zero _ positive)
  | cons a tail => simp [nonemptyTerm]

def terms (p : Instance) (t : Table p.n) (legal : ∀ row∈t.tuples,Legal p t row)
    (positive : 0<t.scope.length) : List (TableSupports.Term (dimension p)) :=
  t.tuples.pmap (fun row valid =>
    nonemptyTerm (rowLiterals p t row valid) (by rw [row_literals_length]; exact positive)) legal

theorem terms_cost (p : Instance) (t : Table p.n) (legal : ∀ row∈t.tuples,Legal p t row)
    (positive : 0<t.scope.length) :
    (terms p t legal positive).length=t.tuples.length ∧
      TableSupports.gates (terms p t legal positive)=t.tuples.length*(t.scope.length-1) := by
  have count : (terms p t legal positive).length=t.tuples.length := by
    unfold terms
    rw [List.length_pmap]
  have allLengths :
      ((terms p t legal positive).map (fun term => term.2.length))=
        List.replicate (terms p t legal positive).length (t.scope.length-1) := by
    apply List.map_eq_replicate_iff.mpr
    intro term member
    obtain ⟨row,present,rfl⟩ := List.mem_pmap.mp member
    rw [term_length,row_literals_length]
  refine ⟨count,?_⟩
  rw [TableSupports.gates,allLengths,List.sum_replicate_nat,count]

theorem terms_match (p : Instance) (t : Table p.n) (legal : ∀ row∈t.tuples,Legal p t row)
    (positive : 0<t.scope.length) (w : {w // InDomains p w}) :
    (terms p t legal positive).any (fun term => TableSupports.truth term ((words p).encode w).val)=true ↔
      t.scope.map w.val∈t.tuples := by
  constructor
  · intro passes
    obtain ⟨term,found,yes⟩ := List.any_eq_true.mp passes
    obtain ⟨row,member,rfl⟩ := List.mem_pmap.mp found
    rw [term_matches] at yes
    have same := (row_matches p t row (legal row member) w).mp yes
    exact same ▸ member
  · intro member
    let row := t.scope.map w.val
    let rowLegal := legal row member
    let ls := rowLiterals p t row rowLegal
    have size : 0<ls.length := by simpa only [ls,row_literals_length] using positive
    refine List.any_eq_true.mpr ⟨nonemptyTerm ls size,List.mem_pmap.mpr ⟨row,member,rfl⟩,?_⟩
    exact (term_matches _ ls size).trans ((row_matches p t row rowLegal w).mpr rfl)

def tableJobs (p : Instance) (t : Table p.n) (legal : ∀ row∈t.tuples,Legal p t row) :
    List (TableScript.Job (dimension p)) :=
  if t.tuples.length=combinations p t then [] else
    if positive : 0<t.scope.length then [.supports (terms p t legal positive)] else []

theorem zero_scope (p : Instance) (t : Table p.n) (legal : ∀ row∈t.tuples,Legal p t row)
    (nonempty : t.tuples≠[]) (zero : t.scope.length=0) (w : Fin p.n → Nat) :
    t.scope.map w∈t.tuples := by
  obtain ⟨row,member⟩ := List.exists_mem_of_ne_nil t.tuples nonempty
  have emptyRow := List.length_eq_zero_iff.mp ((legal row member).shape.trans zero)
  have emptyScope := List.length_eq_zero_iff.mp zero
  rw [emptyScope,List.map_nil,← emptyRow]
  exact member

theorem table_jobs_correct (p : Instance) (t : Table p.n) (legal : ∀ row∈t.tuples,Legal p t row)
    (unique : t.tuples.Nodup) (nonempty : t.tuples≠[]) (w : {w // InDomains p w}) :
    (tableJobs p t legal).all (TableScript.truth ((words p).encode w).val)=true ↔
      t.scope.map w.val∈t.tuples := by
  by_cases full : t.tuples.length=combinations p t
  · simp only [tableJobs,full,ite_true,List.all_nil,true_iff]
    exact full_table p t unique legal full w
  · by_cases wide : 0<t.scope.length
    · simp only [tableJobs,full,ite_false,dite_eq_left wide,List.all_cons,List.all_nil,Bool.and_true,
        TableScript.truth]
      exact terms_match p t legal wide w
    · simp only [tableJobs,full,ite_false,dite_eq_right wide,List.all_nil,true_iff]
      exact zero_scope p t legal nonempty (Nat.eq_zero_of_not_pos wide) w.val

def domainJobs (p : Instance) : List (TableScript.Job (dimension p)) :=
  (baseRows p).map TableScript.Job.clause

def constraintJobs (p : Instance) (legal : WellTyped p) : List (TableScript.Job (dimension p)) :=
  p.tables.attach.flatMap (fun t => tableJobs p t.val (legal t.val t.property))

def jobs (p : Instance) (legal : WellTyped p) : List (TableScript.Job (dimension p)) :=
  domainJobs p ++ constraintJobs p legal

theorem domain_check (p : Instance) (a : Fin (dimension p) → Bool) :
    (domainJobs p).all (TableScript.truth a)=true ↔
      ∀ i,PermutationMatrix.ExactlyOne (fun j => a (position p i j)) := by
  simpa only [domainJobs,List.all_map,Function.comp_def,TableScript.truth,evaluate,rowTruth,List.any_map,id_eq] using
    base_valid p a

theorem constraint_check (p : Instance) (typed : WellTyped p) (normal : HiddenTableLayout.Normalized p)
    (live : bad p=false) (w : {w // InDomains p w}) :
    (constraintJobs p typed).all (TableScript.truth ((words p).encode w).val)=true ↔ InTables p w.val := by
  rw [constraintJobs,List.all_flatMap,List.all_eq_true]
  constructor
  · intro checked t member
    exact (table_jobs_correct p t (typed t member) (normal t member).2.1
      (table_not_empty p live t member) w).mp (checked ⟨t,member⟩ (List.mem_attach _ _))
  · intro holds t _
    exact (table_jobs_correct p t.val (typed t.val t.property) (normal t.val t.property).2.1
      (table_not_empty p live t.val t.property) w).mpr (holds t.val t.property)

def sourceBase (p : Instance) (typed : WellTyped p) (normal : HiddenTableLayout.Normalized p)
    (live : bad p=false) :
    WitnessEquiv (Solutions problem p) {a : Fin (dimension p) → Bool //
      (jobs p typed).all (TableScript.truth a)=true} where
  encode w :=
    let a := (words p).encode ⟨w.val,w.property.1⟩
    ⟨a.val,by
      rw [jobs,List.all_append,Bool.and_eq_true]
      exact ⟨(domain_check p _).mpr a.property,
        (constraint_check p typed normal live ⟨w.val,w.property.1⟩).mpr w.property.2⟩⟩
  decode a := by
    have tests : (domainJobs p).all (TableScript.truth a.val)=true ∧
        (constraintJobs p typed).all (TableScript.truth a.val)=true := by
      simpa only [jobs,List.all_append,Bool.and_eq_true] using a.property
    let base : view p := ⟨a.val,(domain_check p _).mp tests.1⟩
    let w := (words p).decode base
    have constraints := tests.2
    have same : ((words p).encode w).val=a.val :=
      congrArg (fun x : view p => x.val) ((words p).encode_decode base)
    have valid := (constraint_check p typed normal live w).mp (by simpa only [same] using constraints)
    exact ⟨w.val,w.property,valid⟩
  decode_encode w := by
    apply Subtype.ext
    exact congrArg (fun d : {w // InDomains p w} => d.val)
      ((words p).decode_encode ⟨w.val,w.property.1⟩)
  encode_decode a := by
    apply Subtype.ext
    exact congrArg (fun d : view p => d.val) ((words p).encode_decode _)

def script (widthThree : Bool) (p : Instance) (typed : WellTyped p) :
    PrefixClauses.Result (dimension p) := TableScript.compile widthThree (jobs p typed)

def liveOutput (widthThree : Bool) (p : Instance) (typed : WellTyped p) : CNF :=
  GuardedPrograms.output (script widthThree p typed).script

def liveWitnesses (widthThree : Bool) (p : Instance) (typed : WellTyped p)
    (normal : HiddenTableLayout.Normalized p) (live : bad p=false) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (liveOutput widthThree p typed)) :=
  (sourceBase p typed normal live).trans
    (((WitnessEquiv.refl _).restrict _ _ (fun a => by
      change _ ↔ GuardedPrograms.valid (script widthThree p typed).script a=true
      rw [script,TableScript.compile_valid])).trans
      (MemoizedPrograms.cachedWitnesses (script widthThree p typed).script))

def falseCNF : CNF := ⟨0,[[]]⟩

theorem false_impossible (w : Solutions satProblem falseCNF) : False := by
  have impossible := (PalomarBridge.satisfied_iff_all falseCNF w.val).mp w.property
  cases impossible

def output (widthThree : Bool) (p : Instance) (typed : WellTyped p) : CNF :=
  if bad p then falseCNF else liveOutput widthThree p typed

theorem output_parameters (widthThree : Bool) (p : Instance) (typed : WellTyped p) :
    let c := TableScript.total widthThree (jobs p typed)
    let z := output widthThree p typed
    (z.n,z.clauses.length,(z.clauses.map List.length).sum)=
      if bad p then (0,1,0) else (dimension p+c.helpers,c.clauses,c.occurrences) := by
  unfold output
  split
  · rfl
  · have schedule := TableScript.compile_shape widthThree (jobs p typed)
    have encoded := FiniteCNF.formula_parameters (script widthThree p typed).dimension
      (GuardedPrograms.rows (script widthThree p typed).script)
    simp only [liveOutput,GuardedPrograms.output,encoded.1,encoded.2.1,encoded.2.2]
    simp only [script,schedule.1,schedule.2.1,schedule.2.2]

def witnesses (widthThree : Bool) (p : Instance) (typed : WellTyped p)
    (normal : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (output widthThree p typed)) := by
  unfold output
  cases outcome : bad p
  · simpa only [outcome,Bool.false_eq_true,ite_false] using liveWitnesses widthThree p typed normal outcome
  · simp only [outcome,ite_true]
    exact ⟨fun w => False.elim (bad_impossible p outcome w),
      fun w => False.elim (false_impossible w),fun w => False.elim (bad_impossible p outcome w),
      fun w => False.elim (false_impossible w)⟩

theorem narrow (p : Instance) (typed : WellTyped p) :
    ∀ row∈(output true p typed).clauses,row.length≤3 := by
  cases mode : bad p
  · rw [show output true p typed=liveOutput true p typed by simp [output,mode]]
    intro row included
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp included
    have width := GuardedPrograms.width (script true p typed).script 3 (TableScript.compile_width _)
    change (c.map (fun l => (⟨l.var,l.positive⟩ : Literal (script true p typed).dimension))).length≤3
    rw [List.length_map]
    exact width c member
  · rw [show output true p typed=falseCNF by simp [output,mode]]
    intro row included
    have empty : row=[] := List.mem_singleton.mp included
    subst row
    decide

def problemOf (P : Problem) (view : P.Instance → Instance) : Problem where
  Instance := {p : P.Instance // WellTyped (view p)}
  Witness p := P.Witness p.val
  valid p w := P.valid p.val w

def finiteProblem : Problem :=
  problemOf TableEndpoints.finiteProblem (fun p => p.val)

def binaryProblem : Problem :=
  problemOf TableEndpoints.binaryProblem (fun p => p.val.val)

def finiteSAT : ParsimoniousReduction finiteProblem satProblem where
  map p := output false p.val.val p.property
  witnesses p := witnesses false p.val.val p.property p.val.property

def finite3SAT : ParsimoniousReduction finiteProblem NumericRoutes.threeSatProblem where
  map p := ⟨output true p.val.val p.property,narrow p.val.val p.property⟩
  witnesses p := witnesses true p.val.val p.property p.val.property

def binarySAT : ParsimoniousReduction binaryProblem satProblem where
  map p := output false p.val.val.val p.property
  witnesses p := witnesses false p.val.val.val p.property p.val.val.property

def binary3SAT : ParsimoniousReduction binaryProblem NumericRoutes.threeSatProblem where
  map p := ⟨output true p.val.val.val p.property,narrow p.val.val.val p.property⟩
  witnesses p := witnesses true p.val.val.val p.property p.val.val.property

end NPFormal.CSPCNF
