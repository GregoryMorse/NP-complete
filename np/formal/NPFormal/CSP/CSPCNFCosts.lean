import NPFormal.CSP.CSPCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CSPCNFCosts
open FiniteDomainTables GadgetSubstitution OneHotTables TableLabels CSPCNF TableScript

def fold (costs : List Cost) : Cost := costs.foldr Cost.add ⟨0,0,0⟩

theorem total_costs {n : Nat} (narrow : Bool) (jobs : List (Job n)) :
    total narrow jobs=fold (jobs.map (cost narrow)) := by
  induction jobs with
  | nil => rfl
  | cons job tail ih =>
    change (cost narrow job).add (total narrow tail)=(cost narrow job).add (fold _)
    rw [ih]

theorem total_append {n : Nat} (narrow : Bool) (left right : List (Job n)) :
    total narrow (left++right)=(total narrow left).add (total narrow right) := by
  induction left with
  | nil => simp [total,Cost.add]
  | cons head tail ih =>
    change (cost narrow head).add (total narrow (tail++right))=
      ((cost narrow head).add (total narrow tail)).add (total narrow right)
    simp [ih,Cost.add,Nat.add_assoc]

theorem total_flatMap {A : Type} {n : Nat} (narrow : Bool) (build : A → List (Job n)) (xs : List A) :
    total narrow (xs.flatMap build)=fold (xs.map (fun x => total narrow (build x))) := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons,total_append,ih]
    rfl

def overflow (narrow : Bool) (length : Nat) : Nat := if narrow then length-3 else 0

def oneDomain (narrow : Bool) (d : Nat) : Cost :=
  let pairs := d*(d-1)/2
  let extra := overflow narrow d
  ⟨extra,1+pairs+3*extra,d+2*pairs+6*extra⟩

private theorem binary_jobs {A : Type} {n : Nat} (narrow : Bool) (xs : List A)
    (make : A → List (Signed (Fin n))) (binary : ∀ x, (make x).length=2) :
    total narrow (xs.map (fun x => Job.clause (make x)))=⟨0,xs.length,2*xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (cost narrow (.clause (make a))).add (total narrow (xs.map fun x => .clause (make x)))=_
    cases narrow <;> simp [ih,cost,Cost.add,PrefixClauses.extras,binary,Nat.mul_succ,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem domain_cost (narrow : Bool) (p : Instance) (i : Fin p.n) :
    total narrow ((domainRows p i).map Job.clause)=oneDomain narrow (lengths p i) := by
  let d := lengths p i
  let ports := position p i
  let positive : List (Signed (Fin (dimension p))) := (List.finRange d).map (fun j => ⟨ports j,true⟩)
  let excluded := fun pair : Fin d × Fin d => ([⟨ports pair.1,false⟩,⟨ports pair.2,false⟩] :
    List (Signed (Fin (dimension p))))
  simp only [domainRows,PermutationMatrix.oneRows,List.map_cons,List.map_map,Function.comp_def,total,List.foldr_cons]
  change (cost narrow (.clause positive)).add
    (total narrow ((PermutationMatrix.pairs d).map (fun pair => .clause (excluded pair))))=_
  rw [binary_jobs narrow _ excluded (fun _ => rfl),FinitePairCounts.pairs_length]
  cases narrow <;> simp [oneDomain,overflow,Cost.add,cost,PrefixClauses.extras,positive,d,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def oneTable (narrow : Bool) (scope tuples : Nat) : Cost :=
  let gates := tuples*(scope-1)
  let extra := overflow narrow tuples
  ⟨gates+extra,1+3*gates+3*extra,tuples+7*gates+6*extra⟩

def active (p : Instance) (t : Table p.n) : Bool :=
  t.tuples.length != combinations p t && decide (0<t.scope.length)

def tableCost (narrow : Bool) (p : Instance) (t : Table p.n) : Cost :=
  if active p t then oneTable narrow t.scope.length t.tuples.length else ⟨0,0,0⟩

theorem table_cost (narrow : Bool) (p : Instance) (t : Table p.n)
    (legal : ∀ row∈t.tuples,Legal p t row) :
    total narrow (tableJobs p t legal)=tableCost narrow p t := by
  by_cases full : t.tuples.length=combinations p t
  · simp [tableJobs,tableCost,active,full,total]
  · by_cases nonempty : 0<t.scope.length
    · have used := terms_cost p t legal nonempty
      simp [tableJobs,tableCost,active,full,nonempty,total,cost,Cost.add,oneTable,overflow,
        used.1,used.2,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · simp [tableJobs,tableCost,active,full,nonempty,total]

def sourceCost (narrow : Bool) (p : Instance) : Cost :=
  (fold ((List.finRange p.n).map (fun i => oneDomain narrow (lengths p i)))).add
    (fold (p.tables.map (tableCost narrow p)))

theorem source_cost (narrow : Bool) (p : Instance) (legal : WellTyped p) :
    total narrow (CSPCNF.jobs p legal)=sourceCost narrow p := by
  rw [CSPCNF.jobs,total_append]
  simp only [domainJobs,baseRows,List.map_flatMap]
  change (total narrow ((List.finRange p.n).flatMap (fun i => (domainRows p i).map .clause))).add
    (total narrow (constraintJobs p legal))=_
  rw [total_flatMap,constraintJobs,total_flatMap]
  simp only [sourceCost,domain_cost,table_cost]
  have released : p.tables.attach.map (fun t => tableCost narrow p t.val)=p.tables.map (tableCost narrow p) := by
    change p.tables.attach.map (tableCost narrow p ∘ Subtype.val)=_
    rw [← List.map_map,List.attach_map_subtype_val]
  rw [released]

theorem declared (n : Nat) (d : Fin n → Nat) :
    SequentialSlots.size n d=((List.finRange n).map d).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [SequentialSlots.size,List.finRange_succ,List.map_map,Function.comp_def,ih]

theorem output_source_parameters (narrow : Bool) (p : Instance) (legal : WellTyped p) :
    let q := output narrow p legal
    let d := ((List.finRange p.n).map (fun i => lengths p i)).sum
    let c := sourceCost narrow p
    (q.n,q.clauses.length,(q.clauses.map List.length).sum)=
      if bad p then (0,1,0) else (d+c.helpers,c.clauses,c.occurrences) := by
  have layout := output_parameters narrow p legal
  dsimp only at layout
  rw [source_cost narrow p legal] at layout
  simpa only [dimension,declared] using layout

end NPFormal.CSPCNFCosts
