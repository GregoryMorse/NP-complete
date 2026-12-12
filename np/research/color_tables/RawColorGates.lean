import CircuitCosts
import NPFormal.ConstantComparison
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RawColorGates
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open CircuitCosts (Cost zero Shape shape_append orCost or_shape)

abbrev Wire (n : Nat) := Signed (Fin n)
abbrev Pairs (n : Nat) := List (Wire n × Wire n)

def xorCost (n : Nat) : Cost := ⟨n,4*n,12*n⟩

structure Parities {n : Nat} (pairs : Pairs n) where
  dim : Nat
  program : Program n dim
  outputs : List (Wire dim)
  length_eq : outputs.length=pairs.length
  truth : ∀ w,outputs.map (fun x => x.eval (program.eval w)) =
    pairs.map (fun (l,r) => l.eval w != r.eval w)
  shape : Shape program (xorCost pairs.length)
  narrow : Program.Bounded program 3

/-- Every requested parity has a fresh wire. Its references keep their input order. -/
def parities {n : Nat} (pairs : Pairs n) : Parities pairs := by
  cases pairs with
  | nil => exact ⟨n,.nil n,[],rfl,fun _ => rfl,by simp [xorCost,Shape,Program.clauseCost,Program.occurrenceCost],trivial⟩
  | cons pair rest =>
    let cell := BooleanCells.xor pair.1 pair.2
    let first : Program n (n+1) := .snoc (.nil n) cell
    let lifted := rest.map (fun (a,b) => (signedInput (h:=1) a,signedInput (h:=1) b))
    let tail := parities lifted
    refine ⟨tail.dim,first.concat tail.program,tail.program.liftLiteral (helper n 1 0)::tail.outputs,
      ?_,?_,?_,Program.concat_bounded _ _ 3 ⟨trivial,(BooleanCells.width pair.1 pair.2).2.2⟩ tail.narrow⟩
    · simp [tail.length_eq,lifted]
    · intro w
      rw [Program.concat_eval,List.map_cons,Program.liftLiteral_eval,tail.truth]
      change (helper n 1 0).eval (extend cell w) :: _ = _
      simp [helper_extend,cell,BooleanCells.xor,BooleanCells.values,lifted,List.map_map,Function.comp_def,
        signedInput_extend,first,Program.eval]
    · have h : Shape first (xorCost 1) := by
        simp [first,cell,xorCost,Shape,Program.clauseCost,Program.occurrenceCost,BooleanCells.xor,BooleanCells.xorRows]
      have all := shape_append _ _ _ _ h tail.shape
      have sizes : (xorCost 1).add (xorCost lifted.length) = xorCost (pair::rest).length := by
        simp [xorCost,lifted,TableScript.Cost.add]
        constructor <;> omega
      exact sizes ▸ all
termination_by pairs.length
decreasing_by simp [lifted]

structure Check (n : Nat) (narrow : Bool) (test : (Fin n → Bool) → Bool) (cost : Cost) where
  dim : Nat
  script : Script n dim
  test_eq : ∀ a,valid script a=test a
  sizes : dim=n+cost.helpers ∧ (rows script).length=cost.clauses ∧
    ((rows script).map List.length).sum=cost.occurrences
  width : narrow=true → Bounded script 3

def edgeCost (narrow : Bool) (width : Nat) : Cost :=
  ((xorCost width).add (orCost narrow width)).add ⟨0,1,1⟩

/-- XOR the corresponding bits, define their OR, and assert its output. -/
def edge {n : Nat} (narrow : Bool) (pairs : Pairs n) :
    Check n narrow (fun w => pairs.any (fun (a,b) => a.eval w != b.eval w)) (edgeCost narrow pairs.length) := by
  let parity := parities pairs
  let disj := CircuitGateBlocks.orGate narrow parity.outputs
  let gates := Program.concat parity.program disj.program
  let script : Script n disj.dim := .constrain (.pure gates) [[disj.output]]
  refine ⟨disj.dim,script,?_,?_,?_⟩
  · intro w
    change (valid (.constrain (.pure gates) [[disj.output]]) w)=_
    rw [constrain_valid]
    change (true && evaluate .cnf [[disj.output]] (gates.eval w))=_
    simp only [evaluate,rowTruth,List.all_cons,List.all_nil,List.map_cons,List.map_nil,List.any_cons,
      List.any_nil,id_eq,Bool.or_false,Bool.and_true,Bool.true_and]
    change disj.output.eval (gates.eval w)=_
    rw [show gates.eval w=disj.program.eval (parity.program.eval w) from Program.concat_eval ..]
    calc
      _ = parity.outputs.any (fun l => l.eval (parity.program.eval w)) :=
        CircuitGateBlocks.or_value narrow parity.outputs (parity.program.eval w)
      _ = ((parity.outputs.map (fun l => l.eval (parity.program.eval w))).any id) := by
        simp [List.any_map,Function.comp_def]
      _ = _ := by rw [parity.truth]; simp [List.any_map,Function.comp_def]
  · have summed := or_shape narrow parity.outputs
    rw [parity.length_eq] at summed
    have shape := shape_append _ _ _ _ parity.shape summed
    have old := Program.parameters gates
    change disj.dim=n+(edgeCost narrow pairs.length).helpers ∧
      (Program.rows gates++[[disj.output]]).length=(edgeCost narrow pairs.length).clauses ∧
      ((Program.rows gates++[[disj.output]]).map List.length).sum=(edgeCost narrow pairs.length).occurrences
    let c := (xorCost pairs.length).add (orCost narrow pairs.length)
    have counts : disj.dim=n+c.helpers ∧ gates.clauseCost=c.clauses ∧ gates.occurrenceCost=c.occurrences := shape
    simp [edgeCost,TableScript.Cost.add,counts.1,old.1,old.2,counts.2.1,counts.2.2,List.sum_append,c]
  · intro h
    change Bounded (.constrain (.pure gates) [[disj.output]]) 3
    refine ⟨Program.concat_bounded _ _ 3 parity.narrow (disj.bounded h),?_⟩
    intro row member
    simp only [List.mem_singleton] at member
    subst row
    change 1≤3
    decide

def compareCost {n : Nat} (pairs : ConstantComparison.Inputs n) : Cost :=
  ⟨pairs.length-1,3*(pairs.length-1)+ConstantComparison.zeros pairs,
    7*(pairs.length-1)+2*ConstantComparison.zeros pairs⟩

def compare {n : Nat} (narrow : Bool) (pairs : ConstantComparison.Inputs n) (rail : Wire n) :
    Check n narrow (fun w =>
      let ds := ConstantComparison.inputs pairs w
      !rail.eval w || decide (ConstantComparison.value (ds.map Prod.fst)≤ConstantComparison.value (ds.map Prod.snd)))
      (compareCost pairs) := by
  let r := ConstantComparison.compile pairs rail
  have size := ConstantComparison.parameters pairs rail
  exact ⟨r.dimension,r.script,ConstantComparison.compile_valid pairs rail,
    ⟨size.1,size.2.2⟩,fun _ => ConstantComparison.bounded pairs rail⟩

inductive Job (n : Nat) where
  | comparison (pairs : ConstantComparison.Inputs n) (rail : Wire n)
  | distinct (pairs : Pairs n)

def Job.test {n : Nat} (j : Job n) (w : Fin n → Bool) : Bool :=
  match j with
  | .comparison pairs rail =>
    let ds := ConstantComparison.inputs pairs w
    !rail.eval w || decide (ConstantComparison.value (ds.map Prod.fst)≤ConstantComparison.value (ds.map Prod.snd))
  | .distinct pairs => pairs.any (fun (a,b) => a.eval w != b.eval w)

def Job.cost {n : Nat} (narrow : Bool) : Job n → Cost
  | .comparison pairs _ => compareCost pairs
  | .distinct pairs => edgeCost narrow pairs.length

def Job.lift {n N : Nat} (s : Script n N) : Job n → Job N
  | .comparison pairs rail => .comparison (pairs.map (fun (a,b) => (liftLiteral s a,b))) (liftLiteral s rail)
  | .distinct pairs => .distinct (pairs.map (fun (a,b) => (liftLiteral s a,liftLiteral s b)))

theorem zeros_map {n N : Nat} (s : Script n N) (pairs : ConstantComparison.Inputs n) :
    ConstantComparison.zeros (pairs.map (fun (a,b) => (liftLiteral s a,b)))=ConstantComparison.zeros pairs := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih => simp [ConstantComparison.zeros,ih]

theorem Job.lift_cost {n N : Nat} (s : Script n N) (narrow : Bool) (j : Job n) :
    (j.lift s).cost narrow=j.cost narrow := by
  cases j <;> simp [Job.cost,Job.lift,compareCost,zeros_map]

theorem Job.lift_test {n N : Nat} (s : Script n N) (j : Job n) (w : Fin n → Bool) :
    (j.lift s).test (Program.eval (program s) w)=j.test w := by
  cases j <;> simp [Job.test,Job.lift,ConstantComparison.inputs,List.map_map,List.any_map,Function.comp_def]

def Job.emit {n : Nat} (narrow : Bool) (j : Job n) : Check n narrow j.test (j.cost narrow) :=
  match j with
  | .comparison ps r => compare narrow ps r
  | .distinct ps => edge narrow ps

def total {n : Nat} (narrow : Bool) : List (Job n) → Cost
  | [] => zero
  | j::rest => (j.cost narrow).add (total narrow rest)

theorem total_lift {n N : Nat} (s : Script n N) (narrow : Bool) (jobs : List (Job n)) :
    total narrow (jobs.map (Job.lift s))=total narrow jobs := by
  induction jobs with
  | nil => rfl
  | cons j rest ih => simp [total,Job.lift_cost,ih]

def run {n : Nat} (narrow : Bool) (jobs : List (Job n)) :
    Check n narrow (fun w => jobs.all (fun j => j.test w)) (total narrow jobs) := by
  cases jobs with
  | nil => exact ⟨n,.pure (.nil n),fun _ => rfl,⟨rfl,rfl,rfl⟩,fun _ => trivial⟩
  | cons j rest =>
    let head := j.emit narrow
    let tail := run narrow (rest.map (Job.lift head.script))
    let combined := concat head.script tail.script
    refine ⟨tail.dim,combined,?_,?_,?_⟩
    · intro w
      rw [concat_valid,head.test_eq,tail.test_eq]
      simp [List.all_map,Function.comp_def,Job.lift_test]
    · have h := head.sizes
      have same := total_lift head.script narrow rest
      have c := concat_parameters head.script tail.script
      obtain ⟨d,m,l⟩ := h
      obtain ⟨td,tm,tl⟩ := tail.sizes
      have td' := td.trans (congrArg (fun c : Cost => head.dim+c.helpers) same)
      have tm' := tm.trans (congrArg TableScript.Cost.clauses same)
      have tl' := tl.trans (congrArg TableScript.Cost.occurrences same)
      exact ⟨by rw [td',d]; simp [total,TableScript.Cost.add,Nat.add_assoc],by
        rw [c.1,m,tm']; rfl,by rw [c.2,l,tl']; rfl⟩
    · exact fun h => concat_bounded _ _ _ (head.width h) (tail.width h)
termination_by jobs.length
decreasing_by simp

end NPFormal.RawColorGates
