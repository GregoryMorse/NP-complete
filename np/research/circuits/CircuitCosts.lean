import CircuitSatCompiler
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CircuitCosts
open BooleanCircuitModel CircuitReachability CircuitGateBlocks CircuitGateCompiler CircuitSatCompiler
open GadgetSubstitution FunctionalBlocks

abbrev Cost := TableScript.Cost
abbrev zero : Cost := ⟨0,0,0⟩
abbrev falseCost : Cost := ⟨1,1,1⟩
abbrev assertCost : Cost := ⟨0,1,1⟩

def orCost (narrow : Bool) (arity : Nat) : Cost :=
  let e := if narrow then arity-2 else 0
  ⟨1+e,1+arity+3*e,1+3*arity+6*e⟩

def andCost (folds : Nat) : Cost := ⟨folds,3*folds,7*folds⟩

def gateCost (narrow : Bool) : Gate → Cost
  | .parity _ _ => ⟨1,4,12⟩
  | .conj args => andCost (args.length-1)
  | .disj (a::b::args) => orCost narrow (a::b::args).length
  | _ => zero

def Shape {n N : Nat} (p : Program n N) (c : Cost) : Prop :=
  N=n+c.helpers ∧ p.clauseCost=c.clauses ∧ p.occurrenceCost=c.occurrences

theorem shape_append {n m N : Nat} (p : Program n m) (q : Program m N) (a b : Cost)
    (left : Shape p a) (right : Shape q b) : Shape (p.concat q) (a.add b) := by
  have counts := Program.concat_cost p q
  rcases left with ⟨al,ac,ao⟩
  rcases right with ⟨bl,bc,bo⟩
  exact ⟨by simp [TableScript.Cost.add,bl,al,Nat.add_assoc],by simp [TableScript.Cost.add,counts.1,ac,bc],
    by simp [TableScript.Cost.add,counts.2,ao,bo]⟩

theorem alias_shape {n : Nat} {narrow : Bool} (a : Signed (Fin n)) :
    Shape (alias (narrow:=narrow) a).program zero := by
  simp [alias,Shape,Program.clauseCost,Program.occurrenceCost]

theorem and_shape {n : Nat} (narrow : Bool) (a : Signed (Fin n)) (rest : List (Signed (Fin n))) :
    Shape (andChain narrow a rest).program (andCost rest.length) := by
  cases rest with
  | nil => rw [andChain]; exact alias_shape a
  | cons b tail =>
    let first : Program n (n+1) := .snoc (.nil n) (BooleanCells.conj a b)
    have cell : Shape first (andCost 1) := by
      simp [first,Shape,andCost,Program.clauseCost,Program.occurrenceCost,BooleanCells.conj,BooleanCells.andRows]
    have later := and_shape narrow (helper n 1 0) (tail.map signedInput)
    have total := shape_append _ _ _ _ cell later
    rw [andChain]
    show Shape (first.concat (andChain narrow (helper n 1 0) (tail.map signedInput)).program) _
    have same : (andCost 1).add (andCost (tail.map (signedInput (h:=1))).length) =
        andCost (b::tail).length := by
      simp [andCost,TableScript.Cost.add]
      omega
    exact same ▸ total
termination_by rest.length
decreasing_by simp

theorem or_tape_cost {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) :
    TableScript.total narrow ((orRows args).map TableScript.Job.clause) =
      ⟨(orCost narrow args.length).helpers-1,(orCost narrow args.length).clauses,
        (orCost narrow args.length).occurrences⟩ := by
  let t := helper n 1 0
  have binary : ∀ xs : List (Signed (Fin n)),
      TableScript.total narrow (xs.map (fun x => .clause [(signedInput x).neg,t])) =
        ⟨0,xs.length,2*xs.length⟩ := by
    intro xs
    induction xs with
    | nil => rfl
    | cons l ls ih =>
      change (TableScript.cost narrow (.clause [(signedInput l).neg,t])).add
        (TableScript.total narrow (ls.map (fun x => .clause [(signedInput x).neg,t]))) = _
      rw [ih]
      cases narrow <;> simp [TableScript.cost,TableScript.Cost.add,PrefixClauses.extras] <;> omega
  simp only [orRows,List.map_cons,List.map_map,Function.comp_def]
  change (TableScript.cost narrow (.clause (args.map signedInput ++ [t.neg]))).add
    (TableScript.total narrow (args.map (fun x => .clause [(signedInput x).neg,t]))) = _
  rw [binary]
  cases narrow
  · simp [TableScript.cost,TableScript.Cost.add,PrefixClauses.extras,orCost]
    omega
  · simp [TableScript.cost,TableScript.Cost.add,PrefixClauses.extras,orCost]
    constructor <;> omega

theorem or_shape {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) :
    Shape (CircuitGateBlocks.orGate narrow args).program (orCost narrow args.length) := by
  have dims := TableScript.compile_shape narrow ((orRows args).map TableScript.Job.clause)
  rw [or_tape_cost] at dims
  have bounds := LoweredBlocks.counts narrow (rawOr args)
  have d := LoweredBlocks.dimension narrow (rawOr args)
  have loweredDim : (LoweredBlocks.plan narrow (rawOr args)).dimension =
      n+1+((orCost narrow args.length).helpers-1) := dims.1
  have costs : 1≤(orCost narrow args.length).helpers := by simp [orCost]
  refine ⟨by change n+LoweredBlocks.extras narrow (rawOr args)=_; omega,?_,?_⟩
  · simpa only [CircuitGateBlocks.orGate,Program.clauseCost,Nat.zero_add] using bounds.1.trans dims.2.1
  · simpa only [CircuitGateBlocks.orGate,Program.occurrenceCost,Nat.zero_add] using
      (congrArg List.sum bounds.2).trans dims.2.2

theorem gate_shape {n : Nat} (narrow : Bool) (g : Gate) (arg : ∀ i∈g.arguments,Signed (Fin n))
    (constant : needsConstant g=true → Signed (Fin n)) :
    Shape (gate narrow g arg constant).program (gateCost narrow g) := by
  cases g with
  | constant bit => exact alias_shape _
  | neg a => exact alias_shape _
  | parity a b =>
    simp [gate,xorGate,Shape,gateCost,Program.clauseCost,Program.occurrenceCost,BooleanCells.xor,BooleanCells.xorRows]
  | conj args =>
    cases args with
    | nil => exact alias_shape _
    | cons a rest =>
      cases rest with
      | nil => exact alias_shape _
      | cons b args =>
        have h := and_shape narrow (arg a (by simp [Gate.arguments]))
          (operands (b::args) (fun i found => arg i (List.mem_cons_of_mem _ found)))
        simpa [gate,gateCost,operands] using h
  | disj args =>
    cases args with
    | nil => exact alias_shape _
    | cons a rest =>
      cases rest with
      | nil => exact alias_shape _
      | cons b args =>
        have h := or_shape narrow (operands (a::b::args) arg)
        simpa [gate,gateCost,operands] using h

def liveCost (narrow : Bool) (first : Nat) (marked : List Nat) : List Gate → Cost
  | [] => zero
  | g::gs =>
    let tail := liveCost narrow (first+1) marked gs
    if first∈marked then (gateCost narrow g).add tail else tail

theorem cost_assoc (a b c : Cost) : (a.add b).add c = a.add (b.add c) := by
  simp [TableScript.Cost.add,Nat.add_assoc]

theorem start_shape (n : Nat) (marked : List Nat) (narrow reserved : Bool) :
    Shape (start n marked narrow reserved).program (if reserved then falseCost else zero) := by
  cases reserved <;> simp [start,Shape,Program.clauseCost,Program.occurrenceCost,
    BooleanCells.falseValue,BooleanCells.falseRows]

theorem run_shape {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (prior : Cost) (shape : Shape s.program prior)
    (gs : List Gate) (ordered : wellFormed first gs=true) (closed : Closed first gs marked)
    (reservation : reserve first marked gs=true → reserved=true) :
    Shape (run s gs ordered closed reservation).program (prior.add (liveCost narrow first marked gs)) := by
  induction gs generalizing first prior with
  | nil => simpa [run,liveCost,TableScript.Cost.add] using shape
  | cons g gs ih =>
    let fit := Bool.and_eq_true_iff.mp ordered
    let shared := fun live h => reservation (marked_constant_reserved first marked g gs live h)
    let tail := fun h => reservation (later_reserved first marked g gs h)
    change Shape (run (step s g fit.1 closed.1 shared) gs fit.2 closed.2 tail).program _
    by_cases keep : first∈marked
    · have hstep : step s g fit.1 closed.1 shared =
          extendState s (gate narrow g (fun i h => s.wire i ((scoped_iff g first).mp fit.1 i h) (closed.1 keep i h))
            (fun h => s.falseWire (shared keep h))) := by simp only [step,dite_eq_left keep]
      have hs : Shape (step s g fit.1 closed.1 shared).program (prior.add (gateCost narrow g)) := by
        rw [hstep]
        exact shape_append _ _ _ _ shape (gate_shape narrow g _ _)
      simpa only [liveCost,ite_eq_left keep,cost_assoc] using ih _ _ hs fit.2 closed.2 tail
    · have hstep : step s g fit.1 closed.1 shared = skipState s keep := by simp only [step,dite_eq_right keep]
      have hs : Shape (step s g fit.1 closed.1 shared).program prior := by rw [hstep]; exact shape
      simpa only [liveCost,ite_eq_right keep] using ih _ _ hs fit.2 closed.2 tail

def outputCost (narrow : Bool) (p : Circuit) : Cost :=
  match p.output with
  | .constant false => ⟨0,1,0⟩
  | .constant true => zero
  | .node i =>
    let marked := markedFor p i
    let shared := if reserve p.inputs marked p.gates then falseCost else zero
    (shared.add (liveCost narrow p.inputs marked p.gates)).add assertCost

theorem output_shape (narrow : Bool) (p : Circuit) :
    let q := output narrow p
    let c := outputCost narrow p
    q.n = (if p.output=.constant false then 0 else p.inputs)+c.helpers ∧
      q.clauses.length=c.clauses ∧ (q.clauses.map List.length).sum=c.occurrences := by
  unfold output outputCost
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]
  · rename_i i h
    simp only [h,reduceCtorEq,ite_false]
    let marked := markedFor p i
    let initial := if reserve p.inputs marked p.gates then falseCost else zero
    let c := initial.add (liveCost narrow p.inputs marked p.gates)
    have shape : Shape (forOutput p i narrow).program c :=
      run_shape _ _ (start_shape _ _ _ _) _ _ _ _
    have counts := Program.asserted_parameters (forOutput p i narrow).program
      [[(forOutput p i narrow).wire i (by
          have fit := p.output_safe
          simp [h,Output.scoped] at fit
          exact fit) (root_marked p i)]]
    have format : ∀ rows : Formula (Fin (forOutput p i narrow).dim),
        (FiniteCNF.formula _ rows).clauses.map List.length = rows.map List.length := by
      intro rows
      simp [FiniteCNF.formula,List.map_map,Function.comp_def]
    refine ⟨by simpa [GuardedPrograms.output,FiniteCNF.formula,TableScript.Cost.add,c,initial,marked] using shape.1,?_,?_⟩
    · simpa [GuardedPrograms.output,FiniteCNF.formula,GuardedPrograms.rows,assertion,shape.2.1,
        TableScript.Cost.add,c,initial,marked] using counts.1
    · rw [GuardedPrograms.output,format]
      simpa [GuardedPrograms.rows,assertion,shape.2.2,TableScript.Cost.add,c,initial,marked] using counts.2

end NPFormal.CircuitCosts
