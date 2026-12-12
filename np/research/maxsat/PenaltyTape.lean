import CircuitCosts
import NPFormal.WeightedRows
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PenaltyTape
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open CircuitCosts (Cost zero orCost)

abbrev Wire (n : Nat) := Signed (Fin n)

structure Row (n : Nat) where
  args : List (Wire n)
  penalty : Option Nat

def Row.hit {n : Nat} (r : Row n) (w : Fin n → Bool) : Bool :=
  r.args.any (fun l => l.eval w)

def Row.guard {n : Nat} (r : Row n) (w : Fin n → Bool) : Bool :=
  if r.penalty.isNone then r.hit w else true

def Row.loss {n : Nat} (r : Row n) (w : Fin n → Bool) : Nat :=
  if r.hit w then 0 else r.penalty.getD 0

def Row.lift {n N : Nat} (r : Row n) (s : Script n N) : Row N :=
  ⟨r.args.map (liftLiteral s),r.penalty⟩

theorem Row.lift_hit {n N : Nat} (r : Row n) (s : Script n N) (w : Fin n → Bool) :
    (r.lift s).hit (Program.eval (program s) w)=r.hit w := by
  simp [Row.hit,Row.lift,List.any_map,Function.comp_def]

def Row.cost {n : Nat} (narrow : Bool) (r : Row n) : Cost :=
  match r.penalty with
  | none =>
    let e := PrefixClauses.extras narrow r.args
    ⟨e,1+3*e,r.args.length+6*e⟩
  | some _ => if r.args.isEmpty then zero else orCost narrow r.args.length

theorem Row.lift_cost {n N : Nat} (r : Row n) (s : Script n N) (narrow : Bool) :
    (r.lift s).cost narrow=r.cost narrow := by
  obtain ⟨args,penalty⟩ := r
  cases penalty <;> cases args <;> simp [Row.cost,Row.lift,PrefixClauses.extras]

structure Stage (n : Nat) where
  dimension : Nat
  script : Script n dimension
  terms : List (WeightedWords.Term dimension)

def emit {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n) : Stage n :=
  match r.penalty with
  | none =>
    let h := PrefixClauses.emit narrow r.args
    ⟨h.dimension,h.script,[]⟩
  | some a =>
    if r.args.isEmpty then ⟨n,.pure (.nil n),[(rail.neg,a)]⟩
    else
      let g := CircuitGateBlocks.orGate narrow r.args
      ⟨g.dim,.pure g.program,[(g.output.neg,a)]⟩

theorem emit_valid {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n) (w : Fin n → Bool) :
    valid (emit narrow rail r).script w=r.guard w := by
  obtain ⟨args,penalty⟩ := r
  cases penalty with
  | none => exact PrefixClauses.emit_valid narrow args w
  | some a => cases args <;> rfl

theorem emit_loss {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n) (w : Fin n → Bool)
    (off : rail.eval w=false) :
    let e := emit narrow rail r
    WeightedWords.total e.terms (Program.eval (program e.script) w)=r.loss w := by
  obtain ⟨args,penalty⟩ := r
  cases penalty with
  | none =>
    simp [emit,Row.loss,WeightedWords.total]
  | some a =>
    cases args with
    | nil => simp [emit,WeightedWords.total,Row.loss,Row.hit,Program.eval,program,off]
    | cons l rest =>
      let g := CircuitGateBlocks.orGate narrow (l::rest)
      have h := CircuitGateBlocks.or_value narrow (l::rest) w
      change (if !g.output.eval (g.program.eval w) then a else 0)+0=
        (if (l::rest).any (fun l => l.eval w) then 0 else a)
      change g.output.eval (g.program.eval w)=_ at h
      rw [h]
      cases (l::rest).any (fun l => l.eval w) <;> simp

theorem emit_mass {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n) :
    WeightedWords.mass (emit narrow rail r).terms=r.penalty.getD 0 := by
  obtain ⟨args,penalty⟩ := r
  cases penalty <;> cases args <;> simp [emit,WeightedWords.mass]

theorem emit_length {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n) :
    (emit narrow rail r).terms.length=if r.penalty.isSome then 1 else 0 := by
  obtain ⟨args,penalty⟩ := r
  cases penalty <;> cases args <;> rfl

def shape {n N : Nat} (s : Script n N) (c : Cost) : Prop :=
  N=n+c.helpers ∧ (rows s).length=c.clauses ∧ ((rows s).map List.length).sum=c.occurrences

theorem concat_shape {n m N : Nat} (s : Script n m) (t : Script m N) (a b : Cost)
    (first : shape s a) (last : shape t b) : shape (concat s t) (a.add b) := by
  have size := concat_parameters s t
  exact ⟨by simp [TableScript.Cost.add,first.1,last.1,Nat.add_assoc],
    by simp [TableScript.Cost.add,size.1,first.2.1,last.2.1],
    by simp [TableScript.Cost.add,size.2,first.2.2,last.2.2]⟩

theorem emit_shape {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n) :
    shape (emit narrow rail r).script (r.cost narrow) := by
  obtain ⟨args,penalty⟩ := r
  cases penalty with
  | none =>
    exact PrefixClauses.emit_parameters narrow args
  | some a =>
    cases args with
    | nil => simp [shape,emit,Row.cost,rows,Program.rows]
    | cons l rest =>
      let g := CircuitGateBlocks.orGate narrow (l::rest)
      change shape (.pure g.program) (orCost narrow (l::rest).length)
      have sizes := Program.parameters g.program
      simpa only [shape,rows,sizes.1,sizes.2,CircuitCosts.Shape] using CircuitCosts.or_shape narrow (l::rest)

theorem emit_bounded {n : Nat} (narrow : Bool) (rail : Wire n) (r : Row n)
    (narrowed : narrow=true) : Bounded (emit narrow rail r).script 3 := by
  subst narrow
  obtain ⟨args,penalty⟩ := r
  cases penalty with
  | none => exact PrefixClauses.bounded args
  | some a =>
    cases args with
    | nil => trivial
    | cons l rest => exact (CircuitGateBlocks.orGate true (l::rest)).bounded rfl

structure Tape (n : Nat) where
  dimension : Nat
  script : Script n dimension
  rail : Wire dimension
  terms : List (WeightedWords.Term dimension)

def initial (n : Nat) : Tape n := ⟨n+1,.pure (WordCircuits.falsePrefix n),helper n 1 0,[]⟩

def append {n : Nat} (s : Tape n) (e : Stage s.dimension) : Tape n :=
  let p := program e.script
  ⟨e.dimension,concat s.script e.script,p.liftLiteral s.rail,
    WeightedWords.mapTerms p.liftLiteral s.terms ++ e.terms⟩

def step {n : Nat} (narrow : Bool) (s : Tape n) (r : Row n) : Tape n :=
  append s (emit narrow s.rail (r.lift s.script))

def Tape.world {n : Nat} (s : Tape n) (w : Fin n → Bool) : Fin s.dimension → Bool :=
  Program.eval (program s.script) w

def Tape.railValue {n : Nat} (s : Tape n) (w : Fin n → Bool) : Bool := s.rail.eval (s.world w)

def Tape.total {n : Nat} (s : Tape n) (w : Fin n → Bool) : Nat :=
  WeightedWords.total s.terms (s.world w)

theorem append_world {n : Nat} (s : Tape n) (e : Stage s.dimension) (w : Fin n → Bool) :
    (append s e).world w=Program.eval (program e.script) (s.world w) := by
  simp [Tape.world,append,concat_program,Program.concat_eval]

theorem append_rail {n : Nat} (s : Tape n) (e : Stage s.dimension) (w : Fin n → Bool) :
    (append s e).railValue w=s.railValue w := by
  simp [Tape.railValue,append_world]
  exact Program.liftLiteral_eval (program e.script) s.rail (s.world w)

theorem append_total {n : Nat} (s : Tape n) (e : Stage s.dimension) (w : Fin n → Bool) :
    (append s e).total w=s.total w+WeightedWords.total e.terms (Program.eval (program e.script) (s.world w)) := by
  rw [Tape.total,append_world]
  change WeightedWords.total (WeightedWords.mapTerms (program e.script).liftLiteral s.terms ++ e.terms) _ = _
  simp only [WeightedWords.total,List.map_append,List.sum_append]
  exact congrArg (· + _) (WeightedWords.lifted_total (program e.script) s.terms (s.world w))

theorem step_valid {n : Nat} (narrow : Bool) (s : Tape n) (r : Row n) (w : Fin n → Bool) :
    valid (step narrow s r).script w=(valid s.script w && r.guard w) := by
  unfold step append
  rw [concat_valid,emit_valid]
  simp only [Row.guard,Row.lift_hit]
  rfl

theorem step_total {n : Nat} (narrow : Bool) (s : Tape n) (r : Row n) (w : Fin n → Bool)
    (off : s.railValue w=false) :
    (step narrow s r).total w=s.total w+r.loss w := by
  rw [step,append_total,emit_loss _ _ _ _ off]
  simp only [Tape.world,Row.loss,Row.lift_hit]
  rfl

def actionsCost {n : Nat} (narrow : Bool) (xs : List (Row n)) : Cost :=
  xs.foldr (fun r rest => (r.cost narrow).add rest) zero

def guardsOK {n : Nat} (xs : List (Row n)) (w : Fin n → Bool) := xs.all (fun r => r.guard w)
def loss {n : Nat} (xs : List (Row n)) (w : Fin n → Bool) := (xs.map (fun r => r.loss w)).sum
def mass {n : Nat} (xs : List (Row n)) := (xs.map (fun r => r.penalty.getD 0)).sum
def charges {n : Nat} (xs : List (Row n)) := (xs.filter (fun r => r.penalty.isSome)).length

def run {n : Nat} (narrow : Bool) (s : Tape n) (xs : List (Row n)) : Tape n :=
  xs.foldl (step narrow) s

theorem run_semantics {n : Nat} (narrow : Bool) (s : Tape n) (xs : List (Row n))
    (w : Fin n → Bool) (off : s.railValue w=false) :
    let out := run narrow s xs
    out.railValue w=false ∧ valid out.script w=(valid s.script w && guardsOK xs w) ∧
      out.total w=s.total w+loss xs w := by
  induction xs generalizing s with
  | nil => simp [run,guardsOK,loss,off]
  | cons r rs ih =>
    change (run narrow (step narrow s r) rs).railValue w=false ∧ _ ∧ _
    have nextOff : (step narrow s r).railValue w=false := (append_rail s _ w).trans off
    have facts := ih (step narrow s r) nextOff
    simp only [step_valid,step_total narrow s r w off] at facts
    simpa [run,guardsOK,loss,Bool.and_assoc,Nat.add_assoc] using facts

theorem run_counts {n : Nat} (narrow : Bool) (s : Tape n) (xs : List (Row n)) :
    let built := run narrow s xs
    WeightedWords.mass built.terms=WeightedWords.mass s.terms+mass xs ∧
      built.terms.length=s.terms.length+charges xs := by
  induction xs generalizing s with
  | nil => simp [run,mass,charges]
  | cons r rs ih =>
    have facts := ih (step narrow s r)
    have weight : WeightedWords.mass (step narrow s r).terms=WeightedWords.mass s.terms+r.penalty.getD 0 := by
      unfold step append
      rw [show ∀ {N : Nat} (a b : List (WeightedWords.Term N)),
        WeightedWords.mass (a++b)=WeightedWords.mass a+WeightedWords.mass b from
          fun a b => by simp [WeightedWords.mass,List.map_append,List.sum_append],
        WeightedWords.mapTerms_mass,emit_mass]
      rfl
    have count : (step narrow s r).terms.length=s.terms.length+(if r.penalty.isSome then 1 else 0) := by
      unfold step append
      rw [List.length_append,WeightedWords.mapTerms_length,emit_length]
      rfl
    change WeightedWords.mass (run narrow (step narrow s r) rs).terms=_ ∧ _
    simp only [weight,count] at facts
    constructor
    · simpa [run,mass,Nat.add_assoc] using facts.1
    · by_cases isCharge : r.penalty.isSome <;>
        simpa [run,charges,isCharge,Nat.add_assoc,Nat.add_comm 1] using facts.2

theorem run_shape {n : Nat} (narrow : Bool) (s : Tape n) (xs : List (Row n)) (c : Cost)
    (fits : shape s.script c) :
    shape (run narrow s xs).script (c.add (actionsCost narrow xs)) := by
  induction xs generalizing s c with
  | nil => simpa [run,actionsCost,TableScript.Cost.add,shape] using fits
  | cons r rs ih =>
    have stepSize : shape (step narrow s r).script (c.add (r.cost narrow)) := by
      apply concat_shape s.script (emit narrow s.rail (r.lift s.script)).script _ _ fits
      rw [← Row.lift_cost r s.script narrow]
      exact emit_shape _ _ _
    simpa [run,actionsCost,TableScript.Cost.add,Nat.add_assoc] using ih _ _ stepSize

theorem run_bounded {n : Nat} (narrow : Bool) (s : Tape n) (xs : List (Row n))
    (hs : Bounded s.script 3) (isNarrow : narrow=true) :
    Bounded (run narrow s xs).script 3 := by
  induction xs generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    exact ih _ (concat_bounded _ _ _ hs (emit_bounded narrow s.rail (r.lift s.script) isNarrow))

theorem initial_off (n : Nat) (w : Fin n → Bool) : (initial n).railValue w=false := by
  simp [Tape.railValue,Tape.world,initial,WordCircuits.falsePrefix,Program.eval,program,BooleanCells.falseValue,
    BooleanCells.values]

theorem initial_shape (n : Nat) : shape (initial n).script CircuitCosts.falseCost := ⟨rfl,rfl,rfl⟩

theorem initial_bounded (n : Nat) : Bounded (initial n).script 3 := by
  simp [Bounded,initial,WordCircuits.falsePrefix,Program.Bounded,BooleanCells.falseValue,BooleanCells.falseRows]

end NPFormal.PenaltyTape
