import NPFormal.PrefixClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableSupports
open GadgetSubstitution FunctionalBlocks GuardedPrograms

abbrev Term (n : Nat) := Signed (Fin n) × List (Signed (Fin n))

def truth {n : Nat} (row : Term n) (w : Fin n → Bool) : Bool :=
  row.1.eval w && row.2.all (fun l => l.eval w)

structure Conjunction (n : Nat) where
  N : Nat
  program : Program n N
  value : Signed (Fin N)

def chain {n : Nat} (first : Signed (Fin n)) (remaining : List (Signed (Fin n))) :
    Conjunction n :=
  match remaining with
  | [] => ⟨n,.nil n,first⟩
  | second::rest =>
    let a : Program n (n+1) := .snoc (.nil n) (BooleanCells.conj first second)
    let b := chain (helper n 1 0) (rest.map (signedInput (h:=1)))
    ⟨b.N,Program.concat a b.program,b.value⟩
termination_by remaining.length
decreasing_by simp

theorem chain_semantics {n : Nat} (first : Signed (Fin n)) (remaining : List (Signed (Fin n)))
    (w : Fin n → Bool) :
    (chain first remaining).value.eval (Program.eval (chain first remaining).program w)=
      truth (first,remaining) w := by
  match remaining with
  | [] => rw [chain]; simp [Program.eval,truth]
  | second::rest =>
    let a : Program n (n+1) := .snoc (.nil n) (BooleanCells.conj first second)
    let tail := rest.map (signedInput (h:=1))
    have recurse := chain_semantics (helper n 1 0) tail (Program.eval a w)
    rw [chain]
    change (chain (helper n 1 0) tail).value.eval
      (Program.eval (Program.concat a (chain (helper n 1 0) tail).program) w)=_
    rw [Program.concat_eval,recurse]
    simp [truth,tail,a,Program.eval,BooleanCells.conj,BooleanCells.values,
      List.all_map,Function.comp_def,Bool.and_assoc]
termination_by remaining.length
decreasing_by simp_all [tail]

theorem chain_costs {n : Nat} (first : Signed (Fin n)) (remaining : List (Signed (Fin n))) :
    let r := chain first remaining
    r.N=n+remaining.length ∧ Program.helperCost r.program=remaining.length ∧
      Program.clauseCost r.program=3*remaining.length ∧
      Program.occurrenceCost r.program=7*remaining.length ∧ Program.Bounded r.program 3 := by
  match remaining with
  | [] => rw [chain]; simp [Program.helperCost,Program.clauseCost,Program.occurrenceCost,Program.Bounded]
  | second::rest =>
    let a : Program n (n+1) := .snoc (.nil n) (BooleanCells.conj first second)
    let tail := rest.map (signedInput (h:=1))
    let b := chain (helper n 1 0) tail
    have sub := chain_costs (helper n 1 0) tail
    change b.N=n+1+tail.length ∧ Program.helperCost b.program=tail.length ∧
      Program.clauseCost b.program=3*tail.length ∧ Program.occurrenceCost b.program=7*tail.length ∧
      Program.Bounded b.program 3 at sub
    have aCost : Program.helperCost a=1 ∧ Program.clauseCost a=3 ∧ Program.occurrenceCost a=7 := by
      simp [a,Program.helperCost,Program.clauseCost,Program.occurrenceCost,BooleanCells.conj,
        BooleanCells.andRows]
    have aWidth : Program.Bounded a 3 := ⟨trivial,(BooleanCells.width first second).1⟩
    rw [chain]
    change b.N=n+(second::rest).length ∧
      Program.helperCost (Program.concat a b.program)=(second::rest).length ∧
      Program.clauseCost (Program.concat a b.program)=3*(second::rest).length ∧
      Program.occurrenceCost (Program.concat a b.program)=7*(second::rest).length ∧
      Program.Bounded (Program.concat a b.program) 3
    rw [Program.concat_helpers,(Program.concat_cost _ _).1,(Program.concat_cost _ _).2]
    refine ⟨?_,?_,?_,?_,Program.concat_bounded a b.program 3 aWidth sub.2.2.2.2⟩ <;>
      simp only [sub.1,sub.2.1,sub.2.2.1,sub.2.2.2.1,aCost.1,aCost.2.1,aCost.2.2,tail,
        List.length_map,List.length_cons,Nat.mul_succ] <;> omega
termination_by remaining.length
decreasing_by simp_all [tail]

def lifted {n N : Nat} (p : Program n N) (row : Term n) : Term N :=
  (Program.liftLiteral p row.1,row.2.map (Program.liftLiteral p))

theorem lifted_truth {n N : Nat} (p : Program n N) (row : Term n) (w : Fin n → Bool) :
    truth (lifted p row) (Program.eval p w)=truth row w := by
  simp [truth,lifted,List.all_map,Function.comp_def]

structure Disjunction (n : Nat) where
  N : Nat
  program : Program n N
  literals : List (Signed (Fin N))

def supports {n : Nat} (rows : List (Term n)) : Disjunction n :=
  match rows with
  | [] => ⟨n,.nil n,[]⟩
  | row::others =>
    let a := chain row.1 row.2
    let b := supports (others.map (lifted a.program))
    ⟨b.N,Program.concat a.program b.program,Program.liftLiteral b.program a.value::b.literals⟩
termination_by rows.length
decreasing_by simp

theorem support_bits {n : Nat} (rows : List (Term n)) (w : Fin n → Bool) :
    let r := supports rows
    r.literals.map (fun l => l.eval (Program.eval r.program w))=rows.map (fun row => truth row w) := by
  match rows with
  | [] => rw [supports]; rfl
  | row::others =>
    let a := chain row.1 row.2
    let b := supports (others.map (lifted a.program))
    have child := support_bits (others.map (lifted a.program)) (Program.eval a.program w)
    change b.literals.map (fun l => l.eval (Program.eval b.program (Program.eval a.program w)))=_
      at child
    rw [supports]
    change (Program.liftLiteral b.program a.value::b.literals).map
      (fun l => l.eval (Program.eval (Program.concat a.program b.program) w))=_
    simp only [Program.concat_eval,List.map_cons,Program.liftLiteral_eval,child]
    rw [chain_semantics]
    simp [List.map_map,Function.comp_def,lifted_truth]
termination_by rows.length
decreasing_by simp

def gates {n : Nat} (rows : List (Term n)) : Nat :=
  (rows.map (fun row => row.2.length)).sum

theorem lifted_gates {n N : Nat} (p : Program n N) (rows : List (Term n)) :
    gates (rows.map (lifted p))=gates rows := by
  simp [gates,lifted,List.map_map,Function.comp_def]

theorem support_shape {n : Nat} (rows : List (Term n)) :
    let r := supports rows
    r.literals.length=rows.length ∧ Program.helperCost r.program=gates rows ∧
      Program.clauseCost r.program=3*gates rows ∧
      Program.occurrenceCost r.program=7*gates rows ∧ Program.Bounded r.program 3 := by
  match rows with
  | [] => rw [supports]; simp [gates,Program.helperCost,Program.clauseCost,Program.occurrenceCost,Program.Bounded]
  | row::others =>
    let a := chain row.1 row.2
    let b := supports (others.map (lifted a.program))
    have left := chain_costs row.1 row.2
    change a.N=n+row.2.length ∧ Program.helperCost a.program=row.2.length ∧
      Program.clauseCost a.program=3*row.2.length ∧ Program.occurrenceCost a.program=7*row.2.length ∧
      Program.Bounded a.program 3 at left
    have right := support_shape (others.map (lifted a.program))
    change b.literals.length=(others.map (lifted a.program)).length ∧
      Program.helperCost b.program=gates (others.map (lifted a.program)) ∧
      Program.clauseCost b.program=3*gates (others.map (lifted a.program)) ∧
      Program.occurrenceCost b.program=7*gates (others.map (lifted a.program)) ∧
      Program.Bounded b.program 3 at right
    simp only [List.length_map,lifted_gates] at right
    rw [supports]
    change (Program.liftLiteral b.program a.value::b.literals).length=(row::others).length ∧
      Program.helperCost (Program.concat a.program b.program)=gates (row::others) ∧
      Program.clauseCost (Program.concat a.program b.program)=3*gates (row::others) ∧
      Program.occurrenceCost (Program.concat a.program b.program)=7*gates (row::others) ∧
      Program.Bounded (Program.concat a.program b.program) 3
    have step : gates (row::others)=row.2.length+gates others := rfl
    rw [Program.concat_helpers,(Program.concat_cost _ _).1,(Program.concat_cost _ _).2,step]
    refine ⟨?_,?_,?_,?_,Program.concat_bounded a.program b.program 3 left.2.2.2.2 right.2.2.2.2⟩ <;>
      simp only [List.length_cons,right.1,right.2.1,right.2.2.1,right.2.2.2.1,Nat.mul_add,
        left.2.1,left.2.2.1,left.2.2.2.1]
termination_by rows.length
decreasing_by simp

def table {n : Nat} (widthThree : Bool) (rows : List (Term n)) : PrefixClauses.Result n :=
  let r := supports rows
  let assertion := PrefixClauses.emit widthThree r.literals
  ⟨assertion.dimension,prepend r.program assertion.script⟩

theorem table_valid {n : Nat} (widthThree : Bool) (rows : List (Term n)) (w : Fin n → Bool) :
    valid (table widthThree rows).script w=rows.any (fun row => truth row w) := by
  unfold table
  rw [prepend_valid,PrefixClauses.emit_valid]
  simpa only [List.any_map,Function.comp_def,id_eq] using
    congrArg (fun bs : List Bool => bs.any id) (support_bits rows w)

theorem table_shape {n : Nat} (widthThree : Bool) (terms : List (Term n)) :
    let r := table widthThree terms
    let extra := if widthThree then terms.length-3 else 0
    r.dimension=n+gates terms+extra ∧
      (rows r.script).length=3*gates terms+1+3*extra ∧
      ((rows r.script).map List.length).sum=7*gates terms+terms.length+6*extra := by
  let support := supports terms
  let b := PrefixClauses.emit widthThree support.literals
  let extra := if widthThree then terms.length-3 else 0
  have known := support_shape terms
  change support.literals.length=terms.length ∧ Program.helperCost support.program=gates terms ∧
    Program.clauseCost support.program=3*gates terms ∧ Program.occurrenceCost support.program=7*gates terms ∧
    Program.Bounded support.program 3 at known
  obtain ⟨nLit,h,m,l,_⟩ := known
  have dims := Program.dimensions support.program
  let bExtra := PrefixClauses.extras widthThree support.literals
  have sizes := PrefixClauses.emit_parameters widthThree support.literals
  change b.dimension=support.N+bExtra ∧ (rows b.script).length=1+3*bExtra ∧
    ((rows b.script).map List.length).sum=support.literals.length+6*bExtra at sizes
  obtain ⟨bn,bm,bl⟩ := sizes
  have pref := prepend_parameters support.program b.script
  have same : bExtra=extra := by
    unfold bExtra extra PrefixClauses.extras
    rw [nLit]
  change b.dimension=n+gates terms+extra ∧
    (rows (prepend support.program b.script)).length=3*gates terms+1+3*extra ∧
    ((rows (prepend support.program b.script)).map List.length).sum=7*gates terms+terms.length+6*extra
  rw [same] at bn bm bl
  omega

theorem table_width {n : Nat} (terms : List (Term n)) : Bounded (table true terms).script 3 := by
  unfold table PrefixClauses.emit
  exact prepend_bounded _ _ 3 (support_shape terms).2.2.2.2 (PrefixClauses.bounded _)

end NPFormal.TableSupports
