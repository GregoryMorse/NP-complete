import NPFormal.BooleanCells
import NPFormal.GuardedPrograms
import QuadraticMonomials
import QuadraticOrPenalty
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatQuadraticTape
open GadgetSubstitution FunctionalBlocks GuardedPrograms QuadraticMonomials

abbrev Wire (n : Nat) := Signed (Fin n)

def orPolynomial {n : Nat} (a b z : Wire n) : Polynomial n :=
  let c := QuadraticOrPenalty.direct
  literal c.a a ++ literal c.b b ++ literal c.z z ++
    product c.ab a b ++ product c.az a z ++ product c.bz b z

theorem or_eval {n : Nat} (a b z : Wire n) (w : Fin n → Bool) :
    eval (orPolynomial a b z) w=QuadraticOrPenalty.direct.value (a.eval w) (b.eval w) (z.eval w) := by
  rw [orPolynomial]
  simp only [eval_append,eval_literal,eval_product,QuadraticOrPenalty.Polynomial.value]
  simp [QuadraticOrPenalty.direct,IntegerSums.bit,QuadraticOrPenalty.bit]

inductive Terminal (n : Nat)
  | empty
  | unit (a : Wire n)
  | pair (a b : Wire n)

def Terminal.row {n : Nat} : Terminal n → List (Wire n)
  | .empty => []
  | .unit a => [a]
  | .pair a b => [a,b]

def Terminal.polynomial {n : Nat} : Terminal n → Polynomial n
  | .empty => constant 1
  | .unit a => constant 1 ++ literal (-1) a
  | .pair a b => constant 1 ++ literal (-1) a ++ literal (-1) b ++ product 1 a b

theorem Terminal.correct {n : Nat} (t : Terminal n) (w : Fin n → Bool) :
    0≤eval t.polynomial w ∧
      (eval t.polynomial w=0 ↔ t.row.any (fun l => l.eval w)=true) := by
  cases t with
  | empty => simp [Terminal.polynomial,Terminal.row]
  | unit a => cases av : a.eval w <;> simp [Terminal.polynomial,Terminal.row,eval_append,av,IntegerSums.bit]
  | pair a b => cases av : a.eval w <;> cases bv : b.eval w <;>
      simp [Terminal.polynomial,Terminal.row,eval_append,av,bv,IntegerSums.bit]

structure Plan (n : Nat) where
  dim : Nat
  script : Script n dim
  polynomial : Polynomial dim
  correct : ∀ w,0≤eval polynomial w ∧
    (eval polynomial w=0 ↔ evaluate .cnf (rows script) w=true)

def start (n : Nat) : Plan n where
  dim := n
  script := .pure (.nil n)
  polynomial := []
  correct w := by simp [eval,IntegerSums.total,rows,Program.rows,evaluate]

def appendOr {n : Nat} (p : Plan n) (a b : Wire p.dim) : Plan n where
  dim := p.dim+1
  script := .block p.script (BooleanCells.disj a b)
  polynomial := rename (Fin.castAdd 1) p.polynomial ++
    orPolynomial (signedInput a) (signedInput b) (helper p.dim 1 0)
  correct w := by
    let layout := PrivateLayout.join p.dim 1 Bool
    let word := layout.decode w
    have same : layout.encode (word.1,word.2)=w := layout.encode_decode w
    rw [← same,eval_append,eval_rename,or_eval]
    have head := p.correct word.1
    have cell := QuadraticOrPenalty.direct_correct (a.eval word.1) (b.eval word.1) (word.2 0)
    rw [signedInput_eval,signedInput_eval,helper_eval]
    have projected : layout.encode (word.1,word.2) ∘ Fin.castAdd 1=word.1 :=
      congrArg Prod.fst (layout.decode_encode (word.1,word.2))
    rw [projected]
    change 0 ≤ eval p.polynomial word.1 +
      QuadraticOrPenalty.direct.value (a.eval word.1) (b.eval word.1) (word.2 0) ∧ _
    have block := BooleanCells.or_semantics a b word.1 word.2
    rw [BooleanCells.values_iff] at block
    have readSame : FunctionalBlocks.read (layout.encode (word.1,word.2))=word.1 :=
      congrArg Prod.fst (layout.decode_encode (word.1,word.2))
    rw [rows,frame_semantics,readSame]
    erw [block]
    refine ⟨by omega,⟨fun h => ⟨head.2.mp (by omega),cell.2.mp (by omega)⟩,?_⟩⟩
    intro both
    have zero := head.2.mpr both.1
    have gate := cell.2.mpr both.2
    omega

def appendTerminal {n : Nat} (p : Plan n) (t : Terminal p.dim) : Plan n where
  dim := p.dim
  script := .constrain p.script [t.row]
  polynomial := p.polynomial ++ t.polynomial
  correct w := by
    have head := p.correct w
    have terminal := t.correct w
    have pin : evaluate .cnf [t.row] w=t.row.any (fun l => l.eval w) := by
      simp [evaluate,rowTruth,List.any_map,Function.comp_def]
    rw [eval_append,rows,evaluate_append,pin,Bool.and_eq_true]
    refine ⟨by omega,⟨fun h => ⟨head.2.mp (by omega),terminal.2.mp (by omega)⟩,?_⟩⟩
    intro both
    have zero := head.2.mpr both.1
    have pin := terminal.2.mpr both.2
    omega

private theorem prefix_shorter {m : Nat} (a b c : Wire m) (rest : List (Wire m)) :
    (helper m 1 0::(c::rest).map (signedInput (h:=1))).length < (a::b::c::rest).length := by
  simp

def emitRow {n : Nat} (p : Plan n) (row : List (Wire p.dim)) : Plan n :=
  match row with
  | [] => appendTerminal p .empty
  | [a] => appendTerminal p (.unit a)
  | [a,b] => appendTerminal p (.pair a b)
  | a::b::c::rest =>
    emitRow (appendOr p a b) (helper p.dim 1 0::(c::rest).map (signedInput (h:=1)))
termination_by row.length
decreasing_by exact prefix_shorter a b c rest

theorem emit_row_dim {n : Nat} (p : Plan n) (row : List (Wire p.dim)) :
    (emitRow p row).dim=p.dim+(row.length-2) := by
  match row with
  | [] | [_] | [_,_] => rw [emitRow]; rfl
  | a::b::c::rest =>
    rw [emitRow,emit_row_dim]
    simp only [appendOr,List.length_cons,List.length_map]
    omega
termination_by row.length
decreasing_by exact prefix_shorter a b c rest

theorem terminal_valid {n : Nat} (p : Plan n) (t : Terminal p.dim) (w : Fin n → Bool) :
    valid (appendTerminal p t).script w =
      (valid p.script w && t.row.any (fun l => l.eval (Program.eval (program p.script) w))) := by
  simp [appendTerminal,constrain_valid,evaluate,rowTruth,List.any_map,Function.comp_def]

theorem emit_row_valid {n : Nat} (p : Plan n) (row : List (Wire p.dim)) (w : Fin n → Bool) :
    valid (emitRow p row).script w =
      (valid p.script w && row.any (fun l => l.eval (Program.eval (program p.script) w))) := by
  match row with
  | [] => rw [emitRow,terminal_valid]; rfl
  | [a] => rw [emitRow,terminal_valid]; rfl
  | [a,b] => rw [emitRow,terminal_valid]; rfl
  | a::b::c::rest =>
    rw [emitRow,emit_row_valid]
    simp [appendOr,program,Program.eval,BooleanCells.disj,BooleanCells.values,
      List.any_map,Function.comp_def,Bool.or_assoc]
termination_by row.length
decreasing_by exact prefix_shorter a b c rest

def emit {n : Nat} (p : Plan n) : Formula (Fin n) → Plan n
  | [] => p
  | row::rest => emit (emitRow p (row.map (liftLiteral p.script))) rest

def helpers {n : Nat} (rows : Formula (Fin n)) : Nat := (rows.map (fun row => row.length-2)).sum

theorem emit_dim {n : Nat} (p : Plan n) (rows : Formula (Fin n)) :
    (emit p rows).dim=p.dim+helpers rows := by
  induction rows generalizing p with
  | nil => rfl
  | cons row rest ih => simp [emit,ih,emit_row_dim,helpers,Nat.add_assoc]

theorem emit_valid {n : Nat} (p : Plan n) (source : Formula (Fin n)) (w : Fin n → Bool) :
    valid (emit p source).script w = (valid p.script w && evaluate .cnf source w) := by
  induction source generalizing p with
  | nil => simp [emit,evaluate]
  | cons row rest ih =>
    simp [emit,ih,emit_row_valid,evaluate,rowTruth,List.any_map,Function.comp_def,Bool.and_assoc]

end NPFormal.SatQuadraticTape
