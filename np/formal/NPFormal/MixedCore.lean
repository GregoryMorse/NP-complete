import NPFormal.WeightedRows
import NPFormal.PrefixClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MixedBlocks
open GadgetSubstitution FunctionalBlocks GuardedPrograms

/-- Original-coordinate clauses and normalized unsigned weighted rows. -/
inductive Piece (n : Nat) where
  | clause (row : List (Signed (Fin n)))
  | arithmetic (bitCount : Nat) (terms : List (WeightedWords.Term n)) (bound : Nat)
      (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount)

def Nondegenerate {n : Nat} : Piece n → Prop
  | .clause _ => True
  | .arithmetic bitCount terms _ _ _ => 0<bitCount*terms.length

def width {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => if widthThree then min 3 row.length else row.length
  | .arithmetic _ _ _ _ _ => 3

def maximum {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : Nat :=
  (pieces.map (width widthThree)).foldr Nat.max 0

theorem member_width {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (piece : Piece n)
    (member : piece∈pieces) : width widthThree piece≤maximum widthThree pieces := by
  induction pieces with
  | nil => cases member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with equal | later
    · rw [equal]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

def accepts {n : Nat} : Piece n → (Fin n → Bool) → Bool
  | .clause row,w => row.any (fun l => l.eval w)
  | .arithmetic _ terms bound _ _,w => decide (WeightedWords.total terms w≤bound)

def helpers {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => PrefixClauses.extras widthThree row
  | .arithmetic bitCount terms _ _ _ => 3*bitCount*terms.length+(bitCount-1)

def clauses {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => 1+3*PrefixClauses.extras widthThree row
  | .arithmetic bitCount terms bound _ _ =>
      10*bitCount*terms.length+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound

def literals {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => row.length+6*PrefixClauses.extras widthThree row
  | .arithmetic bitCount terms bound _ _ =>
      30*bitCount*terms.length+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound

structure State (n : Nat) where
  dimension : Nat
  script : Script n dimension
  zero : Signed (Fin dimension)
  zero_false : ∀ w,zero.eval (Program.eval (program script) w)=false

def initial (n : Nat) : State n :=
  ⟨n+1,.pure (WordCircuits.falsePrefix n),helper n 1 0,WeightedWords.falseInput_zero⟩

def append {n : Nat} (state : State n) {N : Nat} (suffix : Script state.dimension N) : State n where
  dimension := N
  script := concat state.script suffix
  zero := Program.liftLiteral (program suffix) state.zero
  zero_false w := by
    rw [concat_program,Program.concat_eval,Program.liftLiteral_eval]
    exact state.zero_false w

theorem append_valid {n : Nat} (state : State n) {N : Nat} (suffix : Script state.dimension N)
    (w : Fin n → Bool) : valid (append state suffix).script w=
      (valid state.script w && valid suffix (Program.eval (program state.script) w)) :=
  concat_valid state.script suffix w

theorem append_parameters {n : Nat} (state : State n) {N : Nat} (suffix : Script state.dimension N) :
    (rows (append state suffix).script).length=(rows state.script).length+(rows suffix).length ∧
    ((rows (append state suffix).script).map List.length).sum=
      ((rows state.script).map List.length).sum+((rows suffix).map List.length).sum :=
  concat_parameters state.script suffix

end NPFormal.MixedBlocks
