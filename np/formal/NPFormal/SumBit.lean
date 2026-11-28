import NPFormal.BooleanCells
import NPFormal.WordCircuits
import NPFormal.OrdinaryPadding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SumBit
open GadgetSubstitution FunctionalBlocks

/-- The final sum bit needs parity only; no outgoing carry is constructed. -/
def compile {n : Nat} (a b c : Signed (Fin n)) : Program n (n+2) :=
  let first : Program n (n+1) := .snoc (.nil n) (BooleanCells.xor a b)
  let last : Block (n+1) 1 := BooleanCells.xor (helper n 1 0) (signedInput (h:=1) c)
  Program.snoc (m:=n+1) (h:=1) first last

def sum {n : Nat} : Signed (Fin (n+2)) := helper (n+1) 1 0

theorem value {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) :
    sum.eval (Program.eval (compile a b c) w)=Bool.xor (Bool.xor (a.eval w) (b.eval w)) (c.eval w) := by
  simp [sum,compile,Program.eval,BooleanCells.xor,BooleanCells.values]

theorem parameters {n : Nat} (a b c : Signed (Fin n)) :
    Program.helperCost (compile a b c)=2 ∧ Program.clauseCost (compile a b c)=8 ∧
      Program.occurrenceCost (compile a b c)=24 := by
  simp [compile,Program.helperCost,Program.clauseCost,Program.occurrenceCost,BooleanCells.xor,BooleanCells.xorRows]

theorem bounded {n : Nat} (a b c : Signed (Fin n)) : Program.Bounded (compile a b c) 3 :=
  ⟨⟨trivial,(BooleanCells.width a b).2.2⟩,(BooleanCells.width _ _).2.2⟩

def withFalse {n : Nat} (a b c : Signed (Fin (n+1))) : Program n (n+3) :=
  Program.concat (WordCircuits.falsePrefix n) (compile a b c)

theorem withFalse_value {n : Nat} (a b c : Signed (Fin (n+1))) (w : Fin n → Bool) :
    (sum (n:=n+1)).eval (Program.eval (withFalse a b c) w)=
      Bool.xor (Bool.xor (a.eval (Program.eval (WordCircuits.falsePrefix n) w))
        (b.eval (Program.eval (WordCircuits.falsePrefix n) w)))
        (c.eval (Program.eval (WordCircuits.falsePrefix n) w)) := by
  rw [withFalse,Program.concat_eval]
  exact value a b c (Program.eval (WordCircuits.falsePrefix n) w)

def output {n : Nat} (a b c : Signed (Fin n)) : CNF :=
  FiniteCNF.formula (n+2) (Program.rows (compile a b c))

def ordinaryWitnesses {n : Nat} (a b c : Signed (Fin n)) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (output a b c)) := Program.ordinaryWitnesses (compile a b c)

def strictWitnesses {n : Nat} (a b c : Signed (Fin n)) :
    WitnessEquiv ((Fin n → Bool) × Bool) (Solutions satProblem (OrdinaryPadding.output (output a b c))) :=
  OrdinaryPadding.witnesses (ordinaryWitnesses a b c)

theorem count_eq {n : Nat} (a b c : Signed (Fin n)) :
    EncodingBounds.modelCount (n+2) (PalomarBridge.formula (output a b c))=2^n := Program.count_eq (compile a b c)

end NPFormal.SumBit
