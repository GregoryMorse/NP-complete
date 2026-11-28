import NPFormal.SeededWords
import NPFormal.WeightedRows
import NPFormal.OrdinaryPadding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SeededRows
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def compile {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) : ConstantComparison.Result n :=
  WeightedRows.compareWord (SeededWords.compile bitCount terms zero) bound

theorem modular_valid {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (small : bound<2^bitCount) (w : Fin n → Bool)
    (falseZero : zero.eval w=false) :
    valid (compile bitCount terms zero bound).script w=decide (WeightedWords.total terms w%2^bitCount≤bound) := by
  rw [compile,WeightedRows.compareWord_valid _ _ small w
    (by rw [SeededWords.compile_zero];exact falseZero),SeededWords.modular _ _ _ _ falseZero]

theorem integer_valid {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (small : bound<2^bitCount)
    (capacity : WeightedWords.mass terms<2^bitCount) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    valid (compile bitCount terms zero bound).script w=decide (WeightedWords.total terms w≤bound) := by
  rw [modular_valid _ _ _ _ small _ falseZero,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (WeightedWords.total_le_mass terms w) capacity)]

theorem parameters {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) :
    (compile bitCount terms zero bound).dimension=n+3*bitCount*(terms.length-1)+(bitCount-1) ∧
    (rows (compile bitCount terms zero bound).script).length=
      10*bitCount*(terms.length-1)+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (compile bitCount terms zero bound).script).map List.length).sum=
      30*bitCount*(terms.length-1)+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have sum := SeededWords.parameters bitCount terms zero
  have comparison := WeightedRows.compareWord_parameters (SeededWords.compile bitCount terms zero) bound
  dsimp only [compile]
  dsimp only [SeededWords.additions] at sum
  omega

theorem bounded {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) : Bounded (compile bitCount terms zero bound).script 3 :=
  WeightedRows.compareWord_bounded (SeededWords.compile bitCount terms zero) bound (SeededWords.bounded _ _ _)

/-- A sufficient exact width condition; it deliberately excludes unary one-bit rows. -/
theorem width_three {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (nonempty : 0<bitCount*(terms.length-1)+(bitCount-1)) :
    ClauseCosts.width (rows (compile bitCount terms zero bound).script)=3 := by
  have sizes := parameters bitCount terms zero bound
  have expensive : 2*(rows (compile bitCount terms zero bound).script).length<
      ((rows (compile bitCount terms zero bound).script).map List.length).sum := by
    simp only [Nat.mul_assoc] at sizes
    omega
  exact ClauseCosts.width_three_of_cost _ (GuardedPrograms.width _ 3 (bounded _ _ _ _)) expensive

theorem reference_savings {n : Nat} (bitCount : Nat) (first : WeightedWords.Term n)
    (rest : List (WeightedWords.Term n)) (zero : Signed (Fin n)) (bound : Nat) :
    (WeightedRows.compile bitCount (first::rest) zero bound).dimension=
      (compile bitCount (first::rest) zero bound).dimension+3*bitCount ∧
    (rows (WeightedRows.compile bitCount (first::rest) zero bound).script).length=
      (rows (compile bitCount (first::rest) zero bound).script).length+10*bitCount ∧
    ((rows (WeightedRows.compile bitCount (first::rest) zero bound).script).map List.length).sum=
      ((rows (compile bitCount (first::rest) zero bound).script).map List.length).sum+30*bitCount := by
  have old := WeightedRows.parameters bitCount (first::rest) zero bound
  have new := parameters bitCount (first::rest) zero bound
  simp only [List.length_cons,Nat.add_sub_cancel,Nat.mul_succ] at old new
  omega

def withFalse {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) :
    ConstantComparison.Result n :=
  let row := compile bitCount terms (helper n 1 0) bound
  ⟨row.dimension,prepend (WordCircuits.falsePrefix n) row.script,row.equal⟩

theorem withFalse_modular {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (w : Fin n → Bool) :
    valid (withFalse bitCount terms bound).script w=
      decide (WeightedWords.total terms (WordCircuits.falseInput w)%2^bitCount≤bound) := by
  change valid (prepend (WordCircuits.falsePrefix n) (compile bitCount terms (helper n 1 0) bound).script) w=_
  rw [prepend_valid]
  exact modular_valid _ _ _ _ small _ (WeightedWords.falseInput_zero w)

theorem withFalse_integer {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) (w : Fin n → Bool) :
    valid (withFalse bitCount terms bound).script w=
      decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound) := by
  rw [withFalse_modular _ _ _ small,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (WeightedWords.total_le_mass terms _) capacity)]

theorem withFalse_parameters {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) :
    (withFalse bitCount terms bound).dimension=n+1+3*bitCount*(terms.length-1)+(bitCount-1) ∧
    (rows (withFalse bitCount terms bound).script).length=
      1+10*bitCount*(terms.length-1)+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (withFalse bitCount terms bound).script).map List.length).sum=
      1+30*bitCount*(terms.length-1)+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have row := parameters bitCount terms (helper n 1 0) bound
  have combined := prepend_parameters (WordCircuits.falsePrefix n) (compile bitCount terms (helper n 1 0) bound).script
  simp only [WordCircuits.falsePrefix,Program.clauseCost,Program.occurrenceCost,BooleanCells.falseValue,
    BooleanCells.falseRows,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at combined
  change (withFalse bitCount terms bound).dimension=_ ∧ _
  have dimension : (withFalse bitCount terms bound).dimension=
    n+1+3*bitCount*(terms.length-1)+(bitCount-1) := row.1
  change (rows (withFalse bitCount terms bound).script).length=_ ∧
    ((rows (withFalse bitCount terms bound).script).map List.length).sum=_ at combined
  omega

def source {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat)
    (w : Fin n → Bool) : Bool := decide (WeightedWords.total terms (WordCircuits.falseInput w)%2^bitCount≤bound)

def ordinaryWitnesses {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    WitnessEquiv {w : Fin n → Bool // source bitCount terms bound w=true}
      (Solutions satProblem (GuardedPrograms.output (withFalse bitCount terms bound).script)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (withFalse bitCount terms bound).script w=true
    rw [withFalse_modular _ _ _ small];rfl)).trans
      (GuardedPrograms.ordinaryWitnesses (withFalse bitCount terms bound).script)

theorem encode_eval {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount)
    (w : {w : Fin n → Bool // source bitCount terms bound w=true}) :
    ((ordinaryWitnesses bitCount terms bound small).encode w).val=
      Program.eval (program (withFalse bitCount terms bound).script) w.val := by
  change ((GuardedPrograms.rawWitnesses (withFalse bitCount terms bound).script).encode ⟨w.val,_⟩).val=_
  exact GuardedPrograms.encode_eval _ _

theorem count_eq {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    EncodingBounds.modelCount (withFalse bitCount terms bound).dimension
      (PalomarBridge.formula (GuardedPrograms.output (withFalse bitCount terms bound).script))=
      ((CanonicalColumns.columns n).values.filter (source bitCount terms bound)).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses bitCount terms bound small)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (source bitCount terms bound))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

def strictOutput {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) : CNF :=
  OrdinaryPadding.output (GuardedPrograms.output (withFalse bitCount terms bound).script)

def strictWitnesses {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    WitnessEquiv (({w : Fin n → Bool // source bitCount terms bound w=true}) × Bool)
      (Solutions satProblem (strictOutput bitCount terms bound)) :=
  OrdinaryPadding.witnesses (ordinaryWitnesses bitCount terms bound small)

theorem strict_count_eq {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    EncodingBounds.modelCount (strictOutput bitCount terms bound).n
      (PalomarBridge.formula (strictOutput bitCount terms bound))=
      ((CanonicalColumns.columns n).values.filter (source bitCount terms bound)).length*2 := by
  rw [strictOutput,OrdinaryPadding.count_factor]
  exact congrArg (fun count : Nat => count*2) (count_eq bitCount terms bound small)

def integerWitnesses {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) :
    WitnessEquiv {w : Fin n → Bool // decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound)=true}
      (Solutions satProblem (GuardedPrograms.output (withFalse bitCount terms bound).script)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (withFalse bitCount terms bound).script w=true
    rw [withFalse_integer _ _ _ small capacity])).trans
      (GuardedPrograms.ordinaryWitnesses (withFalse bitCount terms bound).script)

theorem integer_count_eq {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) :
    EncodingBounds.modelCount (withFalse bitCount terms bound).dimension
      (PalomarBridge.formula (GuardedPrograms.output (withFalse bitCount terms bound).script))=
      ((CanonicalColumns.columns n).values.filter
        (fun w => decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound))).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (integerWitnesses bitCount terms bound small capacity)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n)
      (fun w => decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound)))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

end NPFormal.SeededRows
