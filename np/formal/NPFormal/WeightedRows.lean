import NPFormal.WeightedWords
import NPFormal.GuardedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedRows
open GadgetSubstitution FunctionalBlocks GuardedPrograms

/-- Compare any total word program; its sum algorithm is independent of this compiler. -/
def compareWord {n bitCount : Nat} (sum : WeightedWords.Result n bitCount) (bound : Nat) :
    ConstantComparison.Result n :=
  let comparison := ConstantComparison.compileLSB sum.word bound sum.zero.neg
  ⟨comparison.dimension,prepend sum.program comparison.script,comparison.equal⟩

theorem compareWord_valid {n bitCount : Nat} (sum : WeightedWords.Result n bitCount)
    (bound : Nat) (small : bound<2^bitCount) (w : Fin n → Bool)
    (falseZero : WeightedWords.zeroValue sum w=false) :
    valid (compareWord sum bound).script w=decide (WeightedWords.value sum w≤bound) := by
  have within : bound<2^sum.word.length := by rw [sum.word_length];exact small
  change valid (prepend sum.program (ConstantComparison.compileLSB sum.word bound sum.zero.neg).script) w=_
  rw [prepend_valid,ConstantComparison.compileLSB_valid _ bound _ within]
  change sum.zero.eval (Program.eval sum.program w)=false at falseZero
  simp only [eval_neg,falseZero,Bool.not_false,Bool.not_true,Bool.false_or]
  rfl

theorem compareWord_parameters {n bitCount : Nat} (sum : WeightedWords.Result n bitCount) (bound : Nat) :
    (compareWord sum bound).dimension=sum.dimension+(bitCount-1) ∧
    (rows (compareWord sum bound).script).length=
      Program.clauseCost sum.program+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (compareWord sum bound).script).map List.length).sum=
      Program.occurrenceCost sum.program+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have comparison := ConstantComparison.compileLSB_parameters sum.word bound sum.zero.neg
  rw [sum.word_length] at comparison
  have combined := prepend_parameters sum.program (ConstantComparison.compileLSB sum.word bound sum.zero.neg).script
  change (compareWord sum bound).dimension=_ ∧ _
  have dimension : (compareWord sum bound).dimension=sum.dimension+(bitCount-1) := comparison.1
  change (rows (compareWord sum bound).script).length=_ ∧
    ((rows (compareWord sum bound).script).map List.length).sum=_ at combined
  dsimp only [ConstantComparison.clauses,ConstantComparison.literals] at comparison
  omega

theorem compareWord_bounded {n bitCount : Nat} (sum : WeightedWords.Result n bitCount) (bound : Nat)
    (proper : Program.Bounded sum.program 3) : Bounded (compareWord sum bound).script 3 :=
  prepend_bounded sum.program (ConstantComparison.compileLSB sum.word bound sum.zero.neg).script 3 proper
    (ConstantComparison.bounded _ _)

def compile {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) : ConstantComparison.Result n :=
  compareWord (WeightedWords.compile bitCount terms zero) bound

theorem modular_valid {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (small : bound<2^bitCount) (w : Fin n → Bool)
    (falseZero : zero.eval w=false) : valid (compile bitCount terms zero bound).script w=
      decide (WeightedWords.total terms w%2^bitCount≤bound) := by
  rw [compile,compareWord_valid _ _ small w (by rw [WeightedWords.compile_zero];exact falseZero),
    WeightedWords.modular bitCount terms zero w falseZero]

theorem integer_valid {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (small : bound<2^bitCount)
    (capacity : WeightedWords.mass terms<2^bitCount) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    valid (compile bitCount terms zero bound).script w=decide (WeightedWords.total terms w≤bound) := by
  rw [modular_valid bitCount terms zero bound small w falseZero,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (WeightedWords.total_le_mass terms w) capacity)]

theorem parameters {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) :
    (compile bitCount terms zero bound).dimension=n+3*bitCount*terms.length+(bitCount-1) ∧
    (rows (compile bitCount terms zero bound).script).length=
      10*bitCount*terms.length+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (compile bitCount terms zero bound).script).map List.length).sum=
      30*bitCount*terms.length+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have sum := WeightedWords.parameters bitCount terms zero
  have combined := compareWord_parameters (WeightedWords.compile bitCount terms zero) bound
  dsimp only [compile]
  omega

theorem bounded {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) : Bounded (compile bitCount terms zero bound).script 3 :=
  compareWord_bounded (WeightedWords.compile bitCount terms zero) bound (WeightedWords.bounded _ _ _)

theorem width_eq {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (nonempty : 0<bitCount*terms.length) :
    ClauseCosts.width (rows (compile bitCount terms zero bound).script)=3 := by
  have sizes := parameters bitCount terms zero bound
  have expensive : 2*(rows (compile bitCount terms zero bound).script).length<
      ((rows (compile bitCount terms zero bound).script).map List.length).sum := by
    simp only [Nat.mul_assoc] at sizes
    omega
  exact ClauseCosts.width_three_of_cost _ (GuardedPrograms.width _ 3 (bounded _ _ _ _)) expensive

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
  exact modular_valid bitCount terms (helper n 1 0) bound small (WordCircuits.falseInput w)
    (WeightedWords.falseInput_zero w)

theorem withFalse_integer {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) (w : Fin n → Bool) :
    valid (withFalse bitCount terms bound).script w=
      decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound) := by
  rw [withFalse_modular bitCount terms bound small,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (WeightedWords.total_le_mass terms _) capacity)]

theorem withFalse_parameters {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) :
    (withFalse bitCount terms bound).dimension=n+1+3*bitCount*terms.length+(bitCount-1) ∧
    (rows (withFalse bitCount terms bound).script).length=
      1+10*bitCount*terms.length+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (withFalse bitCount terms bound).script).map List.length).sum=
      1+30*bitCount*terms.length+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have row := parameters bitCount terms (helper n 1 0) bound
  have combined := prepend_parameters (WordCircuits.falsePrefix n) (compile bitCount terms (helper n 1 0) bound).script
  simp only [WordCircuits.falsePrefix,Program.clauseCost,Program.occurrenceCost,BooleanCells.falseValue,
    BooleanCells.falseRows,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at combined
  change (withFalse bitCount terms bound).dimension=_ ∧ _
  have dimension : (withFalse bitCount terms bound).dimension=
    n+1+3*bitCount*terms.length+(bitCount-1) := row.1
  change (rows (withFalse bitCount terms bound).script).length=_ ∧
    ((rows (withFalse bitCount terms bound).script).map List.length).sum=_ at combined
  omega

def ordinaryWitnesses {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) :
    WitnessEquiv {w : Fin n → Bool // decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound)=true}
      (Solutions satProblem (GuardedPrograms.output (withFalse bitCount terms bound).script)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (withFalse bitCount terms bound).script w=true
    rw [withFalse_integer bitCount terms bound small capacity])).trans
      (GuardedPrograms.ordinaryWitnesses (withFalse bitCount terms bound).script)

def strictWitnesses {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) :
    WitnessEquiv (({w : Fin n → Bool // decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound)=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((withFalse bitCount terms bound).dimension+1)
        (CNFFreeBit.rows (rows (withFalse bitCount terms bound).script)))) :=
  taggedWitnesses (rows (withFalse bitCount terms bound).script)
    (((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
      change _ ↔ valid (withFalse bitCount terms bound).script w=true
      rw [withFalse_integer bitCount terms bound small capacity])).trans
        (GuardedPrograms.rawWitnesses (withFalse bitCount terms bound).script))

end NPFormal.WeightedRows
