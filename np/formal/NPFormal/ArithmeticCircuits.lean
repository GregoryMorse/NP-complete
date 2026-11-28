import NPFormal.WordCircuits
import NPFormal.ConstantComparison
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ArithmeticCircuits
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def total {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (w : Fin n → Bool) : Nat :=
  WordCircuits.value ((WordCircuits.inputs pairs (WordCircuits.falseInput w)).map Prod.fst)+
    WordCircuits.value ((WordCircuits.inputs pairs (WordCircuits.falseInput w)).map Prod.snd)

def sumAtMost {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) : ConstantComparison.Result n :=
  let word := WordCircuits.withFalse pairs
  let comparison := ConstantComparison.compileLSB word.sums bound (WordCircuits.falsePort pairs).neg
  ⟨comparison.dimension,prepend word.program comparison.script,comparison.equal⟩

theorem modular_valid {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat)
    (small : bound<2^pairs.length) (w : Fin n → Bool) :
    valid (sumAtMost pairs bound).script w=decide (total pairs w%2^pairs.length≤bound) := by
  have wordLength := (WordCircuits.withFalse_parameters pairs).2.1
  have within : bound<2^(WordCircuits.withFalse pairs).sums.length := by rw [wordLength];exact small
  change valid (prepend (WordCircuits.withFalse pairs).program
    (ConstantComparison.compileLSB (WordCircuits.withFalse pairs).sums bound (WordCircuits.falsePort pairs).neg).script) w=_
  rw [prepend_valid,ConstantComparison.compileLSB_valid _ bound _ within]
  simp only [eval_neg,WordCircuits.falsePort_eval,Bool.not_false,Bool.not_true,Bool.false_or]
  change decide (WordCircuits.value (WordCircuits.state (WordCircuits.withFalse pairs) w).1≤bound)=_
  rw [WordCircuits.withFalse_mod]
  rfl

theorem integer_valid {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat)
    (small : bound<2^pairs.length) (w : Fin n → Bool) (noOverflow : total pairs w<2^pairs.length) :
    valid (sumAtMost pairs bound).script w=decide (total pairs w≤bound) := by
  rw [modular_valid pairs bound small,Nat.mod_eq_of_lt noOverflow]

def output {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) : CNF :=
  GuardedPrograms.output (sumAtMost pairs bound).script

def rawWitnesses {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) (small : bound<2^pairs.length) :
    WitnessEquiv {w : Fin n → Bool // decide (total pairs w%2^pairs.length≤bound)=true}
      {w : Fin (sumAtMost pairs bound).dimension → Bool // evaluate .cnf (rows (sumAtMost pairs bound).script) w=true} :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (sumAtMost pairs bound).script w=true
    rw [modular_valid pairs bound small])).trans (GuardedPrograms.rawWitnesses (sumAtMost pairs bound).script)

def ordinaryWitnesses {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) (small : bound<2^pairs.length) :
    WitnessEquiv {w : Fin n → Bool // decide (total pairs w%2^pairs.length≤bound)=true}
      (Solutions satProblem (output pairs bound)) :=
  (rawWitnesses pairs bound small).trans
    (FiniteCNF.formulaWitnesses (sumAtMost pairs bound).dimension (rows (sumAtMost pairs bound).script))

def strictWitnesses {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) (small : bound<2^pairs.length) :
    WitnessEquiv (({w : Fin n → Bool // decide (total pairs w%2^pairs.length≤bound)=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((sumAtMost pairs bound).dimension+1)
        (CNFFreeBit.rows (rows (sumAtMost pairs bound).script)))) :=
  taggedWitnesses (rows (sumAtMost pairs bound).script) (rawWitnesses pairs bound small)

theorem count_eq {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) (small : bound<2^pairs.length) :
    EncodingBounds.modelCount (sumAtMost pairs bound).dimension (PalomarBridge.formula (output pairs bound)) =
      ((CanonicalColumns.columns n).values.filter (fun w => decide (total pairs w%2^pairs.length≤bound))).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses pairs bound small)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => decide (total pairs w%2^pairs.length≤bound)))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

theorem strict_count_eq {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) (small : bound<2^pairs.length) :
    EncodingBounds.modelCount ((sumAtMost pairs bound).dimension+1) (PalomarBridge.formula
      (FiniteCNF.formula ((sumAtMost pairs bound).dimension+1) (CNFFreeBit.rows (rows (sumAtMost pairs bound).script)))) =
      ((CanonicalColumns.columns n).values.filter (fun w => decide (total pairs w%2^pairs.length≤bound))).length*2 := by
  have counted := tagged_count (rows (sumAtMost pairs bound).script) (rawWitnesses pairs bound small)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => decide (total pairs w%2^pairs.length≤bound)))
  exact counted.trans (congrArg (fun v : Nat => v*2) (FiniteModels.filterEnumeration_length _ _))

theorem parameters {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) :
    (sumAtMost pairs bound).dimension=n+1+3*pairs.length+(pairs.length-1) ∧
    (rows (sumAtMost pairs bound).script).length=1+10*pairs.length+3*(pairs.length-1)+ConstantComparison.zeroDigits pairs.length bound ∧
    ((rows (sumAtMost pairs bound).script).map List.length).sum=1+30*pairs.length+7*(pairs.length-1)+2*ConstantComparison.zeroDigits pairs.length bound := by
  have word := WordCircuits.withFalse_parameters pairs
  have comparison := ConstantComparison.compileLSB_parameters
    (WordCircuits.withFalse pairs).sums bound (WordCircuits.falsePort pairs).neg
  have composed := prepend_parameters (WordCircuits.withFalse pairs).program
    (ConstantComparison.compileLSB (WordCircuits.withFalse pairs).sums bound (WordCircuits.falsePort pairs).neg).script
  simp only [word.2.1] at comparison
  have dimension : (sumAtMost pairs bound).dimension=(WordCircuits.withFalse pairs).dimension+(pairs.length-1) := comparison.1
  have wordCosts := Program.parameters (WordCircuits.withFalse pairs).program
  have costs : (rows (sumAtMost pairs bound).script).length=
      Program.clauseCost (WordCircuits.withFalse pairs).program+
        ConstantComparison.clauses (ConstantComparison.compileLSB (WordCircuits.withFalse pairs).sums bound (WordCircuits.falsePort pairs).neg) ∧
      ((rows (sumAtMost pairs bound).script).map List.length).sum=
        Program.occurrenceCost (WordCircuits.withFalse pairs).program+
          ConstantComparison.literals (ConstantComparison.compileLSB (WordCircuits.withFalse pairs).sums bound (WordCircuits.falsePort pairs).neg) := composed
  omega

theorem bounded {n : Nat} (pairs : WordCircuits.Inputs (n+1)) (bound : Nat) :
    GuardedPrograms.Bounded (sumAtMost pairs bound).script 3 :=
  prepend_bounded (WordCircuits.withFalse pairs).program
    (ConstantComparison.compileLSB (WordCircuits.withFalse pairs).sums bound (WordCircuits.falsePort pairs).neg).script 3
    (WordCircuits.withFalse_bounded pairs)
    (ConstantComparison.bounded (ConstantComparison.bind (WordCircuits.withFalse pairs).sums.reverse bound) (WordCircuits.falsePort pairs).neg)

end NPFormal.ArithmeticCircuits
