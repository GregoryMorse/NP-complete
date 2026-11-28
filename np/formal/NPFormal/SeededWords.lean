import NPFormal.WeightedWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SeededWords
open GadgetSubstitution FunctionalBlocks WeightedWords

/-- The first masked term is already a word; no addition or helper is needed. -/
def initialTerm {n : Nat} (bitCount : Nat) (zero : Signed (Fin n)) (term : Term n) : Result n bitCount :=
  ⟨n,.nil n,mask zero term.1 (digits bitCount term.2),by rw [mask_length,digits_length],zero⟩

def compile {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) : Result n bitCount :=
  match terms with
  | [] => initial bitCount zero
  | first::rest => run rest (initialTerm bitCount zero first)

def additions (termCount : Nat) : Nat := termCount-1

theorem initialTerm_zero {n : Nat} (bitCount : Nat) (zero : Signed (Fin n)) (term : Term n)
    (w : Fin n → Bool) : zeroValue (initialTerm bitCount zero term) w=zero.eval w := rfl

theorem initialTerm_value {n : Nat} (bitCount : Nat) (zero : Signed (Fin n)) (term : Term n)
    (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (initialTerm bitCount zero term) w=(if term.1.eval w then term.2 else 0)%2^bitCount := by
  change WordCircuits.value ((mask zero term.1 (digits bitCount term.2)).map (fun l => l.eval w))=_
  rw [mask_value zero term.1 _ w falseZero,digits_value]
  cases flag : term.1.eval w <;> simp [flag]

theorem compile_zero {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n))
    (w : Fin n → Bool) : zeroValue (compile bitCount terms zero) w=zero.eval w := by
  cases terms with
  | nil => rfl
  | cons first rest => exact (run_zero rest _ w).trans (initialTerm_zero bitCount zero first w)

theorem modular {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n))
    (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile bitCount terms zero) w=total terms w%2^bitCount := by
  cases terms with
  | nil => simpa [compile,total] using initial_value bitCount zero w falseZero
  | cons first rest =>
    change value (run rest (initialTerm bitCount zero first)) w=_
    rw [run_value rest (initialTerm bitCount zero first) w falseZero,
      initialTerm_value bitCount zero first w falseZero]
    simp only [total,List.map_cons,List.sum_cons]
    exact (Nat.mod_add_mod _ _ _)

theorem reference_value {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n))
    (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile bitCount terms zero) w=value (WeightedWords.compile bitCount terms zero) w := by
  rw [modular _ _ _ _ falseZero,WeightedWords.modular _ _ _ _ falseZero]

theorem no_overflow {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n))
    (capacity : mass terms<2^bitCount) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile bitCount terms zero) w=total terms w := by
  rw [modular _ _ _ _ falseZero,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (total_le_mass terms w) capacity)]

theorem chosen_width {n : Nat} (terms : List (Term n)) (zero : Signed (Fin n))
    (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile (BinaryWidths.width (mass terms)) terms zero) w=total terms w :=
  no_overflow _ terms zero (BinaryWidths.fits _) w falseZero

theorem parameters {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    (compile bitCount terms zero).dimension=n+3*bitCount*additions terms.length ∧
    Program.helperCost (compile bitCount terms zero).program=3*bitCount*additions terms.length ∧
    Program.clauseCost (compile bitCount terms zero).program=10*bitCount*additions terms.length ∧
    Program.occurrenceCost (compile bitCount terms zero).program=30*bitCount*additions terms.length := by
  cases terms with
  | nil => simp [compile,initial,additions,Program.helperCost,Program.clauseCost,Program.occurrenceCost]
  | cons first rest =>
    simpa [compile,initialTerm,additions,Program.helperCost,Program.clauseCost,Program.occurrenceCost] using
      run_parameters rest (initialTerm bitCount zero first)

/-- Exact savings over the retained reference, including zero-width words. -/
theorem reference_savings {n : Nat} (bitCount : Nat) (first : Term n) (rest : List (Term n))
    (zero : Signed (Fin n)) :
    (WeightedWords.compile bitCount (first::rest) zero).dimension=
      (compile bitCount (first::rest) zero).dimension+3*bitCount ∧
    Program.clauseCost (WeightedWords.compile bitCount (first::rest) zero).program=
      Program.clauseCost (compile bitCount (first::rest) zero).program+10*bitCount ∧
    Program.occurrenceCost (WeightedWords.compile bitCount (first::rest) zero).program=
      Program.occurrenceCost (compile bitCount (first::rest) zero).program+30*bitCount := by
  have old := WeightedWords.parameters bitCount (first::rest) zero
  have new := parameters bitCount (first::rest) zero
  simp only [List.length_cons,additions,Nat.add_sub_cancel,Nat.mul_succ] at old new
  omega

theorem bounded {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    Program.Bounded (compile bitCount terms zero).program 3 := by
  cases terms with
  | nil => trivial
  | cons first rest => exact run_bounded rest (initialTerm bitCount zero first) trivial

def withFalse {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) : Result n bitCount :=
  let accumulator := compile bitCount terms (helper n 1 0)
  ⟨accumulator.dimension,Program.concat (WordCircuits.falsePrefix n) accumulator.program,
    accumulator.word,accumulator.word_length,accumulator.zero⟩

theorem withFalse_modular {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) (w : Fin n → Bool) :
    value (withFalse bitCount terms) w=total terms (WordCircuits.falseInput w)%2^bitCount := by
  have result := modular bitCount terms (helper n 1 0) (WordCircuits.falseInput w) (falseInput_zero w)
  simpa [value,withFalse,Program.concat_eval,WordCircuits.falsePrefix,WordCircuits.falseInput,Program.eval] using result

theorem withFalse_parameters {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) :
    (withFalse bitCount terms).dimension=n+1+3*bitCount*additions terms.length ∧
    Program.clauseCost (withFalse bitCount terms).program=1+10*bitCount*additions terms.length ∧
    Program.occurrenceCost (withFalse bitCount terms).program=1+30*bitCount*additions terms.length := by
  have sizes := parameters bitCount terms (helper n 1 0)
  simpa [withFalse,Program.concat_cost,WordCircuits.falsePrefix,Program.clauseCost,Program.occurrenceCost,
    BooleanCells.falseValue,BooleanCells.falseRows,sizes.2.2.1,sizes.2.2.2] using
    And.intro sizes.1 (And.intro sizes.2.2.1 sizes.2.2.2)

def ordinaryWitnesses {n bitCount : Nat} (r : Result n bitCount) :
    WitnessEquiv (Fin n → Bool)
      (Solutions satProblem (FiniteCNF.formula r.dimension (Program.rows r.program))) :=
  Program.ordinaryWitnesses r.program

theorem count_eq {n bitCount : Nat} (r : Result n bitCount) :
    EncodingBounds.modelCount r.dimension (PalomarBridge.formula
      (FiniteCNF.formula r.dimension (Program.rows r.program)))=2^n := Program.count_eq r.program

end NPFormal.SeededWords
