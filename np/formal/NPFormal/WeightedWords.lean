import NPFormal.ConstantComparison
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedWords
open GadgetSubstitution FunctionalBlocks

abbrev Term (n : Nat) := Signed (Fin n) × Nat

def digits (bitCount coefficient : Nat) : List Bool :=
  (ConstantComparison.digits bitCount coefficient).reverse

theorem digits_length (bitCount coefficient : Nat) : (digits bitCount coefficient).length=bitCount := by
  simp [digits,ConstantComparison.digits_length]

theorem digits_value (bitCount coefficient : Nat) :
    WordCircuits.value (digits bitCount coefficient)=coefficient%2^bitCount := by
  rw [← ConstantComparison.value_reverse,digits,List.reverse_reverse,ConstantComparison.digits_value]

def mask {n : Nat} (zero literal : Signed (Fin n)) (bits : List Bool) : List (Signed (Fin n)) :=
  bits.map (fun bit => if bit then literal else zero)

theorem mask_length {n : Nat} (zero literal : Signed (Fin n)) (bits : List Bool) :
    (mask zero literal bits).length=bits.length := by simp [mask]

theorem mask_value {n : Nat} (zero literal : Signed (Fin n)) (bits : List Bool) (w : Fin n → Bool)
    (falseZero : zero.eval w=false) :
    WordCircuits.value ((mask zero literal bits).map (fun l => l.eval w))=
      if literal.eval w then WordCircuits.value bits else 0 := by
  induction bits with
  | nil => simp [mask,WordCircuits.value]
  | cons bit rest ih =>
    cases bit <;> cases flag : literal.eval w <;>
      simp [mask,WordCircuits.value,falseZero,flag] at ih ⊢ <;> omega

structure Result (n bitCount : Nat) where
  dimension : Nat
  program : Program n dimension
  word : List (Signed (Fin dimension))
  word_length : word.length=bitCount
  zero : Signed (Fin dimension)

def initial {n : Nat} (bitCount : Nat) (zero : Signed (Fin n)) : Result n bitCount :=
  ⟨n,.nil n,List.replicate bitCount zero,by simp,zero⟩

def addend {n bitCount : Nat} (r : Result n bitCount) (term : Term n) : List (Signed (Fin r.dimension)) :=
  mask r.zero (Program.liftLiteral r.program term.1) (digits bitCount term.2)

theorem addend_length {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    (addend r term).length=bitCount := by simp [addend,mask_length,digits_length]

def pairs {n bitCount : Nat} (r : Result n bitCount) (term : Term n) : WordCircuits.Inputs r.dimension :=
  r.word.zip (addend r term)

theorem pairs_fst {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    (pairs r term).map Prod.fst=r.word :=
  List.map_fst_zip (by rw [r.word_length,addend_length];exact Nat.le_refl _)

theorem pairs_snd {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    (pairs r term).map Prod.snd=addend r term :=
  List.map_snd_zip (by rw [r.word_length,addend_length];exact Nat.le_refl _)

theorem pairs_length {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    (pairs r term).length=bitCount := by
  have same := congrArg List.length (pairs_fst r term)
  simpa only [List.length_map,r.word_length] using same

def step {n bitCount : Nat} (r : Result n bitCount) (term : Term n) : Result n bitCount :=
  let next := WordCircuits.compile (pairs r term) r.zero
  ⟨next.dimension,Program.concat r.program next.program,next.sums,
    (WordCircuits.parameters _ _).2.1.trans (pairs_length r term),Program.liftLiteral next.program r.zero⟩

def run {n bitCount : Nat} : List (Term n) → Result n bitCount → Result n bitCount
  | [],r => r
  | term::rest,r => run rest (step r term)

def compile {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) : Result n bitCount :=
  run terms (initial bitCount zero)

def value {n bitCount : Nat} (r : Result n bitCount) (w : Fin n → Bool) : Nat :=
  WordCircuits.value (r.word.map (fun l => l.eval (Program.eval r.program w)))

def zeroValue {n bitCount : Nat} (r : Result n bitCount) (w : Fin n → Bool) : Bool :=
  r.zero.eval (Program.eval r.program w)

def mass {n : Nat} (terms : List (Term n)) : Nat := (terms.map Prod.snd).sum

def total {n : Nat} (terms : List (Term n)) (w : Fin n → Bool) : Nat :=
  (terms.map (fun term => if term.1.eval w then term.2 else 0)).sum

def mapTerms {n N : Nat} (rename : Signed (Fin n) → Signed (Fin N)) (terms : List (Term n)) : List (Term N) :=
  terms.map (fun term => (rename term.1,term.2))

theorem mapTerms_length {n N : Nat} (rename : Signed (Fin n) → Signed (Fin N)) (terms : List (Term n)) :
    (mapTerms rename terms).length=terms.length := by simp [mapTerms]

theorem mapTerms_mass {n N : Nat} (rename : Signed (Fin n) → Signed (Fin N)) (terms : List (Term n)) :
    mass (mapTerms rename terms)=mass terms := by simp [mapTerms,mass,List.map_map,Function.comp_def]

theorem lifted_total {n N : Nat} (p : Program n N) (terms : List (Term n)) (w : Fin n → Bool) :
    total (mapTerms (Program.liftLiteral p) terms) (Program.eval p w)=total terms w := by
  simp [mapTerms,total,List.map_map,Function.comp_def,Program.liftLiteral_eval]

theorem total_le_mass {n : Nat} (terms : List (Term n)) (w : Fin n → Bool) : total terms w≤mass terms := by
  induction terms with
  | nil => exact Nat.le_refl _
  | cons term rest ih =>
    simp only [total,mass,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

theorem step_zero {n bitCount : Nat} (r : Result n bitCount) (term : Term n) (w : Fin n → Bool) :
    zeroValue (step r term) w=zeroValue r w := by
  simp [step,zeroValue,Program.concat_eval,Program.liftLiteral_eval]

theorem step_value {n bitCount : Nat} (r : Result n bitCount) (term : Term n) (w : Fin n → Bool)
    (falseZero : zeroValue r w=false) :
    value (step r term) w=(value r w+(if term.1.eval w then term.2 else 0))%2^bitCount := by
  let input := Program.eval r.program w
  have output := WordCircuits.modular (pairs r term) r.zero input
  have first : ((WordCircuits.inputs (pairs r term) input).map Prod.fst)=r.word.map (fun l => l.eval input) := by
    simpa only [WordCircuits.inputs,List.map_map,Function.comp_def] using
      congrArg (List.map (fun l => l.eval input)) (pairs_fst r term)
  have second : ((WordCircuits.inputs (pairs r term) input).map Prod.snd)=(addend r term).map (fun l => l.eval input) := by
    simpa only [WordCircuits.inputs,List.map_map,Function.comp_def] using
      congrArg (List.map (fun l => l.eval input)) (pairs_snd r term)
  have masked := mask_value r.zero (Program.liftLiteral r.program term.1) (digits bitCount term.2) input falseZero
  rw [Program.liftLiteral_eval,digits_value] at masked
  change WordCircuits.value ((addend r term).map (fun l => l.eval input))=
    (if term.1.eval w then term.2%2^bitCount else 0) at masked
  have result : value (step r term) w=
      WordCircuits.value (WordCircuits.state (WordCircuits.compile (pairs r term) r.zero) input).1 := by
    simp [value,step,WordCircuits.state,Program.concat_eval,input]
  rw [result]
  rw [output,first,second]
  change (_+WordCircuits.value ((addend r term).map (fun l => l.eval input))+(zeroValue r w).toNat)%2^(pairs r term).length=_
  rw [pairs_length,falseZero,Bool.toNat_false,Nat.add_zero,masked]
  change (value r w+(if term.1.eval w then term.2%2^bitCount else 0))%2^bitCount=_
  cases flag : term.1.eval w <;> simp [flag]

theorem run_zero {n bitCount : Nat} (terms : List (Term n)) (r : Result n bitCount) (w : Fin n → Bool) :
    zeroValue (run terms r) w=zeroValue r w := by
  induction terms generalizing r with
  | nil => rfl
  | cons term rest ih => simp only [run,ih,step_zero]

theorem run_value {n bitCount : Nat} (terms : List (Term n)) (r : Result n bitCount) (w : Fin n → Bool)
    (falseZero : zeroValue r w=false) :
    value (run terms r) w=(value r w+total terms w)%2^bitCount := by
  induction terms generalizing r with
  | nil =>
    have bound : value r w<2^bitCount := by
      simpa only [value,List.length_map,r.word_length] using
        WordCircuits.value_bound (r.word.map (fun l => l.eval (Program.eval r.program w)))
    simpa only [run,total,List.map_nil,List.sum_nil,Nat.add_zero] using (Nat.mod_eq_of_lt bound).symm
  | cons term rest ih =>
    rw [run,ih (step r term) (by rw [step_zero];exact falseZero),step_value r term w falseZero]
    simp [total,Nat.add_assoc]

theorem initial_value {n : Nat} (bitCount : Nat) (zero : Signed (Fin n)) (w : Fin n → Bool)
    (falseZero : zero.eval w=false) : value (initial bitCount zero) w=0 := by
  change WordCircuits.value ((List.replicate bitCount zero).map (fun l => l.eval w))=0
  simp only [List.map_replicate,falseZero]
  induction bitCount with
  | zero => rfl
  | succ bitCount ih => simp [List.replicate_succ,WordCircuits.value,ih]

theorem modular {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) (w : Fin n → Bool)
    (falseZero : zero.eval w=false) : value (compile bitCount terms zero) w=total terms w%2^bitCount := by
  have start : zeroValue (initial bitCount zero) w=false := falseZero
  simpa [compile,initial_value bitCount zero w falseZero] using run_value terms (initial bitCount zero) w start

theorem no_overflow {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n))
    (capacity : mass terms<2^bitCount) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile bitCount terms zero) w=total terms w := by
  rw [modular bitCount terms zero w falseZero,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (total_le_mass terms w) capacity)]

theorem chosen_width {n : Nat} (terms : List (Term n)) (zero : Signed (Fin n))
    (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile (BinaryWidths.width (mass terms)) terms zero) w=total terms w :=
  no_overflow _ terms zero (BinaryWidths.fits _) w falseZero

theorem step_parameters {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    (step r term).dimension=r.dimension+3*bitCount ∧
    Program.helperCost (step r term).program=Program.helperCost r.program+3*bitCount ∧
    Program.clauseCost (step r term).program=Program.clauseCost r.program+10*bitCount ∧
    Program.occurrenceCost (step r term).program=Program.occurrenceCost r.program+30*bitCount := by
  have sizes := WordCircuits.parameters (pairs r term) r.zero
  rw [pairs_length] at sizes
  simp only [step,Program.concat_helpers,(Program.concat_cost _ _).1,(Program.concat_cost _ _).2]
  exact ⟨sizes.1,by rw [sizes.2.2.1],by rw [sizes.2.2.2.1],by rw [sizes.2.2.2.2]⟩

theorem run_parameters {n bitCount : Nat} (terms : List (Term n)) (r : Result n bitCount) :
    (run terms r).dimension=r.dimension+3*bitCount*terms.length ∧
    Program.helperCost (run terms r).program=Program.helperCost r.program+3*bitCount*terms.length ∧
    Program.clauseCost (run terms r).program=Program.clauseCost r.program+10*bitCount*terms.length ∧
    Program.occurrenceCost (run terms r).program=Program.occurrenceCost r.program+30*bitCount*terms.length := by
  induction terms generalizing r with
  | nil => simp [run]
  | cons term rest ih =>
    have current := step_parameters r term
    have later := ih (step r term)
    simp only [run,List.length_cons,Nat.mul_succ]
    omega

theorem parameters {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    (compile bitCount terms zero).dimension=n+3*bitCount*terms.length ∧
    Program.helperCost (compile bitCount terms zero).program=3*bitCount*terms.length ∧
    Program.clauseCost (compile bitCount terms zero).program=10*bitCount*terms.length ∧
    Program.occurrenceCost (compile bitCount terms zero).program=30*bitCount*terms.length := by
  simpa [compile,initial,Program.helperCost,Program.clauseCost,Program.occurrenceCost] using
    run_parameters terms (initial bitCount zero)

theorem step_bounded {n bitCount : Nat} (r : Result n bitCount) (term : Term n)
    (prior : Program.Bounded r.program 3) : Program.Bounded (step r term).program 3 :=
  Program.concat_bounded r.program (WordCircuits.compile (pairs r term) r.zero).program 3 prior
    (WordCircuits.bounded _ _)

theorem run_bounded {n bitCount : Nat} (terms : List (Term n)) (r : Result n bitCount)
    (prior : Program.Bounded r.program 3) : Program.Bounded (run terms r).program 3 := by
  induction terms generalizing r with
  | nil => exact prior
  | cons term rest ih => exact ih (step r term) (step_bounded r term prior)

theorem bounded {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    Program.Bounded (compile bitCount terms zero).program 3 := run_bounded terms (initial bitCount zero) trivial

theorem compile_zero {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n))
    (w : Fin n → Bool) : zeroValue (compile bitCount terms zero) w=zero.eval w := by
  simpa [compile,zeroValue,initial,Program.eval] using run_zero terms (initial bitCount zero) w

def withFalse {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) : Result n bitCount :=
  let accumulator := compile bitCount terms (helper n 1 0)
  ⟨accumulator.dimension,Program.concat (WordCircuits.falsePrefix n) accumulator.program,
    accumulator.word,accumulator.word_length,accumulator.zero⟩

theorem falseInput_zero {n : Nat} (w : Fin n → Bool) :
    (helper n 1 0).eval (WordCircuits.falseInput w)=false := by
  simp [WordCircuits.falseInput,helper_extend,BooleanCells.falseValue,BooleanCells.values]

theorem withFalse_zero {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) (w : Fin n → Bool) :
    zeroValue (withFalse bitCount terms) w=false := by
  change (compile bitCount terms (helper n 1 0)).zero.eval
    (Program.eval (Program.concat (WordCircuits.falsePrefix n) (compile bitCount terms (helper n 1 0)).program) w)=false
  rw [Program.concat_eval]
  change zeroValue (compile bitCount terms (helper n 1 0)) (WordCircuits.falseInput w)=false
  rw [compile_zero,falseInput_zero]

theorem withFalse_modular {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) (w : Fin n → Bool) :
    value (withFalse bitCount terms) w=total terms (WordCircuits.falseInput w)%2^bitCount := by
  have result := modular bitCount terms (helper n 1 0) (WordCircuits.falseInput w) (falseInput_zero w)
  simpa [value,withFalse,Program.concat_eval,WordCircuits.falsePrefix,WordCircuits.falseInput,Program.eval] using result

theorem withFalse_integer {n : Nat} (bitCount : Nat) (terms : List (Term (n+1)))
    (capacity : mass terms<2^bitCount) (w : Fin n → Bool) :
    value (withFalse bitCount terms) w=total terms (WordCircuits.falseInput w) := by
  rw [withFalse_modular,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (total_le_mass _ _) capacity)]

theorem withFalse_parameters {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) :
    (withFalse bitCount terms).dimension=n+1+3*bitCount*terms.length ∧
    Program.clauseCost (withFalse bitCount terms).program=1+10*bitCount*terms.length ∧
    Program.occurrenceCost (withFalse bitCount terms).program=1+30*bitCount*terms.length := by
  have sizes := parameters bitCount terms (helper n 1 0)
  simpa [withFalse,Program.concat_cost,WordCircuits.falsePrefix,Program.clauseCost,Program.occurrenceCost,
    BooleanCells.falseValue,BooleanCells.falseRows,sizes.2.2.1,sizes.2.2.2] using
    And.intro sizes.1 (And.intro sizes.2.2.1 sizes.2.2.2)

theorem withFalse_bounded {n : Nat} (bitCount : Nat) (terms : List (Term (n+1))) :
    Program.Bounded (withFalse bitCount terms).program 3 :=
  Program.concat_bounded (WordCircuits.falsePrefix n) (compile bitCount terms (helper n 1 0)).program 3
    ⟨trivial,BooleanCells.false_width n⟩ (bounded _ _ _)

def ordinaryWitnesses {n bitCount : Nat} (r : Result n bitCount) :
    WitnessEquiv (Fin n → Bool)
      (Solutions satProblem (FiniteCNF.formula r.dimension (Program.rows r.program))) :=
  Program.ordinaryWitnesses r.program

theorem count_eq {n bitCount : Nat} (r : Result n bitCount) :
    EncodingBounds.modelCount r.dimension (PalomarBridge.formula
      (FiniteCNF.formula r.dimension (Program.rows r.program)))=2^n := Program.count_eq r.program

def strictWitnesses {n bitCount : Nat} (r : Result n bitCount) :
    WitnessEquiv ((Fin n → Bool) × Bool)
      (Solutions satProblem (FiniteCNF.formula (r.dimension+1) (CNFFreeBit.rows (Program.rows r.program)))) :=
  taggedWitnesses (Program.rows r.program) (Program.witnesses r.program)

theorem strict_count_eq {n bitCount : Nat} (r : Result n bitCount) :
    EncodingBounds.modelCount (r.dimension+1) (PalomarBridge.formula
      (FiniteCNF.formula (r.dimension+1) (CNFFreeBit.rows (Program.rows r.program))))=2^n*2 := by
  have counted := tagged_count (Program.rows r.program) (Program.witnesses r.program) (CanonicalColumns.columns n)
  simpa only [CanonicalColumns.columns_length,FiniteCNF.formula] using counted

end NPFormal.WeightedWords
