import NPFormal.WordBackends
import NPFormal.SeededWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedAccumulator
open GadgetSubstitution FunctionalBlocks WeightedWords

def step (backend : WordBackends.Backend) {n bitCount : Nat} (r : Result n bitCount)
    (term : Term n) : Result n bitCount :=
  let next := backend.compile (pairs r term) r.zero
  ⟨next.dimension,Program.concat r.program next.program,next.sums,
    (backend.parameters _ _).2.1.trans (pairs_length r term),Program.liftLiteral next.program r.zero⟩

def run (backend : WordBackends.Backend) {n bitCount : Nat} : List (Term n) → Result n bitCount → Result n bitCount
  | [],r => r
  | term::rest,r => run backend rest (step backend r term)

def compile (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (Term n))
    (zero : Signed (Fin n)) : Result n bitCount :=
  match terms with
  | [] => initial bitCount zero
  | first::rest => run backend rest (SeededWords.initialTerm bitCount zero first)

theorem step_zero (backend : WordBackends.Backend) {n bitCount : Nat} (r : Result n bitCount)
    (term : Term n) (w : Fin n → Bool) : zeroValue (step backend r term) w=zeroValue r w := by
  simp [step,zeroValue,Program.concat_eval,Program.liftLiteral_eval]

theorem step_value (backend : WordBackends.Backend) {n bitCount : Nat} (r : Result n bitCount)
    (term : Term n) (w : Fin n → Bool) (falseZero : zeroValue r w=false) :
    value (step backend r term) w=(value r w+(if term.1.eval w then term.2 else 0))%2^bitCount := by
  let input := Program.eval r.program w
  have output := WordBackends.value backend (pairs r term) r.zero input falseZero
  have first : (pairs r term).map (fun pair => pair.1.eval input)=r.word.map (fun l => l.eval input) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map (fun l => l.eval input)) (pairs_fst r term)
  have second : (pairs r term).map (fun pair => pair.2.eval input)=(addend r term).map (fun l => l.eval input) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map (fun l => l.eval input)) (pairs_snd r term)
  have masked := mask_value r.zero (Program.liftLiteral r.program term.1) (digits bitCount term.2) input falseZero
  rw [Program.liftLiteral_eval,digits_value] at masked
  change WordCircuits.value ((addend r term).map (fun l => l.eval input))=
    (if term.1.eval w then term.2%2^bitCount else 0) at masked
  have result : value (step backend r term) w=
      WordCircuits.value (ModularWords.values (backend.compile (pairs r term) r.zero) input) := by
    simp [value,step,ModularWords.values,Program.concat_eval,input]
  rw [result,output,first,second,pairs_length,masked]
  change (value r w+(if term.1.eval w then term.2%2^bitCount else 0))%2^bitCount=_
  cases flag : term.1.eval w <;> simp [flag]

theorem run_zero (backend : WordBackends.Backend) {n bitCount : Nat} (terms : List (Term n))
    (r : Result n bitCount) (w : Fin n → Bool) : zeroValue (run backend terms r) w=zeroValue r w := by
  induction terms generalizing r with
  | nil => rfl
  | cons term rest ih => simp only [run,ih,step_zero]

theorem run_value (backend : WordBackends.Backend) {n bitCount : Nat} (terms : List (Term n))
    (r : Result n bitCount) (w : Fin n → Bool) (falseZero : zeroValue r w=false) :
    value (run backend terms r) w=(value r w+total terms w)%2^bitCount := by
  induction terms generalizing r with
  | nil =>
    have bound : value r w<2^bitCount := by
      simpa only [value,List.length_map,r.word_length] using
        WordCircuits.value_bound (r.word.map (fun l => l.eval (Program.eval r.program w)))
    simpa only [run,total,List.map_nil,List.sum_nil,Nat.add_zero] using (Nat.mod_eq_of_lt bound).symm
  | cons term rest ih =>
    rw [run,ih (step backend r term) (by rw [step_zero];exact falseZero),step_value backend r term w falseZero]
    simp [total,Nat.add_assoc]

theorem compile_zero (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (Term n))
    (zero : Signed (Fin n)) (w : Fin n → Bool) : zeroValue (compile backend bitCount terms zero) w=zero.eval w := by
  cases terms with
  | nil => rfl
  | cons first rest => exact (run_zero backend rest _ w).trans (SeededWords.initialTerm_zero bitCount zero first w)

theorem modular (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (Term n))
    (zero : Signed (Fin n)) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile backend bitCount terms zero) w=total terms w%2^bitCount := by
  cases terms with
  | nil => simpa [compile,total] using initial_value bitCount zero w falseZero
  | cons first rest =>
    change value (run backend rest (SeededWords.initialTerm bitCount zero first)) w=_
    rw [run_value backend rest (SeededWords.initialTerm bitCount zero first) w falseZero,
      SeededWords.initialTerm_value bitCount zero first w falseZero]
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.mod_add_mod _ _ _

theorem no_overflow (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (Term n))
    (zero : Signed (Fin n)) (capacity : mass terms<2^bitCount) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    value (compile backend bitCount terms zero) w=total terms w := by
  rw [modular backend bitCount terms zero w falseZero,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (total_le_mass terms w) capacity)]

theorem step_parameters (backend : WordBackends.Backend) {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    (step backend r term).dimension=r.dimension+backend.helpers bitCount ∧
    Program.helperCost (step backend r term).program=Program.helperCost r.program+backend.helpers bitCount ∧
    Program.clauseCost (step backend r term).program=Program.clauseCost r.program+backend.clauses bitCount ∧
    Program.occurrenceCost (step backend r term).program=Program.occurrenceCost r.program+backend.occurrences bitCount := by
  have sizes := backend.parameters (pairs r term) r.zero
  rw [pairs_length] at sizes
  simp only [step,Program.concat_helpers,(Program.concat_cost _ _).1,(Program.concat_cost _ _).2]
  exact ⟨sizes.1,by rw [sizes.2.2.1],by rw [sizes.2.2.2.1],by rw [sizes.2.2.2.2]⟩

theorem run_parameters (backend : WordBackends.Backend) {n bitCount : Nat} (terms : List (Term n)) (r : Result n bitCount) :
    (run backend terms r).dimension=r.dimension+backend.helpers bitCount*terms.length ∧
    Program.helperCost (run backend terms r).program=Program.helperCost r.program+backend.helpers bitCount*terms.length ∧
    Program.clauseCost (run backend terms r).program=Program.clauseCost r.program+backend.clauses bitCount*terms.length ∧
    Program.occurrenceCost (run backend terms r).program=Program.occurrenceCost r.program+backend.occurrences bitCount*terms.length := by
  induction terms generalizing r with
  | nil => simp [run]
  | cons term rest ih =>
    have current := step_parameters backend r term
    have later := ih (step backend r term)
    simp only [run,List.length_cons,Nat.mul_succ]
    omega

theorem parameters (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    (compile backend bitCount terms zero).dimension=n+backend.helpers bitCount*(terms.length-1) ∧
    Program.helperCost (compile backend bitCount terms zero).program=backend.helpers bitCount*(terms.length-1) ∧
    Program.clauseCost (compile backend bitCount terms zero).program=backend.clauses bitCount*(terms.length-1) ∧
    Program.occurrenceCost (compile backend bitCount terms zero).program=backend.occurrences bitCount*(terms.length-1) := by
  cases terms with
  | nil => simp [compile,initial,Program.helperCost,Program.clauseCost,Program.occurrenceCost]
  | cons first rest =>
    simpa [compile,SeededWords.initialTerm,Program.helperCost,Program.clauseCost,Program.occurrenceCost] using
      run_parameters backend rest (SeededWords.initialTerm bitCount zero first)

theorem run_bounded (backend : WordBackends.Backend) {n bitCount : Nat} (terms : List (Term n))
    (r : Result n bitCount) (prior : Program.Bounded r.program 3) : Program.Bounded (run backend terms r).program 3 := by
  induction terms generalizing r with
  | nil => exact prior
  | cons term rest ih =>
    exact ih (step backend r term) (Program.concat_bounded _ _ 3 prior (backend.bounded _ _))

theorem bounded (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    Program.Bounded (compile backend bitCount terms zero).program 3 := by
  cases terms with
  | nil => trivial
  | cons first rest => exact run_bounded backend rest _ trivial

theorem full_step {n bitCount : Nat} (r : Result n bitCount) (term : Term n) :
    step WordBackends.full r term=WeightedWords.step r term := rfl

theorem full_run {n bitCount : Nat} (terms : List (Term n)) (r : Result n bitCount) :
    run WordBackends.full terms r=WeightedWords.run terms r := by
  induction terms generalizing r with
  | nil => rfl
  | cons term rest ih => simpa only [run,WeightedWords.run,full_step] using ih (WeightedWords.step r term)

theorem full_compile {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    compile WordBackends.full bitCount terms zero=SeededWords.compile bitCount terms zero := by
  cases terms with
  | nil => rfl
  | cons first rest => exact full_run rest (SeededWords.initialTerm bitCount zero first)

theorem modular_le_full {n : Nat} (bitCount : Nat) (terms : List (Term n)) (zero : Signed (Fin n)) :
    (compile WordBackends.modular bitCount terms zero).dimension≤(compile WordBackends.full bitCount terms zero).dimension ∧
    Program.clauseCost (compile WordBackends.modular bitCount terms zero).program≤Program.clauseCost (compile WordBackends.full bitCount terms zero).program ∧
    Program.occurrenceCost (compile WordBackends.modular bitCount terms zero).program≤Program.occurrenceCost (compile WordBackends.full bitCount terms zero).program := by
  have current := parameters WordBackends.modular bitCount terms zero
  have old := parameters WordBackends.full bitCount terms zero
  have prices := WordBackends.modular_le_full bitCount
  have h := Nat.mul_le_mul_right (terms.length-1) prices.1
  have m := Nat.mul_le_mul_right (terms.length-1) prices.2.1
  have l := Nat.mul_le_mul_right (terms.length-1) prices.2.2
  omega

end NPFormal.WeightedAccumulator
