import NPFormal.ModularWords
import NPFormal.WeightedWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WordBackends
open GadgetSubstitution FunctionalBlocks

/-- A total word program, its costs, and its meaning with a provided false carry.
The optimized backend does not read that carry; the reference backend does.
-/
structure Backend where
  helpers : Nat → Nat
  clauses : Nat → Nat
  occurrences : Nat → Nat
  compile : {n : Nat} → WordCircuits.Inputs n → Signed (Fin n) → ModularWords.Output n
  semantic : ∀ {n} (pairs : WordCircuits.Inputs n) (zero : Signed (Fin n)) (w : Fin n → Bool),
    zero.eval w=false → ModularWords.values (compile pairs zero) w=
      (WordCircuits.rippleBits (WordCircuits.inputs pairs w) false).1
  parameters : ∀ {n} (pairs : WordCircuits.Inputs n) (zero : Signed (Fin n)),
    (compile pairs zero).dimension=n+helpers pairs.length ∧
    (compile pairs zero).sums.length=pairs.length ∧
    Program.helperCost (compile pairs zero).program=helpers pairs.length ∧
    Program.clauseCost (compile pairs zero).program=clauses pairs.length ∧
    Program.occurrenceCost (compile pairs zero).program=occurrences pairs.length
  bounded : ∀ {n} (pairs : WordCircuits.Inputs n) (zero : Signed (Fin n)),
    Program.Bounded (compile pairs zero).program 3

def full : Backend where
  helpers w := 3*w
  clauses w := 10*w
  occurrences w := 30*w
  compile pairs zero := ModularWords.discard (WordCircuits.compile pairs zero)
  semantic pairs zero w falseZero := by
    change (WordCircuits.state (WordCircuits.compile pairs zero) w).1=_
    rw [WordCircuits.compile_eval,falseZero]
  parameters pairs zero := WordCircuits.parameters pairs zero
  bounded pairs zero := WordCircuits.bounded pairs zero

def modular : Backend where
  helpers := ModularWords.helpers
  clauses := ModularWords.clauses
  occurrences := ModularWords.occurrences
  compile pairs _ := ModularWords.compile pairs
  semantic pairs _ w _ := ModularWords.compile_eval pairs w
  parameters pairs _ := ModularWords.parameters pairs
  bounded pairs _ := ModularWords.bounded pairs

theorem value (backend : Backend) {n : Nat} (pairs : WordCircuits.Inputs n) (zero : Signed (Fin n))
    (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    WordCircuits.value (ModularWords.values (backend.compile pairs zero) w)=
      (WordCircuits.value (pairs.map (fun pair => pair.1.eval w))+
        WordCircuits.value (pairs.map (fun pair => pair.2.eval w)))%2^pairs.length := by
  rw [backend.semantic pairs zero w falseZero,WordCircuits.rippleBits_mod]
  simp [WordCircuits.inputs,List.map_map,Function.comp_def]

theorem modular_le_full (w : Nat) : modular.helpers w≤full.helpers w ∧
    modular.clauses w≤full.clauses w ∧ modular.occurrences w≤full.occurrences w := by
  cases w with
  | zero => decide
  | succ w =>
    cases w with
    | zero => decide
    | succ w => simp only [modular,full,ModularWords.helpers,ModularWords.clauses,ModularWords.occurrences];omega

theorem modular_gap (w : Nat) (positive : 0<w) :
    2*modular.clauses w+1≤modular.occurrences w := by
  cases w with
  | zero => omega
  | succ w =>
    cases w with
    | zero => decide
    | succ w => simp only [modular,ModularWords.clauses,ModularWords.occurrences];omega

end NPFormal.WordBackends
