import NPFormal.AccumulatorRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RowBackends
open GadgetSubstitution FunctionalBlocks GuardedPrograms

/-- A complete weighted-row compiler. Its cost and active-width contract are
independent of source-coordinate names and the surrounding conjunction. -/
structure Backend where
  helpers : Nat → Nat → Nat → Nat
  clauses : Nat → Nat → Nat → Nat
  occurrences : Nat → Nat → Nat → Nat
  active : Nat → Nat → Prop
  compile : {n : Nat} → (width : Nat) → List (WeightedWords.Term n) →
    Signed (Fin n) → Nat → ConstantComparison.Result n
  semantics : ∀ {n} width (terms : List (WeightedWords.Term n)) zero bound,
    bound<2^width → WeightedWords.mass terms<2^width → ∀ w,
    zero.eval w=false → valid (compile width terms zero bound).script w=
      decide (WeightedWords.total terms w≤bound)
  parameters : ∀ {n} width (terms : List (WeightedWords.Term n)) zero bound,
    (compile width terms zero bound).dimension=n+helpers width terms.length bound ∧
    (rows (compile width terms zero bound).script).length=clauses width terms.length bound ∧
    ((rows (compile width terms zero bound).script).map List.length).sum=occurrences width terms.length bound
  bounded : ∀ {n} width (terms : List (WeightedWords.Term n)) zero bound,
    Bounded (compile width terms zero bound).script 3
  width_eq : ∀ {n} width (terms : List (WeightedWords.Term n)) zero bound,
    active width terms.length → ClauseCosts.width (rows (compile width terms zero bound).script)=3

def reference : Backend where
  helpers w q _ := 3*w*q+(w-1)
  clauses w q b := 10*w*q+3*(w-1)+ConstantComparison.zeroDigits w b
  occurrences w q b := 30*w*q+7*(w-1)+2*ConstantComparison.zeroDigits w b
  active w q := 0<w*q
  compile := WeightedRows.compile
  semantics := WeightedRows.integer_valid
  parameters w terms zero bound := by
    simpa only [Nat.add_assoc] using WeightedRows.parameters w terms zero bound
  bounded := WeightedRows.bounded
  width_eq := WeightedRows.width_eq

def seeded (backend : WordBackends.Backend)
    (exactWidth : ∀ {n} width (terms : List (WeightedWords.Term n)) zero bound,
      0<width*(terms.length-1)+(width-1) →
      ClauseCosts.width (rows (AccumulatorRows.compile backend width terms zero bound).script)=3) : Backend where
  helpers w q _ := backend.helpers w*(q-1)+(w-1)
  clauses w q b := backend.clauses w*(q-1)+3*(w-1)+ConstantComparison.zeroDigits w b
  occurrences w q b := backend.occurrences w*(q-1)+7*(w-1)+2*ConstantComparison.zeroDigits w b
  active w q := 0<w*(q-1)+(w-1)
  compile := AccumulatorRows.compile backend
  semantics := AccumulatorRows.integer_valid backend
  parameters w terms zero bound := by
    simpa only [Nat.add_assoc] using AccumulatorRows.parameters backend w terms zero bound
  bounded := AccumulatorRows.bounded backend
  width_eq := exactWidth

def modular : Backend := seeded WordBackends.modular AccumulatorRows.modular_width_three

/-- Coordinatewise constructor dominance; maximum width is handled separately.
It does not compare runtimes or establish a reduction optimum. -/
def PriceLe (left right : Backend) : Prop := ∀ w q b,
  left.helpers w q b≤right.helpers w q b ∧
  left.clauses w q b≤right.clauses w q b ∧
  left.occurrences w q b≤right.occurrences w q b

theorem modular_le_reference : PriceLe modular reference := by
  intro w q b
  have prices := WordBackends.modular_le_full w
  have h := Nat.mul_le_mul prices.1 (Nat.sub_le q 1)
  have m := Nat.mul_le_mul prices.2.1 (Nat.sub_le q 1)
  have l := Nat.mul_le_mul prices.2.2 (Nat.sub_le q 1)
  simp only [WordBackends.full] at h m l
  change ModularWords.helpers w*(q-1)≤3*w*q at h
  change ModularWords.clauses w*(q-1)≤10*w*q at m
  change ModularWords.occurrences w*(q-1)≤30*w*q at l
  dsimp only [modular,seeded,reference,WordBackends.modular]
  omega

theorem modular_active (w q : Nat) (wide : 2≤w) : modular.active w q := by
  dsimp only [modular,seeded]
  omega

end NPFormal.RowBackends
