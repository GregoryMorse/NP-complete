import NPFormal.WeightedAccumulator
import NPFormal.SeededRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.AccumulatorRows
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def compile (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) : ConstantComparison.Result n :=
  WeightedRows.compareWord (WeightedAccumulator.compile backend bitCount terms zero) bound

theorem modular_valid (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (small : bound<2^bitCount) (w : Fin n → Bool)
    (falseZero : zero.eval w=false) :
    valid (compile backend bitCount terms zero bound).script w=decide (WeightedWords.total terms w%2^bitCount≤bound) := by
  rw [compile,WeightedRows.compareWord_valid _ _ small w
    (by rw [WeightedAccumulator.compile_zero backend];exact falseZero),WeightedAccumulator.modular backend _ _ _ _ falseZero]

theorem integer_valid (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (small : bound<2^bitCount)
    (capacity : WeightedWords.mass terms<2^bitCount) (w : Fin n → Bool) (falseZero : zero.eval w=false) :
    valid (compile backend bitCount terms zero bound).script w=decide (WeightedWords.total terms w≤bound) := by
  rw [modular_valid backend _ _ _ _ small _ falseZero,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (WeightedWords.total_le_mass terms w) capacity)]

theorem parameters (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) :
    (compile backend bitCount terms zero bound).dimension=n+backend.helpers bitCount*(terms.length-1)+(bitCount-1) ∧
    (rows (compile backend bitCount terms zero bound).script).length=
      backend.clauses bitCount*(terms.length-1)+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (compile backend bitCount terms zero bound).script).map List.length).sum=
      backend.occurrences bitCount*(terms.length-1)+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have sum := WeightedAccumulator.parameters backend bitCount terms zero
  have comparison := WeightedRows.compareWord_parameters (WeightedAccumulator.compile backend bitCount terms zero) bound
  dsimp only [compile]
  omega

theorem bounded (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) : Bounded (compile backend bitCount terms zero bound).script 3 :=
  WeightedRows.compareWord_bounded (WeightedAccumulator.compile backend bitCount terms zero) bound (WeightedAccumulator.bounded backend _ _ _)

def withFalse (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) :
    ConstantComparison.Result n :=
  let row := compile backend bitCount terms (helper n 1 0) bound
  ⟨row.dimension,prepend (WordCircuits.falsePrefix n) row.script,row.equal⟩

theorem withFalse_modular (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (w : Fin n → Bool) :
    valid (withFalse backend bitCount terms bound).script w=
      decide (WeightedWords.total terms (WordCircuits.falseInput w)%2^bitCount≤bound) := by
  change valid (prepend (WordCircuits.falsePrefix n) (compile backend bitCount terms (helper n 1 0) bound).script) w=_
  rw [prepend_valid]
  exact modular_valid backend _ _ _ _ small _ (WeightedWords.falseInput_zero w)

theorem withFalse_integer (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) (w : Fin n → Bool) :
    valid (withFalse backend bitCount terms bound).script w=
      decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound) := by
  rw [withFalse_modular backend _ _ _ small,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (WeightedWords.total_le_mass terms _) capacity)]

theorem withFalse_parameters (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) :
    (withFalse backend bitCount terms bound).dimension=n+1+backend.helpers bitCount*(terms.length-1)+(bitCount-1) ∧
    (rows (withFalse backend bitCount terms bound).script).length=
      1+backend.clauses bitCount*(terms.length-1)+3*(bitCount-1)+ConstantComparison.zeroDigits bitCount bound ∧
    ((rows (withFalse backend bitCount terms bound).script).map List.length).sum=
      1+backend.occurrences bitCount*(terms.length-1)+7*(bitCount-1)+2*ConstantComparison.zeroDigits bitCount bound := by
  have row := parameters backend bitCount terms (helper n 1 0) bound
  have combined := prepend_parameters (WordCircuits.falsePrefix n) (compile backend bitCount terms (helper n 1 0) bound).script
  simp only [WordCircuits.falsePrefix,Program.clauseCost,Program.occurrenceCost,BooleanCells.falseValue,
    BooleanCells.falseRows,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at combined
  change (withFalse backend bitCount terms bound).dimension=_ ∧ _
  have dimension : (withFalse backend bitCount terms bound).dimension=
    n+1+backend.helpers bitCount*(terms.length-1)+(bitCount-1) := row.1
  change (rows (withFalse backend bitCount terms bound).script).length=_ ∧
    ((rows (withFalse backend bitCount terms bound).script).map List.length).sum=_ at combined
  omega

def ordinaryWitnesses (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    WitnessEquiv {w : Fin n → Bool // SeededRows.source bitCount terms bound w=true}
      (Solutions satProblem (GuardedPrograms.output (withFalse backend bitCount terms bound).script)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (withFalse backend bitCount terms bound).script w=true
    rw [withFalse_modular backend _ _ _ small];rfl)).trans
      (GuardedPrograms.ordinaryWitnesses (withFalse backend bitCount terms bound).script)

theorem encode_eval (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount)
    (w : {w : Fin n → Bool // SeededRows.source bitCount terms bound w=true}) :
    ((ordinaryWitnesses backend bitCount terms bound small).encode w).val=
      Program.eval (program (withFalse backend bitCount terms bound).script) w.val := by
  change ((GuardedPrograms.rawWitnesses (withFalse backend bitCount terms bound).script).encode ⟨w.val,_⟩).val=_
  exact GuardedPrograms.encode_eval _ _

theorem count_eq (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    EncodingBounds.modelCount (withFalse backend bitCount terms bound).dimension
      (PalomarBridge.formula (GuardedPrograms.output (withFalse backend bitCount terms bound).script))=
      ((CanonicalColumns.columns n).values.filter (SeededRows.source bitCount terms bound)).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses backend bitCount terms bound small)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (SeededRows.source bitCount terms bound))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

def strictOutput (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1))) (bound : Nat) : CNF :=
  OrdinaryPadding.output (GuardedPrograms.output (withFalse backend bitCount terms bound).script)

def strictWitnesses (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    WitnessEquiv (({w : Fin n → Bool // SeededRows.source bitCount terms bound w=true}) × Bool)
      (Solutions satProblem (strictOutput backend bitCount terms bound)) :=
  OrdinaryPadding.witnesses (ordinaryWitnesses backend bitCount terms bound small)

theorem strict_count_eq (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) :
    EncodingBounds.modelCount (strictOutput backend bitCount terms bound).n
      (PalomarBridge.formula (strictOutput backend bitCount terms bound))=
      ((CanonicalColumns.columns n).values.filter (SeededRows.source bitCount terms bound)).length*2 := by
  rw [strictOutput,OrdinaryPadding.count_factor]
  exact congrArg (fun count : Nat => count*2) (count_eq backend bitCount terms bound small)

def integerWitnesses (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) :
    WitnessEquiv {w : Fin n → Bool // decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound)=true}
      (Solutions satProblem (GuardedPrograms.output (withFalse backend bitCount terms bound).script)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (withFalse backend bitCount terms bound).script w=true
    rw [withFalse_integer backend _ _ _ small capacity])).trans
      (GuardedPrograms.ordinaryWitnesses (withFalse backend bitCount terms bound).script)

theorem integer_count_eq (backend : WordBackends.Backend) {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term (n+1)))
    (bound : Nat) (small : bound<2^bitCount) (capacity : WeightedWords.mass terms<2^bitCount) :
    EncodingBounds.modelCount (withFalse backend bitCount terms bound).dimension
      (PalomarBridge.formula (GuardedPrograms.output (withFalse backend bitCount terms bound).script))=
      ((CanonicalColumns.columns n).values.filter
        (fun w => decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound))).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (integerWitnesses backend bitCount terms bound small capacity)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n)
      (fun w => decide (WeightedWords.total terms (WordCircuits.falseInput w)≤bound)))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

theorem full_compile {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) :
    compile WordBackends.full bitCount terms zero bound=SeededRows.compile bitCount terms zero bound := by
  rw [compile,WeightedAccumulator.full_compile,SeededRows.compile]

theorem modular_le_full {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) :
    (compile WordBackends.modular bitCount terms zero bound).dimension≤(compile WordBackends.full bitCount terms zero bound).dimension ∧
    (rows (compile WordBackends.modular bitCount terms zero bound).script).length≤
      (rows (compile WordBackends.full bitCount terms zero bound).script).length ∧
    ((rows (compile WordBackends.modular bitCount terms zero bound).script).map List.length).sum≤
      ((rows (compile WordBackends.full bitCount terms zero bound).script).map List.length).sum := by
  have current := parameters WordBackends.modular bitCount terms zero bound
  have old := parameters WordBackends.full bitCount terms zero bound
  have prices := WordBackends.modular_le_full bitCount
  have h := Nat.mul_le_mul_right (terms.length-1) prices.1
  have m := Nat.mul_le_mul_right (terms.length-1) prices.2.1
  have l := Nat.mul_le_mul_right (terms.length-1) prices.2.2
  omega

theorem modular_width_three {n : Nat} (bitCount : Nat) (terms : List (WeightedWords.Term n))
    (zero : Signed (Fin n)) (bound : Nat) (nonempty : 0<bitCount*(terms.length-1)+(bitCount-1)) :
    ClauseCosts.width (rows (compile WordBackends.modular bitCount terms zero bound).script)=3 := by
  have sizes := parameters WordBackends.modular bitCount terms zero bound
  cases bitCount with
  | zero => simp at nonempty
  | succ width =>
    have gap := WordBackends.modular_gap (width+1) (Nat.succ_pos _)
    have product := Nat.mul_le_mul_right (terms.length-1) gap
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at product
    have active : 0<(terms.length-1)+(width+1-1) := by
      by_cases positive : 0<terms.length-1
      · omega
      · have none : terms.length-1=0 := by omega
        simp only [none,Nat.mul_zero,Nat.zero_add] at nonempty
        omega
    have expensive : 2*(rows (compile WordBackends.modular (width+1) terms zero bound).script).length<
        ((rows (compile WordBackends.modular (width+1) terms zero bound).script).map List.length).sum := by omega
    exact ClauseCosts.width_three_of_cost _ (GuardedPrograms.width _ 3 (bounded _ _ _ _ _)) expensive

end NPFormal.AccumulatorRows
