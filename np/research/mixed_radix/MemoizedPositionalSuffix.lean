import SatMixedRoutes
import Init.Data.Vector.OfFn
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MemoizedPositionalSuffix
open SatSubsetSum (m Digit digitIndex)

def arrayView {A : Type} {n : Nat} (f : Fin n → A) : Fin n → A :=
  let tape := Vector.ofFn f
  fun i => tape[i.val]

theorem array_eq {A : Type} {n : Nat} (f : Fin n → A) : arrayView f=f := by
  funext i
  simp [arrayView]

def horner {n : Nat} (r a : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => a i+r i*acc) 0

theorem horner_eq {n : Nat} (r a : Fin n → Nat) : horner r a=MixedRadix.value r a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [horner,List.finRange_succ,List.foldr_cons,List.foldr_map,MixedRadix.value]
    exact congrArg (fun v => a 0+r 0*v) (ih (fun i => r i.succ) (fun i => a i.succ))

def digit {A : Type} [DecidableEq A] (p : CNF) (rows : Fin (m p) → List (Literal p.n))
    (literal : Literal p.n → A) (slack : Fin (m p) → A → Nat)
    (choice : Fin p.n → A → Nat) (item : A) : Digit p → Nat
  | .inl row => (rows row).countP (fun l => decide (literal l=item)) + slack row item
  | .inr var => choice var item

/-- One shared clause tape and one radix tape serve every coefficient. Each
    integer is materialized before its declared field width is computed. -/
def emit {A : Type} [DecidableEq A] {n : Nat} (p : CNF)
    (literal : Literal p.n → A) (slack : Fin (m p) → A → Nat)
    (choice : Fin p.n → A → Nat) (r goal : Digit p → Nat) (index : Fin n → A) :
    NumericILP.SumInstance :=
  let rows := arrayView p.clauses.get
  let decode := arrayView (digitIndex p).decode
  let radix := arrayView (r ∘ decode)
  let value := fun i => horner radix (digit p rows literal slack choice (index i) ∘ decode)
  MemoizedPartition.pack value (horner radix (goal ∘ decode))

theorem emit_eq {A : Type} [DecidableEq A] {n : Nat} (p : CNF)
    (literal : Literal p.n → A) (slack : Fin (m p) → A → Nat)
    (choice : Fin p.n → A → Nat) (r goal : Digit p → Nat) (index : Fin n → A) :
    emit p literal slack choice r goal index =
      SumFields.pack (fun i => MixedRadix.value (r ∘ (digitIndex p).decode)
        (digit p p.clauses.get literal slack choice (index i) ∘ (digitIndex p).decode))
        (MixedRadix.value (r ∘ (digitIndex p).decode) (goal ∘ (digitIndex p).decode)) := by
  simp only [emit,array_eq,horner_eq,MemoizedPartition.pack_eq]

def mixed (p : CNF) : NumericILP.SumInstance :=
  emit p (fun l => Sum.inl (l.index,l.positive)) (SatMixedSum.slackWeight p) (SatMixedSum.choiceWeight p)
    (SatMixedSum.radix p) (SatMixedSum.targetDigit p) (SatMixedSum.itemIndex p).decode

theorem mixed_eq (p : CNF) : mixed p=SatMixedSum.output p := by
  rw [mixed, emit_eq]
  rfl

def uniform (p : CNF) : NumericILP.SumInstance :=
  emit p (fun l => Sum.inl (l.index,l.positive)) (SatSubsetSum.slackWeight p) (SatSubsetSum.choiceWeight p)
    (fun _ => PositionalDigits.base (SatDigitWitnesses.width p))
    (SatSubsetSum.targetDigit p) (SatSubsetSum.itemIndex p).decode

theorem uniform_eq (p : CNF) : uniform p=SatSubsetSum.output p := by
  rw [uniform,emit_eq]
  simp only [Function.comp_def,MixedRadix.uniform]
  rfl

def route : SatMixedRoutes.Recipe → ParsimoniousReduction satProblem NumericILP.sumProblem
  | .mixed => ⟨mixed,fun p => (mixed_eq p).symm ▸ SatMixedSum.witnesses p⟩
  | .uniform => ⟨uniform,fun p => (uniform_eq p).symm ▸ SatSubsetSum.witnesses p⟩

theorem route_map (r : SatMixedRoutes.Recipe) (p : CNF) :
    (route r).map p=(SatMixedRoutes.subsetSum r).map p := by
  cases r
  · exact (uniform_eq p).trans (SatMixedRoutes.uniform_map p).symm
  · exact (mixed_eq p).trans (SatMixedRoutes.mix_map p).symm

end NPFormal.MemoizedPositionalSuffix
