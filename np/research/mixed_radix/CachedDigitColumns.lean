import MemoizedNumericPortfolio
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CachedDigitColumns
open SatSubsetSum (m Digit digitIndex)
open MemoizedPositionalSuffix (arrayView digit)

def evaluate {D : Type} (columns : List (D × Nat)) (f : D → Nat) : Nat :=
  columns.foldr (fun (d,b) acc => f d + b * acc) 0

theorem evaluate_eq {D : Type} {n : Nat} (index : Fin n → D) (r f : D → Nat) :
    evaluate ((List.finRange n).map (fun i => (index i,r (index i)))) f =
      MixedRadix.value (r ∘ index) (f ∘ index) := by
  rw [← MemoizedPositionalSuffix.horner_eq]
  simp [evaluate,MemoizedPositionalSuffix.horner,List.foldr_map,Function.comp_def]

/-- In the inner loop, the radix and its digit coordinate are already known.
    Pass one decoded item to the fold for each output coefficient. -/
def emit {A : Type} [DecidableEq A] {n : Nat} (p : CNF)
    (literal : Literal p.n → A) (slack : Fin (m p) → A → Nat)
    (choice : Fin p.n → A → Nat) (r goal : Digit p → Nat) (index : Fin n → A) :
    NumericILP.SumInstance :=
  let rows := arrayView p.clauses.get
  let columns := (List.finRange (m p+p.n)).map fun i =>
    let d := (digitIndex p).decode i
    (d,r d)
  let value := fun a => evaluate columns (digit p rows literal slack choice a)
  MemoizedPartition.pack (value ∘ index) (evaluate columns goal)

theorem emit_eq {A : Type} [DecidableEq A] {n : Nat} (p : CNF)
    (literal : Literal p.n → A) (slack : Fin (m p) → A → Nat)
    (choice : Fin p.n → A → Nat) (r goal : Digit p → Nat) (index : Fin n → A) :
    emit p literal slack choice r goal index =
      MemoizedPositionalSuffix.emit p literal slack choice r goal index := by
  rw [MemoizedPositionalSuffix.emit_eq]
  simp only [emit,evaluate_eq,MemoizedPositionalSuffix.array_eq,Function.comp_def,MemoizedPartition.pack_eq]

def mixedIndex (p : CNF) : Fin (SatMixedSum.size p) → SatMixedSum.Item p :=
  let data : Vector (SatMixedSum.Item p) (SatMixedSum.size p) :=
    ⟨(SatMixedSum.itemEnumeration p).values.toArray,by simp [SatMixedSum.size]⟩
  fun i => data[i.val]

theorem mixedIndex_eq (p : CNF) : mixedIndex p=(SatMixedSum.itemIndex p).decode := by
  funext i
  let xs := (SatMixedSum.itemEnumeration p).values
  change xs.toArray[i.val]'(by simpa [xs,SatMixedSum.size] using i.isLt) = xs[i.val]'i.isLt
  rw [List.getElem_toArray]
  rfl

def mixed (p : CNF) : NumericILP.SumInstance :=
  emit p (fun l => Sum.inl (l.index,l.positive)) (SatMixedSum.slackWeight p) (SatMixedSum.choiceWeight p)
    (SatMixedSum.radix p) (SatMixedSum.targetDigit p) (mixedIndex p)

theorem mixed_eq (p : CNF) : mixed p=MemoizedPositionalSuffix.mixed p := by
  rw [mixed,emit_eq,mixedIndex_eq]
  rfl

def uniform (p : CNF) : NumericILP.SumInstance :=
  let bound := SatDigitWitnesses.width p
  let r := PositionalDigits.base bound
  emit p (fun l => Sum.inl (l.index,l.positive)) (SatSubsetSum.slackWeight p) (SatSubsetSum.choiceWeight p)
    (fun _ => r) (SatSubsetSum.targetDigit p) (SatSubsetSum.itemIndex p).decode

theorem uniform_eq (p : CNF) : uniform p=MemoizedPositionalSuffix.uniform p := by
  rw [uniform,emit_eq]
  rfl

def reduction (r : SatMixedRoutes.Recipe) : ParsimoniousReduction satProblem NumericILP.sumProblem :=
  match r with
  | .mixed => ⟨mixed,fun p => (mixed_eq p).symm ▸ (MemoizedPositionalSuffix.route .mixed).witnesses p⟩
  | .uniform => ⟨uniform,fun p => (uniform_eq p).symm ▸ (MemoizedPositionalSuffix.route .uniform).witnesses p⟩

theorem reduction_map (r : SatMixedRoutes.Recipe) (p : CNF) :
    (reduction r).map p=(MemoizedPositionalSuffix.route r).map p := by
  cases r
  · exact uniform_eq p
  · exact mixed_eq p

def subsetSum : NumericPrefixPortfolio.Suffix NumericILP.sumProblem :=
  MemoizedNumericPortfolio.replaceMap MemoizedNumericPortfolio.subsetSum reduction reduction_map

theorem compose_eq {Q : Problem} (suffix : ParsimoniousReduction NumericILP.sumProblem Q)
    (r : SatMixedRoutes.Recipe) (p : CNF) :
    ((reduction r).trans suffix).map p =
      ((MemoizedPositionalSuffix.route r).trans suffix).map p :=
  congrArg suffix.map (reduction_map r p)

def knapsack : NumericPrefixPortfolio.Suffix NumericILP.knapsackProblem :=
  MemoizedNumericPortfolio.replaceMap MemoizedNumericPortfolio.knapsack
    (fun r => (reduction r).trans NumericILP.sumToKnapsackReduction)
    (compose_eq NumericILP.sumToKnapsackReduction)

def partition : NumericPrefixPortfolio.Suffix PartitionSum.problem :=
  MemoizedNumericPortfolio.replaceMap MemoizedNumericPortfolio.partition
    (fun r => (reduction r).trans MemoizedPartition.reduction)
    (compose_eq MemoizedPartition.reduction)

end NPFormal.CachedDigitColumns
