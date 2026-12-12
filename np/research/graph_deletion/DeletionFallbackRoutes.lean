import DeletionFallbackCNF
import FiniteRouteFrontier
import MemoizedPartition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFallbackRoutes
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean target)
open DeletionFallbackSelector (BudgetRequest GraphRequest Candidate)
open NumericRoutes (threeSatProblem threeSatToSum)
open NumericILP (sumProblem knapsackProblem sumToKnapsackReduction)

abbrev Recipe := BudgetRequest × GraphRequest

/-- The same request pairs used by the production deletion CNF frontier. -/
def recipes : List Recipe :=
  ([.cycles,.reachability] : List GraphRequest).flatMap (fun graph =>
    ([.auto,.binary,.unary,.direct] : List BudgetRequest).map (fun budget => (budget,graph)))

theorem recipe_member (r : Recipe) (supported : r.2 = .cycles ∨ r.2 = .reachability) :
    r ∈ recipes := by
  obtain ⟨budget,graph⟩ := r
  rcases supported with h | h <;> cases h <;> cases budget <;> simp [recipes]

def compileRecipe {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (narrow : Bool) (r : Recipe) : Candidate (Source kind es k) (target narrow) :=
  (DeletionFallbackCNF.compile kind es shape k r.1 r.2 narrow
    (DeletionFallbackCNF.noCut kind es) (DeletionFallbackCNF.no_cut_iff kind es shape)).candidate

def extend {W : Type} {P Q : Problem} (plan : Candidate W P) (suffix : ParsimoniousReduction P Q) :
    Candidate W Q :=
  ⟨suffix.map plan.output, plan.witnesses.trans (suffix.witnesses plan.output)⟩

def menuWithVerdict {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (narrow : Bool) (good : Bool) (verdict : good = true ↔ DeletionCycleCNF.HitsCycles kind es (fun _ => false))
    (suffix : ParsimoniousReduction (target narrow) Q) :
    List (Recipe × Candidate (Source kind es k) Q) :=
  recipes.map (fun r => (r, extend (DeletionFallbackCNF.compile kind es shape k r.1 r.2 narrow good verdict).candidate suffix))

/-- Share the no-cut check and evaluate every alternative through the full
    suffix before comparing costs. -/
def menu {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (narrow : Bool) (suffix : ParsimoniousReduction (target narrow) Q) :
    List (Recipe × Candidate (Source kind es k) Q) :=
  menuWithVerdict kind es shape k narrow (DeletionFallbackCNF.noCut kind es)
    (DeletionFallbackCNF.no_cut_iff kind es shape) suffix

theorem menu_includes {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (narrow : Bool) (suffix : ParsimoniousReduction (target narrow) Q) (r : Recipe)
    (eligible : r.2 = .cycles ∨ r.2 = .reachability) :
    (r, extend (compileRecipe kind es shape k narrow r) suffix) ∈ menu kind es shape k narrow suffix :=
  List.mem_map.mpr ⟨r, recipe_member r eligible, rfl⟩

def best {W : Type} {Q : Problem} (metrics : List (Q.Instance → Nat))
    (plans : List (Recipe × Candidate W Q)) : List (Recipe × Candidate W Q) :=
  FiniteRouteFrontier.after metrics (fun (r : Recipe × Candidate W Q) => r.2.output) plans

theorem best_nondominated {W : Type} {Q : Problem} (metrics : List (Q.Instance → Nat))
    (plans : List (Recipe × Candidate W Q)) (a : Recipe × Candidate W Q) :
    a ∈ best metrics plans ↔
      a ∈ plans ∧ ∀ b ∈ plans, FiniteRouteFrontier.strict metrics b.2.output a.2.output = false :=
  FiniteRouteFrontier.after_nondominated metrics (fun (r : Recipe × Candidate W Q) => r.2.output) plans a

theorem best_covers {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (narrow : Bool) (suffix : ParsimoniousReduction (target narrow) Q)
    (metrics : List (Q.Instance → Nat)) (r : Recipe) (eligible : r.2 = .cycles ∨ r.2 = .reachability) :
    ∃ b ∈ best metrics (menu kind es shape k narrow suffix),
      FiniteRouteFrontier.weak metrics b.2.output
        (extend (compileRecipe kind es shape k narrow r) suffix).output = true := by
  exact FiniteRouteFrontier.after_covers metrics (fun (r : Recipe × Candidate (Source kind es k) Q) => r.2.output) _ _
    (menu_includes kind es shape k narrow suffix r eligible)

def radix {n : Nat} (base : Nat) (digits : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => digits i + base * acc) 0

theorem radix_eq {n : Nat} (base : Nat) (digits : Fin n → Nat) :
    radix base digits = UnsignedRadix.value base digits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [radix, List.finRange_succ, List.foldr_cons, List.foldr_map, UnsignedRadix.value]
    exact congrArg (fun total => digits 0 + base * total) (ih (fun i => digits i.succ))

def clauseTape (p : CNF) : Vector (List (Literal p.n)) (SatSubsetSum.m p) :=
  Vector.ofFn p.clauses.get

theorem clause_tape_reads (p : CNF) (i : Fin (SatSubsetSum.m p)) :
    (clauseTape p)[i.val] = p.clauses.get i := by
  simp [clauseTape]

def cachedDigits (p : CNF) (rows : Vector (List (Literal p.n)) (SatSubsetSum.m p))
    (item : SatSubsetSum.Item p) : SatSubsetSum.Digit p → Nat
  | .inl j => rows[j.val].countP
      (fun l => decide ((Sum.inl (l.index,l.positive) : SatSubsetSum.Item p) = item)) +
        SatSubsetSum.slackWeight p j item
  | .inr i => SatSubsetSum.choiceWeight p i item

theorem cached_digits_eq (p : CNF) (item : SatSubsetSum.Item p) :
    cachedDigits p (clauseTape p) item = SatSubsetSum.digits p item := by
  funext digit
  cases digit with
  | inl j => simp only [cachedDigits, clause_tape_reads, SatSubsetSum.digits, SatSubsetSum.occurrence]
  | inr i => rfl

/-- Use an indexed clause tape and Horner evaluation for the same integer
    fields as the original positional compiler. -/
def memoizedSum (p : CNF) : NumericILP.SumInstance :=
  let clauses := clauseTape p
  let base := PositionalDigits.base (SatDigitWitnesses.width p)
  let item := (SatSubsetSum.itemIndex p).decode
  let digit := (SatSubsetSum.digitIndex p).decode
  MemoizedPartition.pack (fun i => radix base (cachedDigits p clauses (item i) ∘ digit))
    (SatSubsetSum.target p)

theorem memoized_sum_eq (p : CNF) : memoizedSum p = SatSubsetSum.output p := by
  simp only [memoizedSum, MemoizedPartition.pack_eq, radix_eq, cached_digits_eq,
    SatSubsetSum.output, SatSubsetSum.itemValue, Function.comp_def]

def subsetSum : ParsimoniousReduction threeSatProblem sumProblem where
  map p := memoizedSum p.val
  witnesses p := by
    change WitnessEquiv (Solutions threeSatProblem p) (Solutions sumProblem (memoizedSum p.val))
    rw [memoized_sum_eq]
    exact threeSatToSum.witnesses p

def knapsack : ParsimoniousReduction threeSatProblem knapsackProblem :=
  ⟨fun p => sumToKnapsackReduction.map (subsetSum.map p),
    fun p => (subsetSum.witnesses p).trans (sumToKnapsackReduction.witnesses (subsetSum.map p))⟩

def partition : ParsimoniousReduction threeSatProblem PartitionSum.problem :=
  ⟨fun p => MemoizedPartition.reduction.map (subsetSum.map p),
    fun p => (subsetSum.witnesses p).trans (MemoizedPartition.reduction.witnesses (subsetSum.map p))⟩

end NPFormal.DeletionFallbackRoutes
