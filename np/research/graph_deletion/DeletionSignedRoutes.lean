import DeletionSignedCNF
import DeletionFallbackRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSignedRoutes
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean target)
open DeletionFallbackSelector (BudgetRequest GraphRequest Candidate)
open DeletionSignedCNF (CoverView SignedSource)

structure Request where
  budget : BudgetRequest
  graph : GraphRequest
  narrow : Bool
  useCover : Bool

def requests : List Request :=
  ([.auto,.binary,.unary,.direct] : List BudgetRequest).flatMap (fun budget =>
    ([.auto,.cycles,.reachability] : List GraphRequest).flatMap (fun graph =>
      [false,true].flatMap (fun narrow =>
        [false,true].map (fun useCover => ⟨budget,graph,narrow,useCover⟩))))

theorem request_count : requests.length = 48 := rfl

theorem request_member (request : Request) : request ∈ requests := by
  obtain ⟨budget,graph,narrow,useCover⟩ := request
  cases budget <;> cases graph <;> cases narrow <;> cases useCover <;> simp [requests]

abbrev View {n : Nat} (kind : Kind) (es : Edges n) (k : Int) :=
  Unit → Option (CoverView (Source kind es k.toNat) (slots n es.length kind) k.toNat)

abbrev Suffix (Q : Problem) := (narrow : Bool) → ParsimoniousReduction (target narrow) Q

/-- Every alternative uses the same signed source and complete suffix.
    Skipping a certified cover tests the graph recipes on that same source. -/
def evaluate {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (suffix : Suffix Q) (request : Request) :
    Candidate (SignedSource kind es k) Q :=
  let preferCover := fun _ : Unit => if request.useCover then view () else none
  let encoded := DeletionSignedCNF.compile kind es shape k preferCover request.budget request.graph request.narrow
  DeletionFallbackRoutes.extend encoded.candidate (suffix request.narrow)

def best {Q : Problem} {W : Type} (metrics : List (Q.Instance → Nat))
    (plans : List (Request × Candidate W Q)) : List (Request × Candidate W Q) :=
  FiniteRouteFrontier.after metrics (fun (plan : Request × Candidate W Q) => plan.2.output) plans

def menu {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (suffix : Suffix Q) :
    List (Request × Candidate (SignedSource kind es k) Q) :=
  requests.map (fun request => (request,evaluate kind es shape k view suffix request))

theorem best_nondominated {Q : Problem} {W : Type} (metrics : List (Q.Instance → Nat))
    (plans : List (Request × Candidate W Q)) (a : Request × Candidate W Q) :
    a ∈ best metrics plans ↔
      a ∈ plans ∧ ∀ b ∈ plans, FiniteRouteFrontier.strict metrics b.2.output a.2.output = false :=
  FiniteRouteFrontier.after_nondominated metrics (fun (r : Request × Candidate W Q) => r.2.output) plans a

theorem best_covers {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (suffix : Suffix Q) (metrics : List (Q.Instance → Nat))
    (request : Request) :
    ∃ b ∈ best metrics (menu kind es shape k view suffix),
      FiniteRouteFrontier.weak metrics b.2.output
        (evaluate kind es shape k view suffix request).output = true := by
  let candidate := (request,evaluate kind es shape k view suffix request)
  have present : candidate ∈ menu kind es shape k view suffix :=
    List.mem_map.mpr ⟨request,request_member request,rfl⟩
  exact FiniteRouteFrontier.after_covers metrics (fun (r : Request × Candidate (SignedSource kind es k) Q) =>
    r.2.output) _ candidate present

def rawSubsetSum : ParsimoniousReduction satProblem NumericILP.sumProblem where
  map := DeletionFallbackRoutes.memoizedSum
  witnesses p :=
    let outputEqual := DeletionFallbackRoutes.memoized_sum_eq p
    let codecEqual := congrArg (fun out =>
      WitnessEquiv (Solutions satProblem p) (Solutions NumericILP.sumProblem out)) outputEqual
    Eq.mpr codecEqual (SatSubsetSum.witnesses p)

def subsetSum : Suffix NumericILP.sumProblem
  | false => rawSubsetSum
  | true => DeletionFallbackRoutes.subsetSum

def fromSum {Q : Problem} (tail : ParsimoniousReduction NumericILP.sumProblem Q) : Suffix Q :=
  fun narrow =>
    let first := subsetSum narrow
    ⟨fun p => tail.map (first.map p),fun p => (first.witnesses p).trans (tail.witnesses (first.map p))⟩

def knapsack : Suffix NumericILP.knapsackProblem :=
  fromSum NumericILP.sumToKnapsackReduction

def partition : Suffix PartitionSum.problem :=
  fromSum MemoizedPartition.reduction

end NPFormal.DeletionSignedRoutes
