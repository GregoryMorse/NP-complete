import DeletionMeasuredSigned
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionRegisteredCompiler
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleCNF (HitsCycles)
open DeletionFallbackCNF (Clean target reachState reach_valid)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionSignedCNF (SignedSource)
open TightCoverBudget (selectedCount)

structure Instance (kind : Kind) where
  n : Nat
  edges : Edges n
  bound : Int
  clean : Clean kind edges

def ofLists (kind : Kind) (n : Nat) (edges : Edges n) (bound : Int)
    (loopless : edges.all (fun e => decide (e.1 ≠ e.2)) = true)
    (simple : edges.Nodup)
    (ordered : kind = .forest → edges.all (fun e => decide (e.1 < e.2)) = true) :
    Instance kind :=
  ⟨n,edges,bound,⟨DeletionCycleIncidence.loop_test edges loopless,simple,
    fun h => ⟨simple,fun e mem => of_decide_eq_true (List.all_eq_true.mp (ordered h) e mem)⟩⟩⟩

def problem (kind : Kind) : Problem where
  Instance := Instance kind
  Witness p := Fin (slots p.n p.edges.length kind) → Bool
  valid p w := HitsCycles kind p.edges w ∧ (selectedCount w : Int) ≤ p.bound

def decision (kind : Kind) (p : Instance kind) (w : Fin (slots p.n p.edges.length kind) → Bool) : Bool :=
  if p.bound < 0 then false
  else MemoizedPrograms.valid (reachState kind p.edges p.bound.toNat .direct false).script w

theorem decision_iff (kind : Kind) (p : Instance kind) (w : Fin (slots p.n p.edges.length kind) → Bool) :
    decision kind p w = true ↔ (problem kind).valid p w := by
  change decision kind p w = true ↔ HitsCycles kind p.edges w ∧ (selectedCount w : Int) ≤ p.bound
  unfold decision
  split
  · rename_i negative
    constructor
    · intro bad
      contradiction
    · intro hit
      have count := hit.2
      omega
  · rename_i nonnegative
    have same : selectedCount w ≤ p.bound.toNat ↔ (selectedCount w : Int) ≤ p.bound := by omega
    rw [MemoizedPrograms.valid_correct]
    change (reachState kind p.edges p.bound.toNat .direct false).valid w = true ↔ _
    exact (reach_valid kind p.edges p.clean p.bound.toNat .direct false w).trans
      ((and_congr same Iff.rfl).trans and_comm)

def selection (kind : Kind) (p : Instance kind) (budget : BudgetRequest)
    (graph : GraphRequest) (narrow : Bool) : DeletionSignedCNF.Selection (SignedSource kind p.edges p.bound) narrow :=
  DeletionMeasuredSigned.compile kind p.edges p.clean p.bound budget graph narrow

def reduction (kind : Kind) (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    ParsimoniousReduction (problem kind) (target narrow) where
  map p := (selection kind p budget graph narrow).candidate.output
  witnesses p := (selection kind p budget graph narrow).candidate.witnesses

theorem selection_agrees (kind : Kind) (p : Instance kind) (budget : BudgetRequest)
    (graph : GraphRequest) (narrow : Bool) :
    selection kind p budget graph narrow =
      DeletionDirectNoCut.compile kind p.edges p.clean p.bound budget graph narrow :=
  DeletionMeasuredSigned.compile_agrees kind p.edges p.clean p.bound budget graph narrow

end NPFormal.DeletionRegisteredCompiler
