import DeletionMeasuredFallback
import DeletionDirectNoCut
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionMeasuredSigned
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionFallbackCNF (Clean)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionSignedCNF (Selection SignedSource naturalize shiftSource)

def uncovered {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (positive : 0<k) (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  let plan := DeletionMeasuredFallback.compile kind raw shape k.toNat budget graph narrow
    (DeletionDirectNoCut.check kind raw) (DeletionDirectNoCut.check_iff kind raw shape)
  let branch := match plan.graph with
    | none => .budgetOnly
    | some .cycles => .cycles
    | some .reachability => .reachability
  shiftSource (naturalize kind raw k (by omega)) ⟨branch,plan.candidate⟩

theorem uncovered_eq {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (positive : 0<k) (live : 0<slots n raw.length kind)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    uncovered kind raw shape k positive budget graph narrow =
      DeletionDirectNoCut.compileWithoutView kind raw shape k
        (fun _ => ⟨DeletionDirectNoCut.check kind raw,DeletionDirectNoCut.check_iff kind raw shape⟩)
        budget graph narrow := by
  have low : ¬ k<0 := by omega
  have empty : ¬ slots n raw.length kind=0 := by omega
  have zero : ¬ k=0 := by omega
  unfold uncovered
  erw [DeletionMeasuredFallback.compile_agrees]
  simp [DeletionDirectNoCut.compileWithoutView,DeletionSignedCNF.fallback,low,empty,zero] <;> first | rfl | exact Eq.refl _

/-- Positive uncovered requests use the exact scores of the available
    graph recipes. Signed guards and checked cover dispatch are shared. -/
def compile {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  if active : 0<k ∧ 0<slots n raw.length kind then
    match DeletionDiscoveredMaskCover.discover raw k.toNat kind shape with
    | some cert => DeletionMaskCoverDispatch.compileKnown kind raw shape k active.1 cert budget graph narrow
    | none => uncovered kind raw shape k active.1 budget graph narrow
  else DeletionDirectNoCut.compile kind raw shape k budget graph narrow

theorem compile_agrees {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compile kind raw shape k budget graph narrow = DeletionDirectNoCut.compile kind raw shape k budget graph narrow := by
  unfold compile
  by_cases active : 0<k ∧ 0<slots n raw.length kind
  · rw [dite_eq_left active]
    unfold DeletionDirectNoCut.compile
    rw [dite_eq_left active]
    cases found : DeletionDiscoveredMaskCover.discover raw k.toNat kind shape with
    | none => exact uncovered_eq kind raw shape k active.1 active.2 budget graph narrow
    | some cert => rfl
  · rw [dite_eq_right active]

end NPFormal.DeletionMeasuredSigned
