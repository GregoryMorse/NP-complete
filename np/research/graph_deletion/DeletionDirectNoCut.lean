import DeletionNoCutReach
import DeletionNoCutForest
import DeletionDiscoveredMaskCover
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionDirectNoCut
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleCNF (HitsCycles)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean noCut no_cut_iff)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionConstantCNF (blank)
open DeletionSignedCNF (CoverView Selection SignedSource fromEncoding emptyEncoding shiftSource naturalize fallback)

def check {n : Nat} (kind : Kind) (raw : Edges n) : Bool :=
  match kind with
  | .directedVertex => DeletionNoCutReach.directed raw
  | .directedArc => DeletionNoCutReach.directed raw
  | .odd => DeletionNoCutReach.odd raw
  | .forest => DeletionNoCutForest.forest raw

private theorem blank_arcs {n : Nat} (raw : Edges n) :
    DeletionDirectedInit.ArcPresent raw blank = (fun i j => (i,j) ∈ raw) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨index,h,_⟩
    exact List.mem_iff_get.mpr ⟨index,h⟩
  · intro h
    obtain ⟨index,key⟩ := List.mem_iff_get.mp h
    exact ⟨index,key,rfl⟩

theorem check_iff {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) :
    check kind raw = true ↔ HitsCycles kind raw blank := by
  cases kind with
  | directedVertex =>
    exact (DeletionNoCutReach.directed_iff raw).trans
      (DeletionDirectedCycleBridge.vertex raw shape.loopless blank).symm
  | directedArc =>
    have same := DeletionDirectedCycleBridge.arc raw shape.loopless blank
    rw [blank_arcs raw] at same
    exact (DeletionNoCutReach.directed_iff raw).trans same.symm
  | odd =>
    exact (DeletionNoCutReach.odd_iff raw).trans
      (DeletionParityCycleBridge.odd raw shape.loopless blank).symm
  | forest =>
    exact (DeletionNoCutForest.forest_iff raw (shape.ordered rfl)).trans
      (DeletionForestCycleBridge.forest raw shape.loopless blank).symm

theorem check_eq {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) :
    check kind raw = noCut kind raw :=
  Bool.eq_iff_iff.mpr ((check_iff kind raw shape).trans (no_cut_iff kind raw shape).symm)

abbrev Verdict {n : Nat} (kind : Kind) (raw : Edges n) :=
  {good : Bool // good = true ↔ HitsCycles kind raw blank}

/-- The signed fallback consumes a sound graph verdict after the negative
    and empty-slot guards. The reachability emitter remains selectable. -/
def compileWithoutView {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (decideBlank : Unit → Verdict kind raw) (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  if low : k < 0 then
    ⟨.negative,fromEncoding narrow (DeletionConstantCNF.negative _ k low)⟩
  else if empty : slots n raw.length kind = 0 then
    ⟨.empty,fromEncoding narrow (emptyEncoding kind raw k (by omega) empty)⟩
  else
    let verdict := decideBlank ()
    if zero : k = 0 then by
      subst k
      exact ⟨.zero,fromEncoding narrow (DeletionConstantCNF.zero _ verdict.val verdict.property)⟩
    else
      let plan := fallback kind raw shape k.toNat budget graph narrow verdict.val verdict.property
      shiftSource (naturalize kind raw k (by omega)) plan

theorem compile_without_view_agrees {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compileWithoutView kind raw shape k (fun _ => ⟨check kind raw,check_iff kind raw shape⟩) budget graph narrow =
      DeletionSignedCNF.compile kind raw shape k (fun _ => none) budget graph narrow := by
  have same : (fun _ : Unit => (⟨check kind raw,check_iff kind raw shape⟩ : Verdict kind raw)) =
      (fun _ => ⟨noCut kind raw,no_cut_iff kind raw shape⟩) := by
    funext token
    exact Subtype.ext (check_eq kind raw shape)
  rw [same]
  by_cases zero : k = 0
  · subst k
    simp [compileWithoutView,DeletionSignedCNF.compile]
  · simp [compileWithoutView,DeletionSignedCNF.compile,zero]

private theorem inactive_no_view {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (view : Unit → Option (CoverView (Source kind raw k.toNat) (slots n raw.length kind) k.toNat))
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool)
    (inactive : ¬ (0 < k ∧ 0 < slots n raw.length kind)) :
    DeletionSignedCNF.compile kind raw shape k view budget graph narrow =
      DeletionSignedCNF.compile kind raw shape k (fun _ => none) budget graph narrow := by
  by_cases low : k < 0
  · simp [DeletionSignedCNF.compile,low]
  by_cases empty : slots n raw.length kind = 0
  · simp [DeletionSignedCNF.compile,low,empty]
  have zero : k = 0 := by omega
  subst k
  simp [DeletionSignedCNF.compile,empty]

/-- A discovered mask cover keeps its own shortcut. The other paths use
    direct graph checks instead of constructing a circuit for the empty mask. -/
def compile {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  let direct := fun () => compileWithoutView kind raw shape k
    (fun _ => ⟨check kind raw,check_iff kind raw shape⟩) budget graph narrow
  if active : 0 < k ∧ 0 < slots n raw.length kind then
    match DeletionDiscoveredMaskCover.discover raw k.toNat kind shape with
    | none => direct ()
    | some cert => DeletionMaskCoverDispatch.compileKnown kind raw shape k active.1 cert budget graph narrow
  else direct ()

theorem compile_agrees {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compile kind raw shape k budget graph narrow =
      DeletionDiscoveredMaskCover.compile kind raw shape k budget graph narrow := by
  unfold compile DeletionDiscoveredMaskCover.compile DeletionMaskCoverDispatch.compile
  by_cases active : 0 < k ∧ 0 < slots n raw.length kind
  · simp only [active]
    cases had : DeletionDiscoveredMaskCover.discover raw k.toNat kind shape with
    | none => exact compile_without_view_agrees kind raw shape k budget graph narrow
    | some cert => rfl
  · simp only [active,dite_false]
    rw [compile_without_view_agrees]
    exact (inactive_no_view kind raw shape k _ budget graph narrow active).symm

theorem selection_eq {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compile kind raw shape k budget graph narrow =
      DeletionDiscoveredViews.compile kind raw shape k budget graph narrow :=
  (compile_agrees kind raw shape k budget graph narrow).trans
    (DeletionDiscoveredMaskCover.compile_agrees kind raw shape k budget graph narrow)

end NPFormal.DeletionDirectNoCut
