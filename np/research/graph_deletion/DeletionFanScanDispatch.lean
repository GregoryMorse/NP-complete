import DeletionFanOrderedTapes
import DeletionFanScanGuard
import DeletionDiscoveredViews
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanScanDispatch
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionSignedCNF (CoverView Selection SignedSource)
open DeletionFan (Mode)
open DeletionFanParser (base coreLabels checked)
open DeletionFanScanGuard (resultCheck)
open DeletionFanScanOrder (Lex observedBundles observed_bundles_eq)
open DeletionDiscoveredViews (cliqueView)

def kindOf : Mode → Kind
  | .forest => .forest
  | .oddCycle => .odd

def certifiedView {m : Nat} (mode : Mode) (raw : Edges m) (shape : Clean (kindOf mode) raw) (k : Nat)
    (accepted : checked raw k (some (cliqueView (base raw)).owner) = true) :
    CoverView (Source (kindOf mode) raw k) m k :=
  let partition := some (cliqueView (base raw))
  let owner := some (cliqueView (base raw)).owner
  match mode with
  | .forest => DeletionSignedForestInput.forestFan raw shape k owner accepted partition
  | .oddCycle => DeletionSignedCoverInputs.oddFan raw shape k owner accepted partition

theorem check_agrees {m : Nat} (mode : Mode) (raw : Edges m) (shape : Clean (kindOf mode) raw) (k : Nat) :
    resultCheck raw k = checked raw k (some (cliqueView (base raw)).owner) :=
  DeletionFanScanGuard.result_check_agrees raw shape.loopless k

def fanView {m : Nat} (mode : Mode) (raw : Edges m) (shape : Clean (kindOf mode) raw) (k : Nat) :
    Option (CoverView (Source (kindOf mode) raw k) m k) :=
  if seen : resultCheck raw k = true then
    some (certifiedView mode raw shape k (check_agrees mode raw shape k ▸ seen))
  else none

theorem fan_view_eq {m : Nat} (mode : Mode) (raw : Edges m) (shape : Clean (kindOf mode) raw) (k : Nat) :
    fanView mode raw shape k = if proof : checked raw k (some (cliqueView (base raw)).owner) = true then
      some (certifiedView mode raw shape k proof) else none := by
  have agrees := check_agrees mode raw shape k
  by_cases accepted : checked raw k (some (cliqueView (base raw)).owner) = true
  · have seen : resultCheck raw k = true := agrees.trans accepted
    simp [fanView,accepted,seen]
  · have missing : ¬ resultCheck raw k = true := fun seen => accepted (agrees ▸ seen)
    simp [fanView,accepted,missing]

def discover {m : Nat} (raw : Edges m) (k : Nat) :
    (kind : Kind) → Clean kind raw → Option (CoverView (Source kind raw k) (slots m raw.length kind) k)
  | .forest, shape => fanView .forest raw shape k
  | .odd, shape => fanView .oddCycle raw shape k
  | .directedVertex, shape => DeletionDiscoveredViews.reciprocal raw shape k
  | .directedArc, shape => DeletionDiscoveredViews.ports raw shape k

theorem discover_eq {m : Nat} (raw : Edges m) (k : Nat) (kind : Kind) (shape : Clean kind raw) :
    discover raw k kind shape = DeletionDiscoveredViews.discover raw k kind shape := by
  cases kind with
  | forest => exact fan_view_eq .forest raw shape k
  | odd => exact fan_view_eq .oddCycle raw shape k
  | directedVertex => rfl
  | directedArc => rfl

def viewFields {W : Type} {m k : Nat} (view : CoverView W m k) : List (Fin m) × List (Nat × Nat) :=
  ((List.finRange view.order).map view.core,view.edges.map fun (a,b) => (a.val,b.val))

theorem certified_fields {m : Nat} (mode : Mode) (raw : Edges m) (shape : Clean (kindOf mode) raw) (k : Nat)
    (accepted : checked raw k (some (cliqueView (base raw)).owner) = true) :
    viewFields (certifiedView mode raw shape k accepted) =
      (coreLabels raw,(base raw).map (fun (a,b) => (a.val,b.val))) := by
  have tape : (List.finRange (coreLabels raw).length).map (coreLabels raw).get = coreLabels raw := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  cases mode <;>
    change ((List.finRange (coreLabels raw).length).map (coreLabels raw).get,
      (base raw).map (fun (a,b) => (a.val,b.val))) = _ <;>
    rw [tape]

def observedView {m : Nat} (raw : Edges m) (k : Nat) : Option (List (Fin m) × List (Nat × Nat)) :=
  if resultCheck raw k then some (coreLabels raw,(observedBundles raw).map Prod.fst) else none

theorem observed_view_agrees {m : Nat} (mode : Mode) (raw : Edges m) (shape : Clean (kindOf mode) raw) (k : Nat)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (sorted : raw.Pairwise Lex) :
    observedView raw k = (fanView mode raw shape k).map viewFields := by
  by_cases seen : resultCheck raw k = true
  · have keys : (observedBundles raw).map Prod.fst = (base raw).map (fun (a,b) => (a.val,b.val)) := by
      rw [observed_bundles_eq raw ordered sorted,List.map_map]
      rfl
    simp [observedView,fanView,seen,keys,certified_fields]
  · simp [observedView,fanView,seen]

def compile {m : Nat} (kind : Kind) (raw : Edges m) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  DeletionSignedCNF.compile kind raw shape k (fun _ => discover raw k.toNat kind shape) budget graph narrow

/-- Refining the fan scan preserves the whole compiler result, including
    the branch, literal tape, and both witness maps at either width. -/
theorem compile_agrees {m : Nat} (kind : Kind) (raw : Edges m) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compile kind raw shape k budget graph narrow =
      DeletionDiscoveredViews.compile kind raw shape k budget graph narrow := by
  unfold compile DeletionDiscoveredViews.compile
  simp only [discover_eq]

end NPFormal.DeletionFanScanDispatch
