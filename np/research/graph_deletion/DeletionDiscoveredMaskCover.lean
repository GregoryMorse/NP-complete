import DeletionMaskCoverDispatch
import DeletionFanScanDispatch
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionDiscoveredMaskCover
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionSignedCNF (CoverView Selection SignedSource)
open DeletionMaskCoverDispatch (MaskCover)

theorem keeps_masks {m : Nat} (raw : Edges m) (k : Nat) (kind : Kind) (shape : Clean kind raw)
    (view : CoverView (Source kind raw k) (slots m raw.length kind) k)
    (seen : DeletionFanScanDispatch.discover raw k kind shape = some view) :
    ∀ w, (view.words.encode w).val = w.val := by
  rw [DeletionFanScanDispatch.discover_eq] at seen
  cases kind <;> dsimp only [DeletionDiscoveredViews.discover] at seen
  all_goals
    first
    | unfold DeletionDiscoveredViews.forestFan at seen
    | unfold DeletionDiscoveredViews.oddFan at seen
    | unfold DeletionDiscoveredViews.reciprocal at seen
    | unfold DeletionDiscoveredViews.ports at seen
    dsimp only at seen
    split at seen
    · have eq := Option.some.inj seen
      subst view
      intro w
      rfl
    · contradiction

def discover {m : Nat} (raw : Edges m) (k : Nat) (kind : Kind) (shape : Clean kind raw) :
    Option (MaskCover kind raw k) :=
  match seen : DeletionFanScanDispatch.discover raw k kind shape with
  | none => none
  | some view => some ⟨view,keeps_masks raw k kind shape view seen⟩

theorem erase_discovery {m : Nat} (raw : Edges m) (k : Nat) (kind : Kind) (shape : Clean kind raw) :
    (discover raw k kind shape).map MaskCover.view = DeletionFanScanDispatch.discover raw k kind shape := by
  unfold discover
  split <;> simp_all

theorem verdict_from_view {m : Nat} (raw : Edges m) (k : Nat) (kind : Kind) (shape : Clean kind raw)
    (view : CoverView (Source kind raw k) (slots m raw.length kind) k)
    (seen : DeletionFanScanDispatch.discover raw k kind shape = some view) :
    DeletionFallbackCNF.noCut kind raw = view.edges.isEmpty :=
  DeletionMaskCoverDispatch.no_cut_eq_empty shape ⟨view,keeps_masks raw k kind shape view seen⟩

def compile {m : Nat} (kind : Kind) (raw : Edges m) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  DeletionMaskCoverDispatch.compile kind raw shape k (fun _ => discover raw k.toNat kind shape) budget graph narrow

/-- The smaller no-cut test preserves the entire result of the signed
    dispatcher, including branch, CNF order, and both witness codecs. -/
theorem compile_agrees {m : Nat} (kind : Kind) (raw : Edges m) (shape : Clean kind raw) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compile kind raw shape k budget graph narrow =
      DeletionDiscoveredViews.compile kind raw shape k budget graph narrow := by
  unfold compile
  rw [DeletionMaskCoverDispatch.compile_agrees]
  unfold DeletionDiscoveredViews.compile
  simp only [erase_discovery,DeletionFanScanDispatch.discover_eq]

end NPFormal.DeletionDiscoveredMaskCover
