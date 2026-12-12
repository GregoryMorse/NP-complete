import DeletionPortBundles
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortReturnedView
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout base)
open DeletionPortBundles (reciprocal observedEdges observedSlots countedFan viewSlots edgeLabels)
open DeletionPortEvents (observedWidth)
open DeletionPortWholeScanCheck (scanCheck)
open DeletionAsymmetricPorts (costs)
open DeletionSignedCNF (CoverView)

def reverseCheck {m : Nat} (raw : Edges m) : Bool :=
  let indices := List.finRange (pairs raw).length
  let seen := observedWidth raw
  indices.all fun i => indices.all fun j => decide (0 < seen i j → 0 < seen j i)

theorem reverse_check_iff {m : Nat} (raw : Edges m) : reverseCheck raw = true ↔ reciprocal raw := by
  simp only [reverseCheck,reciprocal,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]

def resultCheck {m : Nat} (raw : Edges m) (k : Nat) : Bool :=
  decide (0 < raw.length) && decide (1 ≤ k) && decide (0 < (pairs raw).length) &&
    scanCheck raw && reverseCheck raw && decide (0 < (observedEdges raw).length) &&
    DeletionBitmapCoverGuard.check (countedFan raw) k

theorem result_check_iff {m : Nat} (raw : Edges m) (clean : DeletionFallbackCNF.Clean .directedArc raw) (k : Nat) :
    resultCheck raw k = true ↔ (DeletionDiscoveredViews.ports raw clean k).isSome = true := by
  rw [DeletionPortRecognition.recognizes_iff raw clean k]
  simp only [resultCheck,Bool.and_eq_true,decide_eq_true_eq,reverse_check_iff,and_assoc]
  constructor
  · rintro ⟨live,positive,core,shapeGood,twoWay,nonempty,guard⟩
    have shape := (DeletionPortWholeScanCheck.scan_check_iff raw live clean.simple).mp shapeGood
    rw [DeletionPortBundles.observed_edges_eq raw shape clean.simple twoWay] at nonempty
    rw [DeletionPortBundles.guard_agrees raw shape clean.simple] at guard
    have hasEdge : base raw ≠ [] := fun abort => by simp [abort] at nonempty
    have enough := (DeletionCoverWidthMinimum.least_widths (costs (layout raw)) k hasEdge).mp guard
    exact ⟨live,positive,core,nonempty,shape,enough⟩
  · rintro ⟨live,positive,core,nonempty,shape,enough⟩
    have twoWay := DeletionPortBundles.reciprocal_of_guard raw shape clean.simple k enough
    have hasEdge : base raw ≠ [] := fun abort => by simp [abort] at nonempty
    have guard := (DeletionCoverWidthMinimum.least_widths (costs (layout raw)) k hasEdge).mpr enough
    exact ⟨live,positive,core,(DeletionPortWholeScanCheck.scan_check_iff raw live clean.simple).mpr shape,twoWay,
      (DeletionPortBundles.observed_edges_eq raw shape clean.simple twoWay).symm ▸ nonempty,
      (DeletionPortBundles.guard_agrees raw shape clean.simple k).symm ▸ guard⟩

structure Description where
  slots : Nat
  original : List Nat
  edges : List (Nat × Nat)
  deriving DecidableEq

def Description.free (view : Description) : List Nat :=
  (List.range view.slots).filter (fun j => !(view.original.contains j))

def describe {W : Type} {s k : Nat} (view : CoverView W s k) : Description :=
  ⟨s,viewSlots view,edgeLabels view.edges⟩

def observedView {m : Nat} (raw : Edges m) (k : Nat) : Option Description :=
  if resultCheck raw k then some ⟨raw.length,observedSlots raw,edgeLabels (observedEdges raw)⟩ else none

theorem observed_view_agrees {m : Nat} (raw : Edges m) (clean : DeletionFallbackCNF.Clean .directedArc raw) (k : Nat) :
    observedView raw k = (DeletionDiscoveredViews.ports raw clean k).map describe := by
  cases h : DeletionDiscoveredViews.ports raw clean k with
  | none =>
    have absent : ¬ resultCheck raw k = true := by
      intro accepted
      have someView := (result_check_iff raw clean k).mp accepted
      simp [h] at someView
    simp [observedView,absent]
  | some view =>
    have present : (DeletionDiscoveredViews.ports raw clean k).isSome = true := by simp [h]
    have accepted := (result_check_iff raw clean k).mpr present
    have fields := DeletionPortBundles.returned_fields raw clean k view h
    simp [observedView,accepted,describe,fields.1,fields.2]

end NPFormal.DeletionPortReturnedView
