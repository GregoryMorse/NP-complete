import DeletionPortEvents
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortBundles
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout vertexName arcName base proposedFan connector)
open DeletionPortScanConditions (PortShape widths_reciprocal)
open DeletionAsymmetricPorts (costs width)
open DeletionPortEvents (Key observedWidth observed_positive width_agrees)
open DeletionSignedCNF (CoverView)

def reciprocal {m : Nat} (raw : Edges m) : Prop :=
  ∀ i j, 0 < observedWidth raw i j → 0 < observedWidth raw j i

theorem reciprocal_of_guard {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (k : Nat) (admitted : DeletionPortRecognition.widths raw k) : reciprocal raw := by
  intro i j forward
  by_cases same : i = j
  · subst j
    exact forward
  · apply (observed_positive raw valid simple j i).mpr
    exact widths_reciprocal raw k admitted i j same ((observed_positive raw valid simple i j).mp forward)

def observedEdges {m : Nat} (raw : Edges m) : Edges (pairs raw).length :=
  let indices := List.finRange (pairs raw).length
  let seen := observedWidth raw
  (indices.flatMap (fun i => indices.map (fun j => (i,j)))).filter
    (fun (i,j) => decide (i < j) && decide (0 < seen i j))

theorem observed_edges_eq {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (twoWay : reciprocal raw) : observedEdges raw = base raw := by
  unfold observedEdges base
  apply congrArg (fun test => ((List.finRange (pairs raw).length).flatMap fun i =>
    (List.finRange (pairs raw).length).map fun j => (i,j)).filter test)
  funext e
  rcases e with ⟨i,j⟩
  have equivalent : (decide (i < j) && decide (0 < observedWidth raw i j)) = true ↔
      (decide (i < j) && (connector raw i j || connector raw j i)) = true := by
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    rw [← observed_positive raw valid simple i j,← observed_positive raw valid simple j i]
    exact ⟨fun ⟨ordered,forward⟩ => ⟨ordered,Or.inl forward⟩,
      fun ⟨ordered,found⟩ => ⟨ordered,found.elim id (twoWay j i)⟩⟩
  cases l : (decide (i < j) && decide (0 < observedWidth raw i j)) <;>
    cases r : (decide (i < j) && (connector raw i j || connector raw j i)) <;>
    simp [l,r] at equivalent ⊢

def observedMin {m : Nat} (raw : Edges m) : Key raw → Nat :=
  let seen := observedWidth raw
  fun e => min (seen e.1 e.2) (seen e.2 e.1)

def observedBundles {m : Nat} (raw : Edges m) : List (Key raw × Nat) :=
  let score := observedMin raw
  (observedEdges raw).map (fun e => (e,score e))

theorem row_width {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (i : Fin (base raw).length) :
    observedMin raw ((base raw).get i) = (costs (layout raw)).width i := by
  have forward : observedWidth raw ((base raw).get i).1 ((base raw).get i).2 = width (layout raw) (i,false) :=
    width_agrees raw valid simple (i,false)
  have backward : observedWidth raw ((base raw).get i).2 ((base raw).get i).1 = width (layout raw) (i,true) :=
    width_agrees raw valid simple (i,true)
  change min (observedWidth raw ((base raw).get i).1 ((base raw).get i).2)
    (observedWidth raw ((base raw).get i).2 ((base raw).get i).1) = min (width (layout raw) (i,false)) (width (layout raw) (i,true))
  rw [forward,backward]

private theorem all_slots {A : Type} (xs : List A) : (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intro j _ _
    simp

theorem observed_bundles_eq {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (twoWay : reciprocal raw) : observedBundles raw =
      (List.finRange (base raw).length).map (fun i => ((base raw).get i,(costs (layout raw)).width i)) := by
  unfold observedBundles
  rw [observed_edges_eq raw valid simple twoWay]
  calc
    (base raw).map (fun e => (e,observedMin raw e)) =
        (List.finRange (base raw).length).map (fun i => ((base raw).get i,observedMin raw ((base raw).get i))) := by
      rw [← show ((fun e => (e,observedMin raw e)) ∘ (base raw).get) =
        (fun i => ((base raw).get i,observedMin raw ((base raw).get i))) from rfl,← List.map_map,all_slots]
    _ = _ := by
      apply List.map_congr_left
      intro i _
      change ((base raw).get i,observedMin raw ((base raw).get i)) = ((base raw).get i,(costs (layout raw)).width i)
      rw [row_width raw valid simple i]

def countedFan {m : Nat} (raw : Edges m) : DeletionFan.Fan (pairs raw).length :=
  let score := observedMin raw
  { costs (layout raw) with width := fun i => score ((base raw).get i) }

theorem counted_fan_eq {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) : countedFan raw = costs (layout raw) := by
  have tally : (fun i => observedMin raw ((base raw).get i)) = (costs (layout raw)).width :=
    funext (row_width raw valid simple)
  let substitute : (Fin (base raw).length → Nat) → DeletionFan.Fan (pairs raw).length :=
    fun widths => { costs (layout raw) with width := widths }
  exact congrArg substitute tally

theorem guard_agrees {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (k : Nat) : DeletionBitmapCoverGuard.check (countedFan raw) k =
      DeletionBitmapCoverGuard.check (costs (layout raw)) k := by
  rw [counted_fan_eq raw valid simple]

def observedSlots {m : Nat} (raw : Edges m) : List Nat := (pairs raw).map (fun e => raw.idxOf e)

theorem observed_slots_eq {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live) :
    observedSlots raw = (List.finRange (pairs raw).length).map (fun i => (arcName raw live (.internal i)).val) := by
  calc
    observedSlots raw = (((List.finRange (pairs raw).length).map (pairs raw).get).map (fun e => raw.idxOf e)) := by
      rw [all_slots] <;> rfl
    _ = _ := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact (DeletionPortRecognition.arc_name_found raw live valid (.internal i)).symm

def viewSlots {W : Type} {s k : Nat} (view : CoverView W s k) : List Nat :=
  (List.finRange view.order).map (fun i => (view.core i).val)

def edgeLabels {n : Nat} (edges : Edges n) : List (Nat × Nat) := edges.map (fun (a,b) => (a.val,b.val))

theorem returned_fields {m : Nat} (raw : Edges m) (clean : DeletionFallbackCNF.Clean .directedArc raw) (k : Nat)
    (view : CoverView (DeletionCycleAttach.Source .directedArc raw k) raw.length k)
    (found : DeletionDiscoveredViews.ports raw clean k = some view) :
    viewSlots view = observedSlots raw ∧ edgeLabels view.edges = edgeLabels (observedEdges raw) := by
  have present : (DeletionDiscoveredViews.ports raw clean k).isSome = true := by simp [found]
  obtain ⟨live,_,_,_,shape,admitted⟩ := (DeletionPortRecognition.recognizes_iff raw clean k).mp present
  have agrees := observed_edges_eq raw shape clean.simple (reciprocal_of_guard raw shape clean.simple k admitted)
  have checked := (DeletionDiscoveredViews.ports_recognizes raw clean k).mp present
  simp only [DeletionDiscoveredViews.ports,dite_eq_left checked] at found
  have same := Option.some.inj found
  subst view
  exact ⟨(observed_slots_eq raw shape).symm,congrArg edgeLabels agrees.symm⟩

end NPFormal.DeletionPortBundles
