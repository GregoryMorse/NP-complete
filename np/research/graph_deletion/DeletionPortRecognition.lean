import DeletionPortSeeds
import DeletionCoverWidthMinimum
import DeletionDiscoveredViews
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortRecognition
open TightCoverBudget (Edges)
open DeletionPortParser (pairs base layout vertexName arcName checkWithArcs checked)
open DeletionAsymmetricPorts (Layout Vertex Arc costs)
open DeletionFiniteLabels (Certified)

theorem detour_iff {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) (v : Fin m) :
    v ∈ DeletionPortParser.detoursAt raw i j ↔
      DeletionPortParser.used (pairs raw) v = false ∧
      (((pairs raw).get i).2,v) ∈ raw ∧ (v,((pairs raw).get j).1) ∈ raw := by
  simp [DeletionPortParser.detoursAt,List.mem_filter]

private theorem detours_live {A : Type} (xs : List A) : (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
  cases xs with
  | nil => simp
  | cons x tail => exact ⟨fun _ => ⟨x, List.mem_cons_self⟩,fun _ => rfl⟩

theorem connector_iff {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) :
    DeletionPortParser.connector raw i j = true ↔
      (((pairs raw).get i).2,((pairs raw).get j).1) ∈ raw ∨
      ∃ v, DeletionPortParser.used (pairs raw) v = false ∧
        (((pairs raw).get i).2,v) ∈ raw ∧ (v,((pairs raw).get j).1) ∈ raw := by
  simp only [DeletionPortParser.connector,DeletionPortParser.direct,Bool.or_eq_true,decide_eq_true_eq,
    detours_live,detour_iff]

theorem base_iff {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) :
    (i,j) ∈ base raw ↔ i < j ∧
      (DeletionPortParser.connector raw i j = true ∨ DeletionPortParser.connector raw j i = true) := by
  have pair : (i,j) ∈ (List.finRange (pairs raw).length).flatMap
      (fun a => (List.finRange (pairs raw).length).map (fun b => (a,b))) :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  simp [base,pair,List.mem_filter]

theorem check_labels_iff {A : Type} {n : Nat} (xs : List A) (name : A → Fin n) :
    DeletionFiniteLabels.check xs name = true ↔ Certified xs name := by
  refine ⟨DeletionFiniteLabels.check_sound xs name, ?_⟩
  intro valid
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true valid.distinct,
    List.all_eq_true.mpr (fun j _ => decide_eq_true (valid.complete j))⟩

theorem check_shape_iff {n m : Nat} {p : DeletionFan.Fan n} (l : Layout p) (raw : Edges m)
    (v : Vertex l → Fin m) (a : Arc l → Fin raw.length) :
    DeletionPortRaw.checkShape l raw v a = true ↔ DeletionPortRaw.Shape l raw v a := by
  refine ⟨DeletionPortRaw.checked_shape l raw v a, ?_⟩
  intro valid
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨(check_labels_iff _ _).mpr valid.vertexLabels,(check_labels_iff _ _).mpr valid.arcLabels⟩,
    List.all_eq_true.mpr (fun e _ => decide_eq_true (valid.endpoint e))⟩

theorem arc_name_found {m : Nat} (raw : Edges m) (live : 0 < raw.length)
    (shape : DeletionPortRaw.Shape (layout raw) raw (vertexName raw) (arcName raw live))
    (a : Arc (layout raw)) :
    (arcName raw live a).val = raw.idxOf
      (vertexName raw (DeletionAsymmetricPorts.start a),vertexName raw (DeletionAsymmetricPorts.finish a)) := by
  have present : (vertexName raw (DeletionAsymmetricPorts.start a),
      vertexName raw (DeletionAsymmetricPorts.finish a)) ∈ raw :=
    shape.endpoint a ▸ List.get_mem raw (arcName raw live a)
  have fits := List.idxOf_lt_length_of_mem present
  simp [arcName,fits]

def widths {m : Nat} (raw : Edges m) (k : Nat) : Prop :=
  let p := costs (layout raw)
  ∀ i, DeletionCoverWidthMinimum.leastWidth p k i ≤ p.width i

theorem guard_iff {m : Nat} (raw : Edges m) (k : Nat) (nonempty : base raw ≠ []) :
    DeletionCoverGuard.check (costs (layout raw)) k
      (some (DeletionDiscoveredViews.cliqueView (base raw)).owner) = true ↔ widths raw k := by
  change DeletionCoverGuard.check (costs (layout raw)) k
    (some (DeletionGreedyCliques.owner (costs (layout raw)).edges)) = true ↔ _
  rw [← DeletionBitmapCoverGuard.check_agrees (costs (layout raw)) k nonempty]
  exact DeletionCoverWidthMinimum.least_widths (costs (layout raw)) k nonempty

def conditions {m : Nat} (raw : Edges m) (k : Nat) (live : 0 < raw.length) : Prop :=
  1 ≤ k ∧ 0 < (pairs raw).length ∧ 0 < (base raw).length ∧
    DeletionPortRaw.Shape (layout raw) raw (vertexName raw) (arcName raw live) ∧ widths raw k

theorem check_live_iff {m : Nat} (raw : Edges m) (k : Nat) (live : 0 < raw.length) :
    checkWithArcs raw live k (some (DeletionDiscoveredViews.cliqueView (base raw)).owner) = true ↔
      conditions raw k live := by
  simp only [checkWithArcs,DeletionProductionViews.portCheck,Bool.and_eq_true,decide_eq_true_eq,
    and_assoc,check_shape_iff,conditions]
  constructor
  · rintro ⟨positive,pairLive,baseLive,shape,guard⟩
    have nonempty : base raw ≠ [] := fun empty => by simp [empty] at baseLive
    exact ⟨positive,pairLive,baseLive,shape,(guard_iff raw k nonempty).mp guard⟩
  · rintro ⟨positive,pairLive,baseLive,shape,width⟩
    have nonempty : base raw ≠ [] := fun empty => by simp [empty] at baseLive
    exact ⟨positive,pairLive,baseLive,shape,(guard_iff raw k nonempty).mpr width⟩

theorem checked_iff {m : Nat} (raw : Edges m) (k : Nat) :
    checked raw k (some (DeletionDiscoveredViews.cliqueView (base raw)).owner) = true ↔
      ∃ live, conditions raw k live := by
  by_cases live : 0 < raw.length
  · rw [checked, dite_eq_left live, check_live_iff]
    exact ⟨fun h => ⟨live,h⟩,fun ⟨_,h⟩ => h⟩
  · simp [checked, live]

/-- Completeness for the candidate computed by the parser, including rejection
    when that candidate fails the shape or least-width requirements. -/
theorem recognizes_iff {m : Nat} (raw : Edges m) (clean : DeletionFallbackCNF.Clean .directedArc raw) (k : Nat) :
    (DeletionDiscoveredViews.ports raw clean k).isSome = true ↔ ∃ live, conditions raw k live :=
  (DeletionDiscoveredViews.ports_recognizes raw clean k).trans (checked_iff raw k)

end NPFormal.DeletionPortRecognition
