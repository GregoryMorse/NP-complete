import DeletionBitmapProtection
import DeletionCoverGuard
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBitmapCoverGuard
open DeletionFan (Fan edge)
open DeletionGreedyCliques (edgeBool owner)
open DeletionBitmapProtection (containingWord protectedCheck)

def edgeLabels {n : Nat} (p : Fan n) : List (Fin p.edges.length) :=
  List.finRange p.edges.length

def widths {n : Nat} (p : Fan n) : List Nat := (edgeLabels p).map p.width

theorem widths_nonempty {n : Nat} (p : Fan n) (nonempty : p.edges ≠ []) : widths p ≠ [] := by
  intro empty
  have size := congrArg List.length empty
  simp only [widths, edgeLabels, List.length_map, List.length_finRange, List.length_nil] at size
  exact nonempty (List.length_eq_zero_iff.mp size)

theorem minimum_spec {n : Nat} (p : Fan n) (nonempty : widths p ≠ []) :
    (∃ i, p.width i = (widths p).min nonempty) ∧
      ∀ i, (widths p).min nonempty ≤ p.width i := by
  have minimum := List.min?_eq_some_iff.mp (List.min?_eq_some_min nonempty)
  constructor
  · obtain ⟨i, _, equal⟩ := List.mem_map.mp minimum.1
    exact ⟨i, equal⟩
  · intro i
    exact minimum.2 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem minimum_bound {n : Nat} (p : Fan n) (nonempty : widths p ≠ []) (limit : Nat) :
    (edgeLabels p).all (fun i => decide (limit ≤ p.width i)) =
      decide (limit ≤ (widths p).min nonempty) := by
  obtain ⟨⟨index, attained⟩, minimal⟩ := minimum_spec p nonempty
  by_cases enough : limit ≤ (widths p).min nonempty
  · have all : (edgeLabels p).all (fun i => decide (limit ≤ p.width i)) = true :=
      List.all_eq_true.mpr (fun i _ => decide_eq_true (Nat.le_trans enough (minimal i)))
    simp [all, enough]
  · have notAll : ¬ (edgeLabels p).all (fun i => decide (limit ≤ p.width i)) = true := by
      intro checked
      have here := of_decide_eq_true (List.all_eq_true.mp checked index (List.mem_finRange index))
      exact enough (attained ▸ here)
    simp [Bool.eq_false_iff.mpr notAll, enough]

def edgeCheck {n : Nat} (p : Fan n) (i : Fin p.edges.length) : Bool :=
  let e := edge p i
  if p.width i ≤ 1 ∧ containingWord p.edges e.1 = containingWord p.edges e.2 then
    protectedCheck p.edges e
  else true

theorem protection_agrees {n : Nat} (p : Fan n) (e : Fin n × Fin n) :
    protectedCheck p.edges e = DeletionCliqueAdapters.guardCheck p (owner p.edges) e := by
  have same := (DeletionBitmapProtection.protected_check_iff p.edges e).trans
    (DeletionCliqueAdapters.guard_check_iff p (owner p.edges) e).symm
  cases a : protectedCheck p.edges e <;>
    cases b : DeletionCliqueAdapters.guardCheck p (owner p.edges) e <;> simp_all

theorem edge_agrees {n : Nat} (p : Fan n) (i : Fin p.edges.length) (positive : 1 ≤ p.width i) :
    edgeCheck p i = DeletionCliqueAdapters.edgeCheck p (owner p.edges) i := by
  let e := edge p i
  have needed :
      (p.width i ≤ 1 ∧ containingWord p.edges e.1 = containingWord p.edges e.2) ↔
      (p.width i = 1 ∧ owner p.edges e.1 = owner p.edges e.2) :=
    and_congr ⟨fun h => by omega, fun h => by omega⟩
      (DeletionBitmapProtection.same_block p.edges e.1 e.2)
  by_cases weak : p.width i ≤ 1 ∧ containingWord p.edges e.1 = containingWord p.edges e.2
  · have original := needed.mp weak
    simpa [edgeCheck, DeletionCliqueAdapters.edgeCheck, e, weak, original] using protection_agrees p e
  · have original : ¬ (p.width i = 1 ∧ owner p.edges e.1 = owner p.edges e.2) :=
      fun active => weak (needed.mpr active)
    simp [edgeCheck, DeletionCliqueAdapters.edgeCheck, e, weak, original]

def checkFloor (lower width budget : Nat) (onTie : Unit → Bool) : Bool :=
  if lower < budget then false
  else if budget < lower ∨ 1 < width then true
  else onTie ()

theorem floor_agrees (lower width budget : Nat) (onTie : Unit → Bool)
    (wide : 1 < width → onTie () = true) :
    checkFloor lower width budget onTie =
      (decide (budget < lower) || (decide (budget = lower) && onTie ())) := by
  by_cases high : lower < budget
  · have notLow : ¬ budget < lower := by omega
    have notEqual : budget ≠ lower := by omega
    simp [checkFloor, high, notLow, notEqual]
  · by_cases low : budget < lower
    · simp [checkFloor, high, low]
    · have tied : budget = lower := by omega
      by_cases multiple : 1 < width
      · simp [checkFloor, high, low, tied, multiple, wide multiple]
      · simp [checkFloor, high, low, tied, multiple]

/-- The width checks precede partitioning. The raw parsers exclude an empty base. -/
def check {n : Nat} (p : Fan n) (budget : Nat) : Bool :=
  match (widths p).min? with
  | none => false
  | some width =>
    if width = 0 then false
    else if budget < width then true
    else
      let blocks := DeletionBitmapCliques.partition p.edges
      let rows := DeletionBitmapCliques.rowWord (edgeBool p.edges)
      if DeletionBitmapCheck.checkFrom rows 0 blocks then
        checkFloor (n-blocks.length) width budget (fun _ => (edgeLabels p).all (edgeCheck p))
      else false

theorem check_agrees {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ []) :
    check p budget = DeletionCoverGuard.check p budget (some (owner p.edges)) := by
  let live := widths_nonempty p nonempty
  let width := (widths p).min live
  have minimum : (widths p).min? = some width := List.min?_eq_some_min live
  have positive : (edgeLabels p).all (fun i => decide (1 ≤ p.width i)) = decide (1 ≤ width) :=
    minimum_bound p live 1
  have expensive : (edgeLabels p).all (fun i => decide (budget < p.width i)) = decide (budget < width) :=
    minimum_bound p live (budget+1)
  simp only [edgeLabels] at positive expensive
  have checked := DeletionBitmapCheck.partition_valid p.edges
  have length : (DeletionBitmapCliques.partition p.edges).length =
      (DeletionGreedyCliques.partition p.edges).length := by
    rw [DeletionBitmapCliques.partition_agrees, List.length_map]
  have fits := DeletionGreedyCliques.partition_fits p.edges
  have cliques := (DeletionCoverGuard.clique_check_iff p (owner p.edges)).mpr
    (DeletionGreedyCliques.owner_cliques p.edges)
  by_cases absent : width = 0
  · simp [check, minimum, DeletionCoverGuard.check, positive, absent]
  · have liveWidth : 1 ≤ width := by omega
    by_cases extra : budget < width
    · simp [check, minimum, DeletionCoverGuard.check, positive, expensive, absent, liveWidth, extra]
    · have minimal := (minimum_spec p live).2
      have agrees : (edgeLabels p).all (edgeCheck p) =
          (edgeLabels p).all (DeletionCliqueAdapters.edgeCheck p (owner p.edges)) :=
        congrArg (List.all (edgeLabels p))
          (funext fun i => edge_agrees p i (Nat.le_trans liveWidth (minimal i)))
      have allWide : 1 < width → (edgeLabels p).all (edgeCheck p) = true := by
        intro atLeastTwo
        apply List.all_eq_true.mpr
        intro i _
        have above := Nat.lt_of_lt_of_le atLeastTwo (minimal i)
        simp [edgeCheck, Nat.not_le.mpr above]
      have floor := floor_agrees (n-(DeletionGreedyCliques.partition p.edges).length)
        width budget (fun _ => (edgeLabels p).all (edgeCheck p)) allWide
      rw [agrees] at floor
      simp only [edgeLabels] at agrees floor
      simp [check, minimum, DeletionCoverGuard.check, edgeLabels, positive, expensive, absent,
        liveWidth, extra, checked, length, fits, cliques, floor, agrees]

theorem certifies {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : check p budget = true) : DeletionCoverGuard.Guard p budget := by
  apply DeletionCoverGuard.check_sound p budget (some (owner p.edges))
  rwa [← check_agrees p budget nonempty]

end NPFormal.DeletionBitmapCoverGuard
