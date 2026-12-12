import DeletionBitmapCoverGuard
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionCoverWidthMinimum
open TightCoverBudget (Edges)
open DeletionFan (Fan edge)
open DeletionGreedyCliques (owner)
open DeletionBitmapCoverGuard (edgeLabels)

def lower {n : Nat} (edges : Edges n) : Nat :=
  n - (DeletionGreedyCliques.partition edges).length

def needsTwo {n : Nat} (p : Fan n) (i : Fin p.edges.length) : Prop :=
  let e := edge p i
  owner p.edges e.1 = owner p.edges e.2 ∧
    DeletionCliqueAdapters.guardCheck p (owner p.edges) e = false

instance {n : Nat} (p : Fan n) (i : Fin p.edges.length) : Decidable (needsTwo p i) := by
  unfold needsTwo
  infer_instance

/-- Least widths for the fixed base and its first-fit partition, among
    layouts admitted by the cover guard at this budget. -/
def leastWidth {n : Nat} (p : Fan n) (budget : Nat) (i : Fin p.edges.length) : Nat :=
  if lower p.edges < budget then budget+1
  else if budget = lower p.edges ∧ 0 < budget ∧ needsTwo p i then 2
  else 1

theorem edge_width {n : Nat} (p : Fan n) (i : Fin p.edges.length) (positive : 1 ≤ p.width i) :
    DeletionCliqueAdapters.edgeCheck p (owner p.edges) i = true ↔
      (if needsTwo p i then 2 else 1) ≤ p.width i := by
  let e := edge p i
  by_cases together : owner p.edges e.1 = owner p.edges e.2
  · cases protect : DeletionCliqueAdapters.guardCheck p (owner p.edges) e
    · have failed : needsTwo p i := ⟨together, protect⟩
      by_cases single : p.width i = 1
      · simp [DeletionCliqueAdapters.edgeCheck, e, together, single, protect, failed]
      · have wide : 2 ≤ p.width i := by omega
        simp [DeletionCliqueAdapters.edgeCheck, e, together, single, failed, wide]
    · have fine : ¬ needsTwo p i := fun need => by
        have rejected := need.2
        change DeletionCliqueAdapters.guardCheck p (owner p.edges) e = false at rejected
        simp [protect] at rejected
      by_cases single : p.width i = 1 <;>
        simp [DeletionCliqueAdapters.edgeCheck, e, together, single, protect, fine, positive]
  · have separate : ¬ needsTwo p i := fun need => together need.1
    simp [DeletionCliqueAdapters.edgeCheck, e, together, separate, positive]

theorem conditions {n : Nat} (p : Fan n) (budget : Nat) :
    DeletionCoverGuard.check p budget (some (owner p.edges)) = true ↔
      (∀ i, 1 ≤ p.width i) ∧
      ((∀ i, budget < p.width i) ∨ budget < lower p.edges ∨
        (budget = lower p.edges ∧ ∀ i, DeletionCliqueAdapters.edgeCheck p (owner p.edges) i = true)) := by
  have fits := DeletionGreedyCliques.partition_fits p.edges
  have cliques := (DeletionCoverGuard.clique_check_iff p (owner p.edges)).mpr
    (DeletionGreedyCliques.owner_cliques p.edges)
  simp [DeletionCoverGuard.check, lower, fits, cliques, List.all_eq_true, Bool.or_eq_true]

theorem least_widths {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ []) :
    DeletionBitmapCoverGuard.check p budget = true ↔ ∀ i, leastWidth p budget i ≤ p.width i := by
  rw [DeletionBitmapCoverGuard.check_agrees p budget nonempty, conditions]
  let minimum := lower p.edges
  by_cases above : minimum < budget
  · have notLow : ¬ budget < minimum := by omega
    have notTie : budget ≠ minimum := by omega
    simp only [leastWidth, show lower p.edges = minimum from rfl, above, ite_true,
      notLow, notTie, false_and, or_false]
    exact ⟨fun yes i => Nat.succ_le_of_lt (yes.2 i),
      fun yes => ⟨fun i => by have w := yes i; omega, fun i => Nat.lt_of_succ_le (yes i)⟩⟩
  · by_cases below : budget < minimum
    · have notTie : budget ≠ minimum := by omega
      simp [leastWidth, show lower p.edges = minimum from rfl, above, below, notTie]
    · have tied : budget = minimum := by omega
      by_cases zero : budget = 0
      · have simplified : ∀ i, leastWidth p budget i = 1 := fun i =>
          by simp [leastWidth, show lower p.edges = minimum from rfl, above, zero]
        constructor
        · intro accepted i
          simpa only [simplified i] using accepted.1 i
        · intro positive
          have base : ∀ i, 1 ≤ p.width i := fun i => by simpa only [simplified i] using positive i
          refine ⟨base, Or.inl (fun i => ?_)⟩
          have width := base i
          omega
      · have live : 0 < budget := by omega
        have liveFloor : 0 < minimum := by omega
        have simplified (i : Fin p.edges.length) :
            leastWidth p budget i = (if needsTwo p i then 2 else 1) := by
          simp [leastWidth, show lower p.edges = minimum from rfl, above, tied, liveFloor]
        constructor
        · rintro ⟨positive, costly | early | ⟨_, checked⟩⟩ i
          · have width := costly i
            rw [simplified i]
            split <;> omega
          · exact (below early).elim
          · rw [simplified i]
            exact (edge_width p i (positive i)).mp (checked i)
        · intro widths
          have pos (i : Fin p.edges.length) : 1 ≤ p.width i := by
            have bound := widths i
            rw [simplified i] at bound
            split at bound <;> omega
          refine ⟨pos, Or.inr (Or.inr ⟨tied, fun i => (edge_width p i (pos i)).mpr ?_⟩)⟩
          simpa only [simplified i] using widths i

def cheapest {n : Nat} (p : Fan n) (budget : Nat) : Fan n where
  edges := p.edges
  width := leastWidth p budget
  loopless := p.loopless

theorem cheapest_passes {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ []) :
    DeletionBitmapCoverGuard.check (cheapest p budget) budget = true := by
  have live : (cheapest p budget).edges ≠ [] := nonempty
  apply (least_widths (cheapest p budget) budget live).mpr
  intro i
  exact Nat.le_refl _

theorem minimum_copies {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check p budget = true) :
    ((edgeLabels p).map (leastWidth p budget)).sum ≤ ((edgeLabels p).map p.width).sum := by
  have each := (least_widths p budget nonempty).mp accepted
  induction edgeLabels p with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each i) ih

theorem emitted_minimum {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check p budget = true) :
    (DeletionFan.emittedVertices (cheapest p budget)).length ≤ (DeletionFan.emittedVertices p).length ∧
      (DeletionFan.emittedEdges (cheapest p budget)).length ≤ (DeletionFan.emittedEdges p).length := by
  have copies : ((edgeLabels (cheapest p budget)).map (cheapest p budget).width).sum ≤
      ((edgeLabels p).map p.width).sum := minimum_copies p budget nonempty accepted
  have chosen := DeletionFan.emitted_sizes (cheapest p budget)
  have original := DeletionFan.emitted_sizes p
  constructor
  · rw [chosen.1, original.1]
    exact Nat.add_le_add_left copies n
  · rw [chosen.2, original.2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 copies) p.edges.length

theorem cheapest_exact {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ [])
    (mode : DeletionFan.Mode) (w : DeletionFan.Vertex (cheapest p budget) → Bool) :
    DeletionFan.accepts (cheapest p budget) mode budget w ↔
      TightCoverBudget.covers p.edges (DeletionFan.coreMask w) ∧
        TightCoverBudget.selectedCount (DeletionFan.coreMask w) + (DeletionFan.deletedAux _ w).length ≤ budget :=
  DeletionCoverGuard.fan_accepted_iff (cheapest p budget) budget
    (DeletionBitmapCoverGuard.certifies (cheapest p budget) budget nonempty
      (cheapest_passes p budget nonempty)) mode w

end NPFormal.DeletionCoverWidthMinimum
