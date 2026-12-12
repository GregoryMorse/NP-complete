import DeletionConstantCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCoverSlots
open TightCoverBudget DeletionCliqueBudget

def selected {n s : Nat} (core : Fin n → Fin s) (w : Fin n → Bool) : List (Fin s) :=
  ((List.finRange n).filter w).map core

def restore {n s : Nat} (core : Fin n → Fin s) (w : Fin n → Bool) (i : Fin s) : Bool :=
  decide (i ∈ selected core w)

theorem selected_mem {n s : Nat} (core : Fin n → Fin s) (w : Fin n → Bool) (i : Fin s) :
    i ∈ selected core w ↔ ∃ j, core j = i ∧ w j = true := by
  constructor
  · intro member
    obtain ⟨j, inFilter, image⟩ := List.mem_map.mp member
    exact ⟨j, image, (List.mem_filter.mp inFilter).2⟩
  · rintro ⟨j, image, live⟩
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, live⟩, image⟩

theorem restore_at {n s : Nat} (core : Fin n → Fin s) (injective : Function.Injective core)
    (w : Fin n → Bool) (i : Fin n) : restore core w (core i) = w i := by
  have hit : restore core w (core i) = true ↔ w i = true := by
    rw [restore, decide_eq_true_eq, selected_mem]
    exact ⟨fun ⟨j, e, live⟩ => (injective e) ▸ live, fun live => ⟨i, rfl, live⟩⟩
  cases a : restore core w (core i) <;> cases b : w i <;> simp_all

theorem selected_nodup {n s : Nat} (core : Fin n → Fin s) (injective : Function.Injective core)
    (w : Fin n → Bool) : (selected core w).Nodup :=
  ((List.nodup_finRange n).filter _).map _ (fun _ _ unequal same => unequal (injective same))

theorem restore_count {n s : Nat} (core : Fin n → Fin s) (injective : Function.Injective core)
    (w : Fin n → Bool) : selectedCount (restore core w) = selectedCount w := by
  let actual := (List.finRange s).filter (restore core w)
  have member : ∀ i, i ∈ actual ↔ i ∈ selected core w := by
    intro i
    simp [actual, restore]
  have unique : actual.Nodup := (List.nodup_finRange s).filter _
  have left := unique.length_le_of_subset (fun i h => (member i).mp h)
  have right := (selected_nodup core injective w).length_le_of_subset
    (fun i h => (member i).mpr h)
  change actual.length ≤ (selected core w).length at left
  change (selected core w).length ≤ actual.length at right
  simpa [actual, selected, selectedCount] using Nat.le_antisymm left right

theorem restore_saturated {n s : Nat} (core : Fin n → Fin s) (injective : Function.Injective core)
    (w : Fin s → Bool) (saturated : selectedCount (w ∘ core) = selectedCount w) :
    restore core (w ∘ core) = w := by
  let kept := selected core (w ∘ core)
  let all := (List.finRange s).filter w
  have subset : kept ⊆ all := by
    intro i mem
    obtain ⟨j, rfl, live⟩ := (selected_mem core (w ∘ core) i).mp mem
    exact List.mem_filter.mpr ⟨List.mem_finRange _, live⟩
  have full : ∀ i, w i = true → i ∈ kept := by
    intro i live
    by_cases present : i ∈ kept
    · exact present
    exfalso
    have nd : (i :: kept).Nodup :=
      List.nodup_cons.mpr ⟨present, selected_nodup core injective (w ∘ core)⟩
    have allIn : i :: kept ⊆ all := by
      intro j member
      rcases List.mem_cons.mp member with rfl | other
      · exact List.mem_filter.mpr ⟨List.mem_finRange _, live⟩
      · exact subset other
    have tooMany := nd.length_le_of_subset allIn
    have count : kept.length = selectedCount w := by
      simpa [kept, selected, selectedCount] using saturated
    have total : all.length = selectedCount w := rfl
    simp only [List.length_cons, count, total] at tooMany
    omega
  funext i
  have hit : restore core (w ∘ core) i = true ↔ w i = true := by
    rw [restore, decide_eq_true_eq]
    exact ⟨fun member => (List.mem_filter.mp (subset member)).2, full i⟩
  cases a : restore core (w ∘ core) i <;> cases b : w i <;> simp_all

abbrev Raw {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) (k : Nat) :=
  {w : Fin s → Bool // covers edges (w ∘ core) ∧ selectedCount w ≤ k}

/-- Every tight core mask consumes the full budget. Extra selected slots
    are impossible, so restoring them to false preserves ordinary counts. -/
def tight {n s q : Nat} (edges : Edges n) (core : Fin n → Fin s)
    (injective : Function.Injective core) (owner : Fin n → Fin q) (complete : cliques edges owner) :
    WitnessEquiv (Raw edges core (n-q))
      {w : Fin n → Bool // covers edges w ∧ selectedCount w = n-q} :=
  let atFloor := fun w : Raw edges core (n-q) =>
    Nat.le_antisymm (Nat.le_trans (DeletionConstantCNF.core_count_le core injective w.val) w.property.2)
      (cover_floor edges owner complete (w.val ∘ core) w.property.1)
  let restored (w : Fin n → Bool) : restore core w ∘ core = w :=
    funext (restore_at core injective w)
  ⟨fun w => ⟨w.val ∘ core, w.property.1, atFloor w⟩,
   fun w => ⟨restore core w.val, Eq.mpr (congrArg (covers edges) (restored w.val)) w.property.1,
     Nat.le_of_eq ((restore_count core injective w.val).trans w.property.2)⟩,
   fun w => Subtype.ext (restore_saturated core injective w.val
     (Nat.le_antisymm (DeletionConstantCNF.core_count_le core injective w.val)
       (by rw [atFloor w]; exact w.property.2))),
   fun w => Subtype.ext (restored w.val)⟩

end NPFormal.DeletionCoverSlots
