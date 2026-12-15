import SetBasis
import NPFormal.SetDuality
import NPFormal.ExactCover.IndexedExactCover
import NPFormal.GraphSubset.SetPackingBridge

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetMaps
open SetBasis AtlasBasis

variable {n : Nat}

theorem indexed {k : Nat} (f : Fin k → Group n) (test : Group n → Prop) :
    (∀ i, test (f i)) ↔ ∀ a ∈ List.ofFn f, test a := by
  simp [List.mem_ofFn]

theorem stored (xs : List (Group n)) : List.ofFn xs.get = xs := List.ofFn_getElem

def coverRows (p : SetInstance) := List.ofFn p.incidence

def cover (p : SetInstance) : SetInstance :=
  let ys := core .some (coverRows p)
  ⟨ys.length, p.rows, ys.get, p.bound⟩

theorem cover_data (p : SetInstance) : coverRows (cover p) = core .some (coverRows p) :=
  stored _

theorem covered (p : SetInstance) (w : Group p.rows) :
    Covers (cover p) w ↔ Covers p w := by
  let test (a : Group p.rows) := ∃ i, w i = true ∧ a i = true
  apply and_congr_right
  intro _
  apply (indexed (cover p).incidence test).trans
  apply Iff.trans _ (indexed p.incidence test).symm
  rw [show List.ofFn (cover p).incidence = core .some (coverRows p) from cover_data p]
  have ok := attains .some (coverRows p)
  have complete := ok.complete
  rw [active] at complete
  constructor
  · intro h a ha
    obtain ⟨b, hb, ba⟩ := complete a (List.mem_filter.mpr ⟨ha,rfl⟩)
    obtain ⟨i, hw, hi⟩ := h b hb
    exact ⟨i, hw, sub_iff.mp ba i hi⟩
  · intro h a ha
    exact h a (List.mem_filter.mp ((computed (laws .some) _).1 ha)).1

def hitting (p : SetInstance) := transpose (cover (transpose p))

theorem hit (p : SetInstance) (w : Group p.elements) : Hits (hitting p) w ↔ Hits p w :=
  covered (transpose p) w

def exactRows (p : IndexedExactCover.Instance) := List.ofFn fun e r => p.has r e

def exactCover (p : IndexedExactCover.Instance) : IndexedExactCover.Instance :=
  let ys := core .one (exactRows p)
  ⟨ys.length, p.rows, fun i e => ys.get e i⟩

theorem exact_data (p : IndexedExactCover.Instance) :
    exactRows (exactCover p) = core .one (exactRows p) := stored _

theorem unique_hit (p : IndexedExactCover.Instance) (w : Group p.rows) :
    IndexedExactCover.valid (exactCover p) w ↔ IndexedExactCover.valid p w := by
  let test (a : Group p.rows) := width (fun i => a i && w i) = 1
  apply (indexed (fun e i => (exactCover p).has i e) test).trans
  apply Iff.trans _ (indexed (fun e i => p.has i e) test).symm
  change (∀ a ∈ exactRows (exactCover p), test a) ↔ ∀ a ∈ exactRows p, test a
  rw [exact_data]
  have complete := (attains .one (exactRows p)).complete
  rw [active] at complete
  constructor
  · intro h a ha
    obtain ⟨b, hb, ba⟩ := complete a (List.mem_filter.mpr ⟨ha,rfl⟩)
    rw [← (one_iff _ _).mp ba]
    exact h b hb
  · intro h a ha
    exact h a (List.mem_filter.mp ((computed (laws .one) _).1 ha)).1

def packingRows (p : SetPackingBridge.Instance) := List.ofFn fun e r => p.has r e

def packing (p : SetPackingBridge.Instance) : SetPackingBridge.Instance :=
  let ys := core .disjoint (packingRows p)
  ⟨ys.length, p.rows, fun i e => ys.get e i, p.bound⟩

theorem packing_data (p : SetPackingBridge.Instance) :
    packingRows (packing p) = core .disjoint (packingRows p) := stored _

theorem two (a : Group n) (i j : Fin n) (ne : i ≠ j) (hi : a i = true) (hj : a j = true) :
    useful .disjoint a = true := by
  have pair : [i,j].Nodup := by simp [ne]
  have subset : [i,j] ⊆ (List.finRange n).filter a := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [*]
  exact decide_eq_true (pair.length_le_of_subset subset)

theorem overlap_rows (p : SetPackingBridge.Instance) (i j : Fin p.rows) :
    SetPackingBridge.overlap p i j = true ↔ ∃ a ∈ packingRows p, a i = true ∧ a j = true := by
  rw [SetPackingBridge.overlap_iff]
  constructor
  · rintro ⟨e, both⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨e, rfl⟩, both⟩
  · rintro ⟨a, ha, both⟩
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨e, both⟩

/-- Diagonal overlap can change. Packing only tests pairs of distinct indices. -/
theorem conflicts (p : SetPackingBridge.Instance) (i j : Fin p.rows) (ne : i ≠ j) :
    SetPackingBridge.overlap (packing p) i j = true ↔ SetPackingBridge.overlap p i j = true := by
  apply (overlap_rows (packing p) i j).trans
  apply Iff.trans _ (overlap_rows p i j).symm
  rw [packing_data]
  constructor
  · rintro ⟨a, ha, both⟩
    exact ⟨a, (List.mem_filter.mp ((computed (laws .disjoint) _).1 ha)).1, both⟩
  · rintro ⟨a, ha, hi, hj⟩
    have complete := (attains .disjoint (packingRows p)).complete
    rw [active] at complete
    obtain ⟨b, hb, ab⟩ := complete a (List.mem_filter.mpr ⟨ha,two a i j ne hi hj⟩)
    exact ⟨b,hb,sub_iff.mp ab i hi,sub_iff.mp ab j hj⟩

theorem packed (p : SetPackingBridge.Instance) (w : Group p.rows) :
    SetPackingBridge.valid (packing p) w ↔ SetPackingBridge.valid p w := by
  exact ⟨fun h => ⟨h.1, fun i j ne edge => h.2 i j ne ((conflicts p i j ne).mpr edge)⟩,
         fun h => ⟨h.1, fun i j ne edge => h.2 i j ne ((conflicts p i j ne).mp edge)⟩⟩

inductive Mode where
  | coverage | hitSets | exactSets | pack

def destination : Mode → Problem
  | .coverage => coverProblem
  | .hitSets => hittingProblem
  | .exactSets => IndexedExactCover.problem
  | .pack => SetPackingBridge.problem

/-- Interpret the physical incidence matrix in the direction in which
    positions are witness bits. Hitting set uses the opposite orientation. -/
def groups : (m : Mode) → (destination m).Instance → (k : Nat) × List (Group k)
  | .coverage, p => ⟨p.rows, coverRows p⟩
  | .hitSets, p => ⟨p.elements, coverRows (transpose p)⟩
  | .exactSets, p => ⟨p.rows, exactRows p⟩
  | .pack, p => ⟨p.rows, packingRows p⟩

def rule : Mode → Rule
  | .coverage | .hitSets => .some
  | .exactSets => .one
  | .pack => .disjoint

def optimize (m : Mode) : ParsimoniousReduction (destination m) (destination m) :=
  match m with
  | .coverage => ⟨cover, fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (covered p w).symm)⟩
  | .hitSets => ⟨hitting, fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (hit p w).symm)⟩
  | .exactSets => ⟨exactCover, fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (unique_hit p w).symm)⟩
  | .pack => ⟨packing, fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (packed p w).symm)⟩

theorem output (m : Mode) (p : (destination m).Instance) :
    groups m ((optimize m).map p) = ⟨(groups m p).1, core (rule m) (groups m p).2⟩ := by
  cases m with
  | coverage => exact congrArg (Sigma.mk _) (cover_data p)
  | hitSets => exact congrArg (Sigma.mk _) (cover_data (transpose p))
  | exactSets => exact congrArg (Sigma.mk _) (exact_data p)
  | pack => exact congrArg (Sigma.mk _) (packing_data p)

def cost (g : (k : Nat) × List (Group k)) := (g.2.length, (g.2.map width).sum)

theorem minimum (m : Mode) (p : (destination m).Instance) (other : List (Group (groups m p).1))
    (ok : Competes (rule m) (groups m p).2 other) :
    (cost (groups m ((optimize m).map p))).1 ≤ other.length ∧
    (cost (groups m ((optimize m).map p))).2 ≤ (other.map width).sum := by
  rw [output]
  exact size ok

def append {P : Problem} (m : Mode) (f : ParsimoniousReduction P (destination m)) :=
  f.trans (optimize m)

theorem counts {P : Problem} (m : Mode) (f : ParsimoniousReduction P (destination m)) (p : P.Instance)
    (a : Enumeration (Solutions P p))
    (b : Enumeration (Solutions (destination m) ((append m f).map p))) :
    a.values.length = b.values.length := by
  classical
  exact witness_count_eq ((append m f).witnesses p) a b

end NPFormal.SetMaps
