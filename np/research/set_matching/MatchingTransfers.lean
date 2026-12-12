import MatchingBinaryMinimum
import NPFormal.GraphSubset.SetPackingBridge
import NPFormal.UnsignedFields
import NPFormal.SignedWidths
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingTransfers
open MatchingPorts

def x3cToCover : ParsimoniousReduction UniformThreeCover.problem IndexedExactCover.problem :=
  UniformThreeCover.exactCover.trans SparseCover.inflate

abbrev packing (p : Threshold) : SetPackingBridge.Instance :=
  ⟨p.layout.x+p.layout.y+p.layout.z,p.layout.rows.length,
    fun i a => (offsetRow (p.layout.rows.get i)).contains a,p.bound⟩

theorem packing_overlap (p : Threshold) (i j : Fin p.layout.rows.length) :
    SetPackingBridge.overlap (packing p) i j = true ↔ ∃ a,p.layout.position a i = p.layout.position a j := by
  rw [SetPackingBridge.overlap_iff]
  constructor
  · rintro ⟨labelId,first,second⟩
    obtain ⟨a,pos,rfl⟩ := label_surjective labelId
    have same (k : Fin p.layout.rows.length) (h : (packing p).has k (label _ _ _ a pos)=true) :
        p.layout.position a k = pos := by
      apply (has_coordinate _ a pos).mp
      exact List.contains_iff_mem.mp h
    exact ⟨a,(same i first).trans (same j second).symm⟩
  · rintro ⟨a,same⟩
    refine ⟨label _ _ _ a (p.layout.position a j),?_,?_⟩
    · exact List.contains_iff_mem.mpr ((has_coordinate _ _ _).mpr same)
    · exact List.contains_iff_mem.mpr ((has_coordinate _ _ _).mpr rfl)

theorem packing_valid (p : Threshold) (w : Fin p.layout.rows.length → Bool) :
    thresholdValid p w ↔ SetPackingBridge.valid (packing p) w := by
  constructor
  · rintro ⟨bound,distinct⟩
    refine ⟨bound,?_⟩
    rintro i j different overlap ⟨wi,wj⟩
    obtain ⟨a,same⟩ := (packing_overlap p i j).mp overlap
    exact different (distinct a i j wi wj same)
  · rintro ⟨bound,clean⟩
    refine ⟨bound,?_⟩
    intro a i j wi wj same
    exact Classical.byContradiction (fun ne => clean i j ne ((packing_overlap p i j).mpr ⟨a,same⟩) ⟨wi,wj⟩)

def thresholdToPacking : ParsimoniousReduction thresholdProblem SetPackingBridge.problem :=
  ⟨packing,fun p => (WitnessEquiv.refl _).restrict _ _ (packing_valid p)⟩

def perfectToPacking : ParsimoniousReduction perfectProblem SetPackingBridge.problem :=
  toThreshold.trans thresholdToPacking

theorem packing_dimensions (p : Threshold) :
    ((packing p).elements,(packing p).rows,(packing p).bound) =
      (p.layout.x+p.layout.y+p.layout.z,p.layout.rows.length,p.bound) := rfl

theorem injective_port_minimum (p : Perfect) (u : Nat) (f : Fin (3*p.q) → Fin u)
    (injective : ∀ i j,f i=f j → i=j) :
    (x3c p).cover.elements ≤ u ∧
      BinaryWidths.width ((x3c p).cover.elements-1) ≤ BinaryWidths.width (u-1) := by
  have unique : ((List.finRange (3*p.q)).map f).Nodup :=
    (List.nodup_finRange (3*p.q)).map f (fun a b ne eq => ne (injective a b eq))
  have count := unique.length_le_of_subset (l₂ := List.finRange u) (fun v _ => List.mem_finRange v)
  simp only [List.length_map,List.length_finRange] at count
  have size := (x3c_dimensions p).1
  rw [size]
  exact ⟨count,UnsignedFields.width_mono _ _ (by omega)⟩

theorem identity_threshold_necessary (p : Perfect) (nonempty : 0 < p.q)
    (w : Fin p.rows.length → Bool) (accepted : p.valid w) (k : Int)
    (agrees : ∀ w,p.valid w ↔ thresholdValid ⟨p.layout,k⟩ w) : k = (p.q : Int) := by
  have original := (agrees w).mp accepted
  have count : VertexSubsets.card w = p.q := MatchingBinaryMinimum.selected_size p w accepted
  have upper : k ≤ (p.q : Int) := by
    have h : k ≤ (VertexSubsets.card w : Int) := original.1
    omega
  apply Int.le_antisymm upper
  apply Classical.byContradiction
  intro tooSmall
  let short := FiniteSelections.shrink p.rows.length w (p.q-1)
  have smaller : VertexSubsets.card short = p.q-1 :=
    FiniteSelections.shrink_card _ _ _ (by omega)
  have included := FiniteSelections.shrink_subset p.rows.length w (p.q-1)
  have disjoint : ∀ a,separated (p.layout.position a) short := by
    intro a i j hi hj same
    exact original.2 a i j (included i hi) (included j hj) same
  have smallerGood : thresholdValid ⟨p.layout,k⟩ short :=
    ⟨by change k ≤ (VertexSubsets.card short : Int); omega,disjoint⟩
  have clash : VertexSubsets.card short = p.q :=
    MatchingBinaryMinimum.selected_size p short ((agrees short).mpr smallerGood)
  omega

theorem identity_threshold_width_minimum (p : Perfect)
    (w : Fin p.rows.length → Bool) (accepted : p.valid w) (k : Int)
    (agrees : ∀ w,p.valid w ↔ thresholdValid ⟨p.layout,k⟩ w) :
    SignedWidths.width (p.q : Int) ≤ SignedWidths.width k := by
  by_cases positive : 0 < p.q
  · rw [identity_threshold_necessary p positive w accepted k agrees]
    exact Nat.le_refl _
  · have zero : p.q = 0 := by omega
    rw [zero]
    change 1 ≤ SignedWidths.width k
    exact SignedWidths.positive k

end NPFormal.MatchingTransfers
