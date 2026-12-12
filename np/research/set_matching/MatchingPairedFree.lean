import MatchingBinaryMinimum
import NPFormal.BitCodes
import NPFormal.UnsignedFields
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingPairedFree
open MatchingPorts
open MatchingBinaryMinimum (selected_size second_new_row two_matching_lower_bound)

/-- Two free bits select the one triple with first coordinate zero.
    The other triple is its coordinatewise complement. -/
abbrev cube : Perfect := ⟨2,[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)],by decide⟩

def mask (b : Fin 4) (i : Fin 8) : Bool := decide (i.val = b.val ∨ i.val = 7-b.val)

def code (w : Fin 8 → Bool) : Fin 4 := if w 0 then 0 else if w 1 then 1 else if w 2 then 2 else 3

private theorem code_models (i : Fin 4) : cube.valid (mask i) := by
  have all : ∀ i : Fin 4, cube.valid (mask i) := by decide
  exact all i

private theorem decode_mask (b : Fin 4) : code (mask b) = b := by
  have all : ∀ i : Fin 4, code (mask i) = i := by decide
  exact all b

private abbrev fromCode (i : Fin 256) : Fin 8 → Bool := (BitCodes.equivalence 8).decode i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem complete_code : ∀ i : Fin 256, cube.valid (fromCode i) →
    ∀ j : Fin 8, mask (code (fromCode i)) j = fromCode i j := by decide

def codec : WitnessEquiv (Fin 4) (Solutions perfectProblem cube) where
  encode b := ⟨mask b,code_models b⟩
  decode w := code w.val
  decode_encode := decode_mask
  encode_decode w := Subtype.ext (by
    let b := (BitCodes.equivalence 8).encode w.val
    have same : fromCode b = w.val := (BitCodes.equivalence 8).decode_encode w.val
    have h := complete_code b (same.symm ▸ w.property)
    rw [same] at h
    exact funext h)

theorem two_part_disjoint (p : Perfect) (two : p.q = 2) (u v : Fin p.rows.length → Bool)
    (left : p.valid u) (right : p.valid v) (different : u ≠ v)
    (r : Fin p.rows.length) (ur : r ∈ selected u) (vr : r ∈ selected v) : False := by
  have incompatible (u v : Fin p.rows.length → Bool) (left : p.valid u) (right : p.valid v)
      (ur : r ∈ selected u) (vr : r ∈ selected v) (i : Fin p.rows.length) (ui : u i=false) (vi : v i=true) : False := by
    obtain ⟨j,ji,uj,vj⟩ := second_new_row p u v left right i ui vi
    have noGroup (k : Fin p.rows.length) (absent : u k=false) : r ≠ k := by
      intro eq
      subst k
      have h := (List.mem_filter.mp ur).2
      simp [absent] at h
    have three : [r,i,j].Nodup := by simp [noGroup i ui,noGroup j uj,ji.symm]
    have fit := three.length_le_of_subset (l₂:=selected v) (by
      intro k h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl | rfl
      · exact vr
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,vi⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,vj⟩)
    have small := Nat.le_trans fit (Nat.le_of_eq ((selected_size p v right).trans two))
    change 3 ≤ 2 at small
    omega
  have found : ∃ i,u i ≠ v i := by
    apply Classical.byContradiction
    intro none
    exact different (funext fun i => Classical.byContradiction (fun h => none ⟨i,h⟩))
  obtain ⟨i,unequal⟩ := found
  cases a : u i <;> cases b : v i
  · exact unequal (a.trans b.symm)
  · exact incompatible u v left right ur vr i a b
  · exact incompatible v u right left vr ur i b a
  · exact unequal (a.trans b.symm)

private theorem size_bounds (p : Perfect) (f : WitnessEquiv (Fin 4) (Solutions perfectProblem p)) :
    2 ≤ p.q ∧ p.q+2 ≤ p.rows.length := by
  have ne : (f.encode 0).val ≠ (f.encode 1).val := by
    intro eq
    have impossible := f.encode_injective (Subtype.ext eq)
    contradiction
  exact two_matching_lower_bound p _ _ (f.encode 0).property (f.encode 1).property ne

theorem minimum_part_size (p : Perfect) (f : WitnessEquiv (Fin 4) (Solutions perfectProblem p)) : 2 ≤ p.q :=
  (size_bounds p f).1

theorem minimum_triples_at_two (p : Perfect) (two : p.q=2)
    (f : WitnessEquiv (Fin 4) (Solutions perfectProblem p)) : 8 ≤ p.rows.length := by
  let use := fun i : Fin 4 => selected (f.encode i).val
  have locations : ((List.finRange 4).flatMap use).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => (List.nodup_finRange _).filter _,?_⟩
    apply (List.nodup_finRange 4).imp
    intro i j apart a ha b hb same
    subst b
    have ne (eq : (f.encode i).val = (f.encode j).val) : False := apart (f.encode_injective (Subtype.ext eq))
    exact two_part_disjoint p two _ _ (f.encode i).property (f.encode j).property ne a ha hb
  have size (xs : List (Fin 4)) : (xs.flatMap use).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have size := selected_size p (f.encode i).val (f.encode i).property
      change (use i).length = p.q at size
      omega
  have bound := locations.length_le_of_subset (l₂:=List.finRange p.rows.length) (fun i _ => List.mem_finRange i)
  rw [size,List.length_finRange,List.length_finRange] at bound
  exact bound

theorem dimensions : cube.q = 2 ∧ cube.rows.length = 8 := ⟨rfl,rfl⟩

def coordinatePayload (p : Perfect) : Nat := (3*BinaryWidths.width (p.q-1))*p.rows.length

private theorem width_one : BinaryWidths.width 1 = 1 :=
  Nat.le_antisymm (BinaryWidths.minimum 1 1 (by decide) (by decide)) (BinaryWidths.positive 1)

private theorem width_two_lower : 2 ≤ BinaryWidths.width 2 := by
  have fits := BinaryWidths.fits 2
  have positive := BinaryWidths.positive 2
  by_cases one : BinaryWidths.width 2 = 1
  · simp [one] at fits
  · omega

theorem minimum_coordinate_payload (p : Perfect) (f : WitnessEquiv (Fin 4) (Solutions perfectProblem p)) :
    24 ≤ coordinatePayload p := by
  obtain ⟨parts,rows⟩ := size_bounds p f
  by_cases two : p.q=2
  · have triples := minimum_triples_at_two p two f
    have width : BinaryWidths.width (p.q-1) = 1 :=
      (congrArg (fun q => BinaryWidths.width (q-1)) two).trans width_one
    unfold coordinatePayload
    have enough := Nat.mul_le_mul_left (3*BinaryWidths.width (p.q-1)) triples
    simp only [width] at enough ⊢
    exact enough
  · have width := UnsignedFields.width_mono 2 (p.q-1) (by omega)
    have bits : 2 ≤ BinaryWidths.width (p.q-1) := Nat.le_trans width_two_lower width
    have enough : 6*5 ≤ (3*BinaryWidths.width (p.q-1))*p.rows.length :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans (by decide) enough

theorem coordinate_payload_attained : coordinatePayload cube = 24 := by
  change (3*BinaryWidths.width 1)*8 = 24
  rw [width_one]

end NPFormal.MatchingPairedFree
