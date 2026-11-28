import DeletionFanSingle
import NPFormal.Counting
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanLayout
open TightCoverBudget DeletionFan
open DeletionPorts (Direction origin)
open DeletionFanSingle (Isolated splice both_retained splice_accepts)

abbrev CoreWords {n : Nat} (p : Fan n) (k : Nat) :=
  {w : Fin n → Bool // covers p.edges w ∧ selectedCount w=k}

abbrev TargetWords {n : Nat} (p : Fan n) (mode : Mode) (k : Nat) := {w // accepts p mode k w}

def ordinary {n k : Nat} (p : Fan n) (mode : Mode) (w : CoreWords p k) : TargetWords p mode k :=
  ⟨extend w.val,extend_cover p mode k w.val w.property.1 (Nat.le_of_eq w.property.2)⟩

theorem ordinary_injective {n k : Nat} (p : Fan n) (mode : Mode) :
    Function.Injective (ordinary (k:=k) p mode) := by
  intro a b same
  apply Subtype.ext
  exact congrArg (fun w : TargetWords p mode k => coreMask w.val) same

theorem thin_count_strict {n k : Nat} (p : Fan n) (mode : Mode) (i : Fin p.edges.length)
    (thin : p.width i=1) (isolated : Isolated p i) (model : CoreWords p k)
    (left : model.val (edge p i).1=(false == model.val (edge p i).2))
    (source : Enumeration (CoreWords p k)) (target : Enumeration (TargetWords p mode k)) :
    source.values.length < target.values.length := by
  let d : Direction p := (i,model.val (edge p i).2)
  have chosen : model.val (origin p d)=true := by
    cases right : model.val (edge p i).2 <;> simp [d,origin,right,left]
  let extra : TargetWords p mode k := ⟨splice d model.val,splice_accepts d isolated thin model.val
    model.property.1 chosen mode k (Nat.le_of_eq model.property.2)⟩
  have noCover : ¬covers p.edges (coreMask extra.val) := by
    intro coversExtra
    obtain ⟨a,z⟩ := both_retained model.val i left
    change splice d model.val (.inl (edge p i).1)=false at a
    change splice d model.val (.inl (edge p i).2)=false at z
    have joined := coversExtra (edge p i) (edge_member p i)
    change (splice d model.val (.inl (edge p i).1) || splice d model.val (.inl (edge p i).2))=true at joined
    simp [a,z] at joined
  let images := source.values.map (ordinary p mode)
  have extraNew : extra∉images := by
    intro existing
    obtain ⟨original,_,same⟩ := List.mem_map.mp existing
    have good := original.property.1
    change covers p.edges (coreMask (ordinary p mode original).val) at good
    exact noCover (same ▸ good)
  have unique : (extra::images).Nodup := List.nodup_cons.mpr ⟨extraNew,
    source.nodup.map _ (fun _ _ different same => different (ordinary_injective p mode same))⟩
  have le := unique.length_le_of_subset (l₂:=target.values) (fun w _ => target.complete w)
  change images.length+1≤target.values.length at le
  simpa [images] using Nat.lt_of_succ_le le

def reference {n : Nat} (p : Fan n) (pairs : Fin p.edges.length → Bool) : Fan n :=
  {p with width := fun i => if pairs i then 2 else 1}

theorem width_lower {n k : Nat} (p : Fan n) (mode : Mode) (pairs : Fin p.edges.length → Bool)
    (positive : ∀ i,1≤p.width i) (model : CoreWords p k)
    (thinPair : ∀ i,pairs i=true → p.width i=1 →
      Isolated p i ∧ model.val (edge p i).1=(false == model.val (edge p i).2))
    (source : Enumeration (CoreWords p k)) (target : Enumeration (TargetWords p mode k))
    (exactCount : target.values.length=source.values.length)
    (i : Fin p.edges.length) : (reference p pairs).width i≤p.width i := by
  change (if pairs i then 2 else 1)≤p.width i
  have atLeastOne := positive i
  cases active : pairs i
  · exact atLeastOne
  · change 2≤p.width i
    by_cases thin : p.width i=1
    · obtain ⟨alone,single⟩ := thinPair i active thin
      have excess := thin_count_strict p mode i thin alone model single source target
      omega
    · omega

theorem widths_size_lower {n : Nat} (p : Fan n) (pairs : Fin p.edges.length → Bool)
    (pointwise : ∀ i,(reference p pairs).width i≤p.width i) :
    (emittedVertices (reference p pairs)).length≤(emittedVertices p).length ∧
    (emittedEdges (reference p pairs)).length≤(emittedEdges p).length := by
  have totals (indices : List (Fin p.edges.length)) :
      (indices.map (reference p pairs).width).sum≤(indices.map p.width).sum := by
    induction indices with
    | nil => exact Nat.le_refl 0
    | cons i rest ih =>
      exact Nat.add_le_add (pointwise i) ih
  have sum := totals (List.finRange p.edges.length)
  obtain ⟨smallV,smallE⟩ := emitted_sizes (reference p pairs)
  obtain ⟨bigV,bigE⟩ := emitted_sizes p
  have orderedV := Nat.add_le_add_left sum n
  have orderedE := Nat.add_le_add_left (Nat.mul_le_mul_left 2 sum) p.edges.length
  constructor
  · calc
      _ = _ := smallV
      _ ≤ _ := orderedV
      _ = _ := bigV.symm
  · calc
      _ = _ := smallE
      _ ≤ _ := orderedE
      _ = _ := bigE.symm

end NPFormal.DeletionFanLayout
