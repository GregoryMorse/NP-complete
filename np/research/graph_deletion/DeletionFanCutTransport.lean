import DeletionFanCells
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFanCutTransport
open TightCoverBudget DeletionFan DeletionFanCells
open DeletionPortSwitches (Islands)

theorem members {n : Nat} (p : Fan n) (v : Vertex p) : v∈emittedVertices p := by
  cases v with
  | inl v => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩))
  | inr s => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s,satellite_member p s,rfl⟩))

theorem vertices_nodup {n : Nat} (p : Fan n) : (emittedVertices p).Nodup := by
  rw [emittedVertices,List.nodup_append]
  refine ⟨(List.nodup_finRange n).map _ (fun _ _ distinct same => distinct (Sum.inl.inj same)),
    (disjoint_bundles p _ (List.nodup_finRange _)).map _ (fun _ _ distinct same => distinct (Sum.inr.inj same)),?_⟩
  intro a left z right equal
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp right
  cases equal

def cuts {n : Nat} (p : Fan n) (w : Vertex p → Bool) : Nat := ((emittedVertices p).filter w).length

theorem cut_size {n : Nat} (p : Fan n) (w : Vertex p → Bool) :
    cuts p w=selectedCount (coreMask w)+(deletedAux p w).length := by
  simp only [cuts,emittedVertices,List.filter_append,List.filter_map,List.length_append,List.length_map,
    Function.comp_def,selectedCount,coreMask,deletedAux] <;> rfl

def move {n : Nat} {p : Fan n} (b : Islands p) (destination : Vertex p → Bool) (v : Vertex p) : Vertex p :=
  match label b v with
  | none => v
  | some (i,_) => slot i (read destination i)

theorem cut_move {n : Nat} {p : Fan n} {b : Islands p} {x y : Vertex p → Bool}
    (yOnce : OnePer b y) (outside : ∀ v,label b v=none → x v=y v)
    (v : Vertex p) (cut : x v=true) : y (move b y v)=true := by
  cases state : label b v with
  | none => simpa [move,state,← outside v state] using cut
  | some hit =>
    obtain ⟨i,j⟩ := hit
    simp [move,state,yOnce i (read y i)]

theorem cut_backward {n : Nat} {p : Fan n} {b : Islands p} {x y : Vertex p → Bool}
    (xOnce : OnePer b x) (v : Vertex p) (cut : x v=true) : move b x (move b y v)=v := by
  cases state : label b v with
  | none => simp [move,state]
  | some hit =>
    obtain ⟨i,j⟩ := hit
    have eq := slot_label v i j state
    have selected : read x i=j := by
      rw [eq,xOnce i j] at cut
      exact of_decide_eq_true cut
    simp [move,state,label_slot,selected,← eq]

theorem cuts_le {n : Nat} {p : Fan n} {b : Islands p} {x y : Vertex p → Bool}
    (xOnce : OnePer b x) (yOnce : OnePer b y) (outside : ∀ v,label b v=none → x v=y v) :
    cuts p x≤cuts p y := by
  let source := (emittedVertices p).filter x
  let found := source.map (move b y)
  have distinct : found.Nodup := by
    have clean : source.Nodup := (vertices_nodup p).filter x
    unfold found List.Nodup
    rw [List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j ilt jlt lt same
    have indices := List.pairwise_iff_getElem.mp clean i j ilt jlt lt
    have xcut : x source[i]=true := (List.mem_filter.mp (List.getElem_mem ilt)).2
    have ycut : x source[j]=true := (List.mem_filter.mp (List.getElem_mem jlt)).2
    have back := congrArg (move b x) same
    exact indices (by simpa only [cut_backward xOnce source[i] xcut,cut_backward xOnce source[j] ycut] using back)
  have inside : found ⊆ (emittedVertices p).filter y := by
    intro v present
    obtain ⟨j,prev,rfl⟩ := List.mem_map.mp present
    exact List.mem_filter.mpr ⟨members p _,cut_move yOnce outside j (List.mem_filter.mp prev).2⟩
  simpa only [found,source,List.length_map,cuts] using distinct.length_le_of_subset inside

theorem same_size {n : Nat} {p : Fan n} {b : Islands p} {x y : Vertex p → Bool}
    (xOnce : OnePer b x) (yOnce : OnePer b y) (outside : ∀ v,label b v=none → x v=y v) :
    cuts p x=cuts p y :=
  Nat.le_antisymm (cuts_le xOnce yOnce outside) (cuts_le yOnce xOnce fun v h => (outside v h).symm)

theorem replacement_size {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (valid : OnePer b w) (codes : Mark b → Fin 3) : cuts p (replace w codes)=cuts p w :=
  same_size (replaced_one w codes) valid (fun v h => by simp [replace,h])

end NPFormal.DeletionFanCutTransport
