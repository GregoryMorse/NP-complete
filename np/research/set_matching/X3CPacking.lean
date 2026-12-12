import NPFormal.ExactCover.UniformThreeCover
import NPFormal.GraphSubset.SetPackingSizes
import NPFormal.FiniteSelections
import NPFormal.SignedWidths
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.X3CPacking
open UniformThreeCover

private theorem flat_length {A B : Type} (rows : List A) (f : A → List B) (k : Nat)
    (width : ∀ i ∈ rows,(f i).length=k) : (rows.flatMap f).length=k*rows.length := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [width i (by simp),ih (fun j hj => width j (by simp [hj])),Nat.add_comm]

private theorem flat_nodup {A B : Type} {rows : List A} {f : A → List B}
    (unique : ∀ i ∈ rows,(f i).Nodup)
    (separate : rows.Pairwise (fun i j => ∀ e ∈ f i,e ∉ f j)) : (rows.flatMap f).Nodup := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    obtain ⟨front,more⟩ := List.pairwise_cons.mp separate
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨unique i (by simp),ih (fun j hj => unique j (by simp [hj])) more,?_⟩
    intro e here other there eq
    subst other
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp there
    exact front j hj e here h

def atBound (p : Instance) (k : Int) : SetPackingBridge.Instance :=
  ⟨p.cover.elements,p.cover.rows.length,(SparseCover.indexed p.cover).has,k⟩

def output (p : Instance) : SetPackingBridge.Instance := atBound p (p.cover.elements/3 : Nat)

private abbrev Word (p : Instance) := Fin p.cover.rows.length → Bool
private def chosen {p : Instance} (w : Word p) := (List.finRange p.cover.rows.length).filter w
private def flat {p : Instance} (w : Word p) := (chosen w).flatMap p.cover.rows.get

private theorem chosen_iff {p : Instance} (w : Word p) (i : Fin p.cover.rows.length) :
    i ∈ chosen w ↔ w i=true := by simp [chosen]

private theorem size {p : Instance} (w : Word p) :
    (flat w).length=3*VertexSubsets.card w :=
  flat_length _ _ 3 (fun i _ => p.uniform _ (List.get_mem _ i))

private theorem listed {p : Instance} (w : Word p) (e : Fin p.cover.elements) :
    e ∈ flat w ↔ ∃ i, IndexedExactCover.column (SparseCover.indexed p.cover) w e i=true := by
  simp only [flat,List.mem_flatMap,chosen_iff,IndexedExactCover.column,SparseCover.indexed,
             Bool.and_eq_true,List.contains_iff_mem,and_comm]

def Disjoint {p : Instance} (w : Word p) : Prop :=
  ∀ i j,i≠j → ∀ e,e ∈ p.cover.rows.get i → e ∈ p.cover.rows.get j → w i=true → w j=true → False

theorem packing_iff (p : Instance) (k : Int) (w : Word p) :
    SetPackingBridge.valid (atBound p k) w ↔ k≤(VertexSubsets.card w : Int) ∧ Disjoint w := by
  constructor
  · intro h
    refine ⟨h.1,fun i j different e ei ej wi wj => h.2 i j different ?_ ⟨wi,wj⟩⟩
    exact (SetPackingBridge.overlap_iff _ _ _).mpr
      ⟨e,List.contains_iff_mem.mpr ei,List.contains_iff_mem.mpr ej⟩
  · rintro ⟨threshold,clean⟩
    refine ⟨threshold,?_⟩
    rintro i j different overlap ⟨wi,wj⟩
    obtain ⟨e,ei,ej⟩ := (SetPackingBridge.overlap_iff _ _ _).mp overlap
    exact clean i j different e (List.contains_iff_mem.mp ei) (List.contains_iff_mem.mp ej) wi wj

private theorem unique {p : Instance} (w : Word p) (clean : Disjoint w) : (flat w).Nodup := by
  apply flat_nodup
  · intro i _
    apply (p.ordered _ (List.get_mem _ i)).imp
    intro a b h eq
    subst b
    exact (Nat.lt_irrefl _) h
  · have distinct := (List.nodup_finRange p.cover.rows.length).filter w
    apply (List.pairwise_iff_getElem.mpr _)
    intro i j hi hj lt e ei ej
    have diff := (List.pairwise_iff_getElem.mp distinct) i j hi hj lt
    exact clean _ _ diff e ei ej ((chosen_iff w _).mp (List.getElem_mem hi))
      ((chosen_iff w _).mp (List.getElem_mem hj))

private theorem split_cover (p : Instance) (w : Word p) :
    UniformThreeCover.problem.valid p w ↔ Disjoint w ∧ ∀ e,e ∈ flat w := by
  change IndexedExactCover.valid (SparseCover.indexed p.cover) w ↔ _
  constructor
  · intro accepted
    have one := fun e => (IndexedExactCover.exact_column _).mp (accepted e)
    refine ⟨fun i j ne e ei ej wi wj => ne ((one e).2 i j ?_ ?_),
      fun e => (listed w e).mpr (one e).1⟩
    · exact (Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr ei,wi⟩
    · exact (Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr ej,wj⟩
  · rintro ⟨clean,all⟩ e
    apply (IndexedExactCover.exact_column _).mpr
    refine ⟨(listed w e).mp (all e),?_⟩
    intro i j left right
    obtain ⟨ei,wi⟩ := (Bool.and_eq_true _ _).mp left
    obtain ⟨ej,wj⟩ := (Bool.and_eq_true _ _).mp right
    apply Classical.byContradiction
    intro ne
    exact clean i j ne e (List.contains_iff_mem.mp ei) (List.contains_iff_mem.mp ej) wi wj

private theorem capacity {p : Instance} (w : Word p) (clean : Disjoint w) :
    (flat w).length≤p.cover.elements := by
  simpa only [List.length_finRange] using (unique w clean).length_le_of_subset
    (l₂:=List.finRange p.cover.elements) (fun e _ => List.mem_finRange e)

theorem selected_cover_size (p : Instance) (w : Word p)
    (h : UniformThreeCover.problem.valid p w) : VertexSubsets.card w=p.cover.elements/3 := by
  obtain ⟨clean,all⟩ := (split_cover p w).mp h
  have fits := capacity w clean
  have enough := (List.nodup_finRange p.cover.elements).length_le_of_subset (fun e _ => all e)
  rw [size w] at fits enough
  rw [List.length_finRange] at enough
  omega

theorem agrees (p : Instance) (w : Word p) :
    UniformThreeCover.problem.valid p w ↔ SetPackingBridge.valid (output p) w := by
  change _ ↔ SetPackingBridge.valid (atBound p (p.cover.elements/3 : Nat)) w
  rw [packing_iff]
  constructor
  · intro h
    exact ⟨by simp [selected_cover_size p w h],((split_cover p w).mp h).1⟩
  · rintro ⟨threshold,clean⟩
    refine (split_cover p w).mpr ⟨clean,?_⟩
    intro e
    apply Classical.byContradiction
    intro missing
    have many := (List.nodup_cons.mpr ⟨missing,unique w clean⟩).length_le_of_subset
      (l₂:=List.finRange p.cover.elements) (fun a _ => List.mem_finRange a)
    rw [List.length_cons,List.length_finRange,size w] at many
    have balanced := Nat.mod_eq_zero_of_dvd p.balanced
    omega

def reduction : ParsimoniousReduction UniformThreeCover.problem SetPackingBridge.problem :=
  ⟨output,fun p => (WitnessEquiv.refl _).restrict _ _ (agrees p)⟩

theorem dimensions (p : Instance) :
    ((output p).elements,(output p).rows,(output p).bound) =
      (p.cover.elements,p.cover.rows.length,((p.cover.elements/3 : Nat) : Int)) := rfl

theorem row_length (p : Instance) (i : Fin p.cover.rows.length) :
    (SetPackingBridge.row (output p) i).length=3 := by
  let original := p.cover.rows.get i
  let emitted := SetPackingBridge.row (output p) i
  have members (e : Fin p.cover.elements) : e∈emitted ↔ e∈original := by
    change e∈(List.finRange p.cover.elements).filter original.contains ↔ e∈original
    simp only [List.mem_filter,List.mem_finRange,true_and,List.contains_iff_mem]
  have sourceNodup : original.Nodup := by
    apply (p.ordered _ (List.get_mem _ i)).imp
    intro a b h eq
    subst b
    exact (Nat.lt_irrefl _) h
  have targetNodup : emitted.Nodup := (List.nodup_finRange _).filter _
  have le := targetNodup.length_le_of_subset (fun e h => (members e).mp h)
  have ge := sourceNodup.length_le_of_subset (fun e h => (members e).mpr h)
  exact (Nat.le_antisymm le ge).trans (p.uniform _ (List.get_mem _ i))

def maxFrequency (p : Instance) : Nat :=
  SetPackingBridge.maximum ((List.finRange p.cover.elements).map fun e =>
    ((List.finRange p.cover.rows.length).filter fun i => (p.cover.rows.get i).contains e).length)

theorem parameters (p : Instance) :
    let u := p.cover.elements
    let t := p.cover.rows.length
    SetPackingBridge.parameters (output p)=
      ⟨u,t,3*t,if t=0 then 0 else 3,0,maxFrequency p,BinaryWidths.width (u-1),
        BinaryWidths.width (t-1),t,(u/3 : Nat),SignedWidths.width (u/3 : Nat),true,true⟩ := by
  dsimp only
  have sizes : ((List.finRange (output p).rows).map fun i =>
      (SetPackingBridge.row (output p) i).length)=(List.finRange p.cover.rows.length).map (fun _ => 3) :=
    List.map_congr_left (fun i _ => row_length p i)
  have total : SetPackingBridge.incidences (output p)=3*p.cover.rows.length := by
    change FiniteRegions.mass (List.finRange p.cover.rows.length)
      (fun i => (SetPackingBridge.row (output p) i).length)=3*p.cover.rows.length
    rw [FiniteRegions.mass_congr _ _ (fun _ => 3) (row_length p),FiniteRegions.mass_const,List.length_finRange]
  unfold SetPackingBridge.parameters
  change SetPackingBridge.Parameters.mk p.cover.elements p.cover.rows.length _ _ _
    (maxFrequency p) _ _ _ _ _ _ _ = _
  rw [total,sizes,SetPackingBridge.max_constant]
  simp only [List.isEmpty_iff_length_eq_zero,List.length_finRange]
  simp [output,atBound]

/-- With the incidence tape and every witness bit retained, the threshold of
    a satisfiable positive-universe instance is forced. -/
theorem threshold_forced (p : Instance) (positive : 0<p.cover.elements)
    (w : Word p) (accepted : UniformThreeCover.problem.valid p w) (k : Int)
    (same : ∀ v,UniformThreeCover.problem.valid p v ↔ SetPackingBridge.valid (atBound p k) v) :
    k=(p.cover.elements/3 : Nat) := by
  obtain ⟨high,clean⟩ := (packing_iff p k w).mp ((same w).mp accepted)
  have full := selected_cover_size p w accepted
  let short := FiniteSelections.shrink p.cover.rows.length w (p.cover.elements/3-1)
  have small : VertexSubsets.card short=p.cover.elements/3-1 :=
    FiniteSelections.shrink_card _ _ _ (by omega)
  have keep := FiniteSelections.shrink_subset p.cover.rows.length w (p.cover.elements/3-1)
  apply Classical.byContradiction
  intro different
  have shorter : SetPackingBridge.valid (atBound p k) short := (packing_iff p k short).mpr
    ⟨by omega,fun i j ne e ei ej wi wj => clean i j ne e ei ej (keep i wi) (keep j wj)⟩
  have required := selected_cover_size p short ((same short).mpr shorter)
  have balanced := Nat.mod_eq_zero_of_dvd p.balanced
  omega

theorem threshold_width_minimum (p : Instance) (w : Word p)
    (accepted : UniformThreeCover.problem.valid p w) (k : Int)
    (same : ∀ v,UniformThreeCover.problem.valid p v ↔ SetPackingBridge.valid (atBound p k) v) :
    SignedWidths.width (output p).bound≤SignedWidths.width k := by
  by_cases positive : 0<p.cover.elements
  · change SignedWidths.width ((p.cover.elements/3 : Nat) : Int)≤_
    rw [← threshold_forced p positive w accepted k same]
    exact Nat.le_refl _
  · have zero : p.cover.elements/3=0 := by omega
    change SignedWidths.width ((p.cover.elements/3 : Nat) : Int)≤_
    rw [zero]
    exact SignedWidths.positive k

end NPFormal.X3CPacking
