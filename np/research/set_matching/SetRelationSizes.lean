import SetRelationILP
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetRelationSizes
open SetRelationILP CompactCoverILP IntegerSums BinaryILP

private theorem compressed_columns (p : Matrix) :
    (List.finRange (compressed p).elements).map (support (compressed p))=columns p := by
  have normalized : (List.finRange (compressed p).elements).map (support (compressed p)) =
      (List.finRange (compressed p).elements).map (columns p).get :=
    List.map_congr_left (fun j _ => compressed_support p j)
  rw [normalized]
  change ((List.ofFn id).map (columns p).get)=columns p
  rw [List.map_ofFn]
  exact List.ofFn_getElem

def exactRows (p : Matrix) : Nat := ((columns p).map (fun s => if 1<s.length then 2 else 1)).sum
def exactNonzeros (p : Matrix) : Nat :=
  ((columns p).map (fun s => if 1<s.length then 2*s.length else s.length)).sum
def exactBits (p : Matrix) : Nat := if (columns p).any (fun s => 1<s.length) then 2 else 1

theorem exact_sizes (p : Matrix) (present : ¬ missing p) :
    let out := exact.map p
    out.n=p.rows ∧ out.rows.length=exactRows p ∧ nonzeros out=exactNonzeros p ∧
      out.coefficientBits=exactBits p ∧ out.rhsBits=exactBits p ∧
      payload out=p.rows*exactRows p*exactBits p+exactRows p*exactBits p := by
  have kept : ¬ missing (compressed p) := fun h => present ((exact_missing p).mp h)
  have liveMap : exact.map p=live (compressed p) := ite_eq_right kept
  dsimp only
  rw [liveMap]
  have nrows : rowCount (compressed p)=exactRows p := by
    let count (rows : List (Support (compressed p).rows)) :=
      (rows.map (fun s => if 1<s.length then 2 else 1)).sum
    have same := congrArg count (compressed_columns p)
    dsimp only [count] at same
    rw [List.map_map] at same
    exact same
  have nz : nonzeroCount (compressed p)=exactNonzeros p := by
    let count (rows : List (Support (compressed p).rows)) :=
      (rows.map (fun s => if 1<s.length then 2*s.length else s.length)).sum
    have same := congrArg count (compressed_columns p)
    dsimp only [count] at same
    rw [List.map_map] at same
    exact same
  have size : bits (compressed p)=exactBits p := by
    rw [bits,exactBits]
    have wide : (∃ j,1<frequency (compressed p) j) ↔ (columns p).any (fun s => 1<s.length)=true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨j,h⟩
        have same : frequency (compressed p) j=((columns p).get j).length :=
          congrArg List.length (compressed_support p j)
        exact ⟨_,List.get_mem _ j,decide_eq_true (same ▸ h)⟩
      · rintro ⟨s,mem,h⟩
        obtain ⟨j,atJ⟩ := List.mem_iff_get.mp mem
        have same : frequency (compressed p) j=s.length :=
          congrArg List.length ((compressed_support p j).trans atJ)
        exact ⟨j,same.symm ▸ of_decide_eq_true h⟩
    simp only [wide]
  have counts := emitted_live (compressed p)
  rw [nrows,nz,size] at counts
  exact counts

def budgetRow (p : SetPackingBridge.Instance) : Nat := if 0<p.bound then 1 else 0

theorem packing_rows (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) :
    (packingLive p labels).rows.length=(activeSupports (incidence p) labels).length+budgetRow p := by
  by_cases positive : 0<p.bound <;> simp [packingLive,packingRows,pack,budgetRow,positive]

theorem packing_nonzeros (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) :
    nonzeros (packingLive p labels) =
      ((activeSupports (incidence p) labels).map List.length).sum+budgetRow p*p.rows := by
  have unit (s : Support p.rows) (mem : s ∈ activeSupports (incidence p) labels) :
      rowNonzeros (upper s)=s.length := by
    obtain ⟨e,_,rfl,_⟩ := (active_member _ _ _).mp mem
    rw [upper_column]
    exact IndexedExactCover.row_nonzeros _ e 1 (by decide)
  have tail : rowNonzeros (threshold p.rows p.bound)=p.rows := by
    change ((List.finRange p.rows).filter (fun _ => true)).length=p.rows
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]
  unfold nonzeros packingLive pack packingRows budgetRow
  rw [List.map_append,List.sum_append,List.map_map]
  have first : (activeSupports (incidence p) labels).map (rowNonzeros ∘ upper) =
      (activeSupports (incidence p) labels).map List.length :=
    List.map_congr_left unit
  rw [first]
  by_cases positive : 0<p.bound <;> simp [positive,tail]

def conflictBits (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) : Nat :=
  if (activeSupports (incidence p) labels).isEmpty then 1 else 2

theorem packing_coefficient_bits (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) :
    (packingLive p labels).coefficientBits=conflictBits p labels := by
  let groups := activeSupports (incidence p) labels
  let rows := packingRows p labels
  have elements (r : Row p.rows) (h : r ∈ rows) :
      (∃ s ∈ groups,r=upper s) ∨ (0<p.bound ∧ r=threshold p.rows p.bound) := by
    rcases List.mem_append.mp h with left | right
    · obtain ⟨s,inGroup,rfl⟩ := List.mem_map.mp left
      exact .inl ⟨s,inGroup,rfl⟩
    · by_cases needed : 0<p.bound
      · rw [ite_eq_left needed,List.mem_singleton] at right
        exact .inr ⟨needed,right⟩
      · simp [needed] at right
  have small (z : Int) (mem : z ∈ coefficientData p.rows rows) : z=0 ∨ z=1 ∨ z=(-1) := by
    obtain ⟨r,inRows,j,rfl⟩ := (coefficient_member rows z).mp mem
    rcases elements r inRows with ⟨s,_,rfl⟩ | ⟨_,rfl⟩
    · change bit (s.contains j)=0 ∨ bit (s.contains j)=1 ∨ bit (s.contains j)=(-1)
      cases s.contains j
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have one : (1 : Int) ∈ coefficientData p.rows rows ↔ groups≠[] := by
    constructor
    · intro seen none
      obtain ⟨r,inRows,j,value⟩ := (coefficient_member rows 1).mp seen
      rcases elements r inRows with ⟨s,member,_⟩ | ⟨_,rfl⟩
      · simp [none] at member
      · change (-1 : Int)=1 at value
        omega
    · intro nonempty
      obtain ⟨s,tail,shape⟩ := List.exists_cons_of_ne_nil nonempty
      have mem : s ∈ groups := by rw [shape]; exact List.mem_cons_self ..
      obtain ⟨e,_,same,wide⟩ := (active_member _ _ _).mp mem
      obtain ⟨j,present⟩ := positive_support (incidence p) e (by omega)
      refine (coefficient_member rows 1).mpr ⟨upper s,List.mem_append_left _ (List.mem_map_of_mem mem),j,?_⟩
      change bit (s.contains j)=1
      rw [← same,column_has,present]
      rfl
  change SignedWidths.fieldWidth (coefficientData p.rows rows)=_
  rw [IndexedExactCover.signed_unit_field _ small]
  by_cases none : groups=[]
  · have absent : (1 : Int) ∉ coefficientData p.rows rows := fun found => (one.mp found) none
    have empty : groups.isEmpty=true := by simp [none]
    rw [ite_eq_right absent,conflictBits,show (activeSupports (incidence p) labels).isEmpty=true from empty]
    rfl
  · have empty : groups.isEmpty=false := List.isEmpty_eq_false_iff.mpr none
    rw [ite_eq_left (one.mpr none),conflictBits,show (activeSupports (incidence p) labels).isEmpty=false from empty]
    rfl

theorem packing_rhs_bits (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) :
    (packingLive p labels).rhsBits =
      max (conflictBits p labels) (if 0<p.bound then SignedWidths.width (-p.bound) else 1) := by
  have rhs_eq : rhsData ((activeSupports (incidence p) labels).map upper) =
      List.replicate (activeSupports (incidence p) labels).length 1 := by
    unfold rhsData
    rw [List.map_map]
    exact List.map_const'
  change SignedWidths.fieldWidth (rhsData (packingRows p labels))=_
  unfold packingRows rhsData
  rw [List.map_append,SignedWidths.field_append]
  rw [show ((activeSupports (incidence p) labels).map upper).map Row.rhs =
      List.replicate (activeSupports (incidence p) labels).length 1 from rhs_eq,SignedWidths.field_replicate]
  rw [SignedWidths.one_width]
  have first : (if (activeSupports (incidence p) labels).length=0 then 1 else 2)=conflictBits p labels := by
    cases act : activeSupports (incidence p) labels <;> simp [conflictBits,act]
  rw [first]
  by_cases positive : 0<p.bound
  · simp only [ite_eq_left positive]
    rw [show ([(threshold p.rows p.bound)].map Row.rhs)=[-p.bound] from rfl,SignedWidths.field_singleton]
  · simp only [ite_eq_right positive]
    rfl

theorem packing_payload (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) :
    let rows := (activeSupports (incidence p) labels).length+budgetRow p
    let rhs := max (conflictBits p labels) (if 0<p.bound then SignedWidths.width (-p.bound) else 1)
    payload (packingLive p labels)=p.rows*rows*conflictBits p labels+rows*rhs := by
  dsimp only [payload]
  rw [packing_rows,packing_coefficient_bits,packing_rhs_bits]
  rfl

end NPFormal.SetRelationSizes
