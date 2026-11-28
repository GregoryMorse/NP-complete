import TightCoverBudget
import NPFormal.Witness
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFiniteLabels
open TightCoverBudget

structure Certified {A : Type} {n : Nat} (values : List A) (name : A → Fin n) : Prop where
  distinct : (values.map name).Nodup
  complete : ∀ j,j∈values.map name

def check {A : Type} {n : Nat} (values : List A) (name : A → Fin n) : Bool :=
  decide (values.map name).Nodup && ((List.finRange n).all fun i => decide (i∈values.map name))

theorem check_sound {A : Type} {n : Nat} (values : List A) (name : A → Fin n) (ok : check values name=true) :
    Certified values name := by
  have h := (Bool.and_eq_true _ _).mp ok
  exact ⟨of_decide_eq_true h.1,fun j => of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_finRange j))⟩

theorem injective {A : Type} {n : Nat} {values : List A} {name : A → Fin n}
    (ok : Certified values name) (total : ∀ a,a∈values) : Function.Injective name := by
  intro a b equal
  obtain ⟨i,hi,aHere⟩ := List.mem_iff_getElem.mp (total a)
  obtain ⟨j,hj,bHere⟩ := List.mem_iff_getElem.mp (total b)
  have hi' : i<(values.map name).length := by simpa using hi
  have hj' : j<(values.map name).length := by simpa using hj
  have atIndex : (values.map name)[i]'hi'=(values.map name)[j]'hj' := by
    simp [aHere,bHere,equal]
  have same := ok.distinct.eq_of_getElem_eq hi' hj' atIndex
  subst j
  exact aHere.symm.trans bHere

def find {A : Type} {n : Nat} {values : List A} {name : A → Fin n}
    (ok : Certified values name) (i : Fin n) : {a // name a=i} := by
  let predicate := fun a => decide (name a=i)
  cases h : values.find? predicate with
  | some a =>
    have present : predicate a=true := List.find?_some h
    exact ⟨a,of_decide_eq_true present⟩
  | none =>
    exfalso
    obtain ⟨a,mem,equal⟩ := List.mem_map.mp (ok.complete i)
    exact List.find?_eq_none.mp h a mem (by simp [predicate,equal])

def equiv {A : Type} {n : Nat} {values : List A} {name : A → Fin n}
    (ok : Certified values name) (total : ∀ a,a∈values) : WitnessEquiv A (Fin n) where
  encode := name
  decode i := (find ok i).val
  decode_encode a := injective ok total (find ok (name a)).property
  encode_decode i := (find ok i).property

theorem count {A : Type} {n : Nat} {values : List A} {name : A → Fin n}
    (ok : Certified values name) (mask : Fin n → Bool) :
    (values.filter (mask ∘ name)).length=selectedCount mask := by
  let image := (values.map name).filter mask
  let actual := (List.finRange n).filter mask
  have checked : image.length=actual.length := by
    have one : image.Nodup := ok.distinct.filter mask
    have two : actual.Nodup := (List.nodup_finRange n).filter mask
    exact Nat.le_antisymm
      (one.length_le_of_subset (fun i h => List.mem_filter.mpr ⟨List.mem_finRange i,(List.mem_filter.mp h).2⟩))
      (two.length_le_of_subset (fun i h => List.mem_filter.mpr ⟨ok.complete i,(List.mem_filter.mp h).2⟩))
  simpa only [image,actual,List.filter_map,List.length_map,selectedCount] using checked

end NPFormal.DeletionFiniteLabels
