import DeletionBoundedSearch
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCycleSearch
open DeletionBoundedSearch

inductive Kind where | directedVertex | directedArc | forest | odd
  deriving DecidableEq

def directed : Kind → Bool
  | .directedVertex | .directedArc => true
  | .forest | .odd => false

def slots (n m : Nat) : Kind → Nat
  | .directedArc => m
  | _ => n

abbrev Hop (n m : Nat) := Fin n × Fin m
abbrev Neighbors (n m : Nat) := Fin n → List (Hop n m)

/-- Hops are stored newest first, together with the first vertex. -/
structure Prefix (n m : Nat) where
  anchor : Fin n
  hops : List (Hop n m)

def start {n m : Nat} (v : Fin n) : Prefix n m := ⟨v,[]⟩

def tip {n m : Nat} (path : Prefix n m) : Fin n :=
  (path.hops.head?.map Prod.fst).getD path.anchor

def push {n m : Nat} (path : Prefix n m) (hop : Hop n m) : Prefix n m :=
  ⟨path.anchor,hop::path.hops⟩

def chain {n m : Nat} (out : Neighbors n m) (anchor : Fin n) : List (Hop n m) → Prop
  | [] => True
  | hop::earlier => hop∈out (tip ⟨anchor,earlier⟩) ∧ chain out anchor earlier

def Good {n m : Nat} (out : Neighbors n m) (p : Prefix n m) : Prop :=
  chain out p.anchor p.hops ∧ (p.hops.map Prod.fst).Nodup ∧ ∀ h∈p.hops,p.anchor<h.1

def Extends {n m : Nat} (p : Prefix n m) (h : Hop n m) : Prop :=
  p.anchor<h.1 ∧ h.1∉p.hops.map Prod.fst

instance {n m : Nat} (p : Prefix n m) (h : Hop n m) : Decidable (Extends p h) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem start_good {n m : Nat} (out : Neighbors n m) (a : Fin n) : Good out (start a) := by
  simp [Good,start,chain]

theorem good_push {n m : Nat} (out : Neighbors n m) (p : Prefix n m) (h : Hop n m) :
    Good out (push p h) ↔ Good out p ∧ h∈out (tip p) ∧ Extends p h := by
  change (h∈out (tip p) ∧ chain out p.anchor p.hops) ∧
    (h.1::p.hops.map Prod.fst).Nodup ∧ (∀ x∈h::p.hops,p.anchor<x.1) ↔ _
  simp only [List.nodup_cons,List.mem_cons,forall_eq_or_imp,Good,Extends]
  constructor
  · rintro ⟨⟨edge,walk⟩,⟨fresh,distinct⟩,head,tail⟩
    exact ⟨⟨walk,distinct,tail⟩,edge,head,fresh⟩
  · rintro ⟨⟨walk,distinct,tail⟩,edge,head,fresh⟩
    exact ⟨⟨edge,walk⟩,⟨fresh,distinct⟩,head,tail⟩

def qualified (kind : Kind) (length : Nat) : Prop :=
  (if directed kind then 2 else 3)≤length ∧ (kind=.odd → length%2≠0)

instance (kind : Kind) (length : Nat) : Decidable (qualified kind length) := by
  unfold qualified
  infer_instance

def support {n m : Nat} (p : Prefix n m) (h : Hop n m) : (kind : Kind) → List (Fin (slots n m kind))
  | .directedVertex => p.anchor::p.hops.map Prod.fst
  | .directedArc => h.2::p.hops.map Prod.snd
  | .forest => p.anchor::p.hops.map Prod.fst
  | .odd => p.anchor::p.hops.map Prod.fst

def sorted {n m : Nat} (kind : Kind) (p : Prefix n m) (h : Hop n m) : List (Fin (slots n m kind)) :=
  (support p h kind).mergeSort (fun a b => decide (a≤b))

abbrev Task (n m : Nat) := Prefix n m × Hop n m

def requests {n m : Nat} (out : Neighbors n m) (p : Prefix n m) : List (Task n m) :=
  (out (tip p)).map (fun h => (p,h))

theorem request_mem {n m : Nat} (out : Neighbors n m) (p : Prefix n m) (j : Task n m) :
    j∈requests out p ↔ j.1=p ∧ j.2∈out (tip p) := by
  constructor
  · intro member
    obtain ⟨hop,edge,same⟩ := List.mem_map.mp member
    exact ⟨(congrArg Prod.fst same).symm,(congrArg Prod.snd same) ▸ edge⟩
  · rintro ⟨same,edge⟩
    exact List.mem_map.mpr ⟨j.2,edge,Prod.ext same.symm rfl⟩

def expand {n m : Nat} (out : Neighbors n m) (kind : Kind) (j : Task n m) :
    Step (Task n m) (List (Fin (slots n m kind))) :=
  let (p,h) := j
  if h.1=p.anchor then
    if qualified kind (p.hops.length+1) then ⟨[],some (sorted kind p h)⟩ else ⟨[],none⟩
  else if Extends p h then ⟨requests out (push p h),none⟩ else ⟨[],none⟩

theorem hit_spec {n m : Nat} (out : Neighbors n m) (kind : Kind) (p : Prefix n m) (h : Hop n m)
    (row : List (Fin (slots n m kind))) :
    row∈(expand out kind (p,h)).hit.toList ↔
      h.1=p.anchor ∧ qualified kind (p.hops.length+1) ∧ row=sorted kind p h := by
  by_cases closing : h.1=p.anchor
  · by_cases accepts : qualified kind (p.hops.length+1) <;> simp [expand,closing,accepts]
  · by_cases moves : Extends p h <;> simp [expand,closing,moves]

theorem child_spec {n m : Nat} (out : Neighbors n m) (kind : Kind) (p : Prefix n m) (h : Hop n m) (j : Task n m) :
    j∈(expand out kind (p,h)).children ↔ Extends p h ∧ j∈requests out (push p h) := by
  by_cases closing : h.1=p.anchor
  · have frozen : ¬Extends p h := by simp [Extends,closing]
    by_cases accepts : qualified kind (p.hops.length+1) <;> simp [expand,closing,frozen,accepts]
  · by_cases moves : Extends p h <;> simp [expand,closing,moves]

def Eligible {n m : Nat} (out : Neighbors n m) (kind : Kind) (row : List (Fin (slots n m kind))) : Prop :=
  ∃ p h, Good out p ∧ h∈out (tip p) ∧ h.1=p.anchor ∧ qualified kind (p.hops.length+1) ∧ row=sorted kind p h

theorem emits_eligible {n m : Nat} (out : Neighbors n m) (kind : Kind)
    {j : Task n m} {row : List (Fin (slots n m kind))}
    (emits : Emits (expand out kind) j row) (path : Good out j.1) (edge : j.2∈out (tip j.1)) :
    Eligible out kind row := by
  induction emits with
  | @here j row h =>
    exact ⟨j.1,j.2,path,edge,(hit_spec out kind j.1 j.2 row).mp h⟩
  | @descend j child row queued inside ih =>
    obtain ⟨fresh,offered⟩ := (child_spec out kind j.1 j.2 child).mp queued
    obtain ⟨same,legal⟩ := (request_mem out (push j.1 j.2) child).mp offered
    apply ih
    · rw [same]
      exact (good_push out j.1 j.2).mpr ⟨path,edge,fresh⟩
    · rw [same]
      exact legal

theorem ascend {n m : Nat} (out : Neighbors n m) (kind : Kind) (p : Prefix n m)
    (good : Good out p) {j : Task n m} (request : j∈requests out p) {row : List (Fin (slots n m kind))}
    (below : Emits (expand out kind) j row) :
    ∃ first∈requests out (start p.anchor),Emits (expand out kind) first row := by
  obtain ⟨anchor,hops⟩ := p
  induction hops generalizing j with
  | nil => exact ⟨j,request,below⟩
  | cons last earlier ih =>
    let prior : Prefix n m := ⟨anchor,earlier⟩
    have goodLast : Good out (push prior last) := good
    obtain ⟨valid,adjacent,fresh⟩ := (good_push out prior last).mp goodLast
    have offered : (prior,last)∈requests out prior :=
      (request_mem out prior (prior,last)).mpr ⟨rfl,adjacent⟩
    have next := (child_spec out kind prior last j).mpr ⟨fresh,request⟩
    apply ih (Emits.descend next below)
    all_goals first | exact valid | exact offered

def seeds {n m : Nat} (out : Neighbors n m) : List (Task n m) :=
  (List.finRange n).flatMap (fun a => requests out (start a))

def enumerate {n m : Nat} (out : Neighbors n m) (kind : Kind) (fuel : Nat) :
    Option (List (List (Fin (slots n m kind)))) :=
  scan (expand out kind) fuel (seeds out)

theorem emits_at_root {n m : Nat} (out : Neighbors n m) (kind : Kind) (row : List (Fin (slots n m kind))) :
    (∃ j∈seeds out,Emits (expand out kind) j row) ↔ Eligible out kind row := by
  constructor
  · rintro ⟨j,member,found⟩
    obtain ⟨anchor,_,offered⟩ := List.mem_flatMap.mp member
    obtain ⟨same,edge⟩ := (request_mem out (start anchor) j).mp offered
    exact emits_eligible out kind found (same.symm ▸ start_good out anchor) (same.symm ▸ edge)
  · rintro ⟨p,h,valid,adjacent,closing,length,form⟩
    have hit := (hit_spec out kind p h row).mpr ⟨closing,length,form⟩
    have offered := (request_mem out p (p,h)).mpr ⟨rfl,adjacent⟩
    obtain ⟨first,seed,found⟩ := ascend out kind p valid offered (Emits.here hit)
    exact ⟨first,List.mem_flatMap.mpr ⟨p.anchor,List.mem_finRange _,seed⟩,found⟩

theorem complete {n m : Nat} (out : Neighbors n m) (kind : Kind)
    {fuel : Nat} {rows : List (List (Fin (slots n m kind)))} (ok : enumerate out kind fuel=some rows)
    (row : List (Fin (slots n m kind))) : row∈rows ↔ Eligible out kind row :=
  (scan_coverage ok row).trans (emits_at_root out kind row)

end NPFormal.DeletionCycleSearch
