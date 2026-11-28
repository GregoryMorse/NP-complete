import DeletionSimpleCycle
import DeletionCycleCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionCycleMasks
open DeletionCycleSearch DeletionWalkWords DeletionSimpleCycle

def retained {n m : Nat} (out : Neighbors n m) (v : Fin n → Bool) (e : Fin m → Bool) : Neighbors n m :=
  fun a => (out a).filter fun h => !v a && !v h.1 && !e h.2

theorem retained_mem {n m : Nat} (out : Neighbors n m) (v : Fin n → Bool) (e : Fin m → Bool)
    (a : Fin n) (h : Hop n m) :
    h∈retained out v e a ↔ h∈out a ∧ v a=false ∧ v h.1=false ∧ e h.2=false := by
  simp only [retained,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

theorem lifted_trail {n m : Nat} {out : Neighbors n m} {v : Fin n → Bool} {e : Fin m → Bool}
    {a b : Fin n} {xs : List (Hop n m)} (walk : Trail out a xs b) (first : v a=false)
    (remaining : ∀ h∈xs,v h.1=false ∧ e h.2=false) : Trail (retained out v e) a xs b := by
  induction walk with
  | nil a => exact Trail.nil a
  | @step a b h rest edge next ih =>
    have current := remaining h List.mem_cons_self
    exact Trail.step ((retained_mem out v e _ _).mpr ⟨edge,first,current⟩)
      (ih current.1 (fun j found => remaining j (List.mem_cons_of_mem h found)))

theorem trail_slots {n m : Nat} {out : Neighbors n m} {v : Fin n → Bool} {e : Fin m → Bool}
    {a b : Fin n} {xs : List (Hop n m)} (walk : Trail (retained out v e) a xs b) :
    (xs≠[] → v a=false) ∧ ∀ h∈xs,v h.1=false ∧ e h.2=false := by
  induction walk with
  | nil a => simp
  | @step a b h rest edge next ih =>
    have current := (retained_mem out v e _ _).mp edge
    refine ⟨fun _ => current.2.1,?_⟩
    intro i present
    rcases List.mem_cons.mp present with rfl | later
    · exact current.2.2
    · exact ih.2 i later

def vertices {n m : Nat} : (kind : Kind) → (Fin (slots n m kind) → Bool) → Fin n → Bool
  | .directedVertex,w => w
  | .directedArc,_ => fun _ => false
  | .forest,w => w
  | .odd,w => w

def arcs {n m : Nat} : (kind : Kind) → (Fin (slots n m kind) → Bool) → Fin m → Bool
  | .directedVertex,_ => fun _ => false
  | .directedArc,w => w
  | .forest,_ => fun _ => false
  | .odd,_ => fun _ => false

def residual {n m : Nat} (out : Neighbors n m) (kind : Kind) (w : Fin (slots n m kind) → Bool) : Neighbors n m :=
  retained out (vertices kind w) (arcs kind w)

def fullWord {n m : Nat} (p : Prefix n m) (h : Hop n m) : List (Hop n m) := p.hops.reverse++[h]

theorem all_images {A B : Type} (xs : List A) (f : A → B) (ok : B → Prop) :
    (∀ b∈xs.map f,ok b) ↔ ∀ a∈xs,ok (f a) := by
  constructor
  · intro all a mem
    exact all _ (List.mem_map.mpr ⟨a,mem,rfl⟩)
  · intro all b mem
    obtain ⟨a,present,rfl⟩ := List.mem_map.mp mem
    exact all _ present

theorem all_cons_images {A B : Type} (xs : List A) (f : A → B) (x : B) (ok : B → Prop) :
    (∀ b∈x::xs.map f,ok b) ↔ ok x ∧ ∀ a∈xs,ok (f a) := by
  constructor
  · intro all
    exact ⟨all x List.mem_cons_self,(all_images xs f ok).mp (fun b h => all b (List.mem_cons_of_mem _ h))⟩
  · rintro ⟨first,images⟩ b present
    rcases List.mem_cons.mp present with rfl | tail
    · exact first
    · exact (all_images xs f ok).mpr images b tail

theorem all_word {n m : Nat} (p : Prefix n m) (h : Hop n m) (ok : Hop n m → Prop) :
    (∀ j∈fullWord p h,ok j) ↔ (∀ j∈p.hops,ok j) ∧ ok h := by
  constructor
  · intro both
    exact ⟨fun j seen => both j (List.mem_append_left _ (List.mem_reverse.mpr seen)),
      both h (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
  · rintro ⟨path,finish⟩ j seen
    rcases List.mem_append.mp seen with early | late
    · exact path j (List.mem_reverse.mp early)
    · exact (List.mem_singleton.mp late).symm ▸ finish

theorem mask_vertices {n m : Nat} (v : Fin n → Bool) (p : Prefix n m) (h : Hop n m) (back : h.1=p.anchor) :
    (∀ j∈p.anchor::p.hops.map Prod.fst,v j=false) ↔
      v p.anchor=false ∧ ∀ j∈fullWord p h,v j.1=false ∧ false=false := by
  refine (all_cons_images p.hops Prod.fst p.anchor (fun j => v j=false)).trans ?_
  rw [all_word]
  simp [back]
  exact fun root _ => root

theorem mask_arcs {n m : Nat} (e : Fin m → Bool) (p : Prefix n m) (h : Hop n m) :
    (∀ j∈h.2::p.hops.map Prod.snd,e j=false) ↔
      false=false ∧ ∀ j∈fullWord p h,false=false ∧ e j.2=false := by
  refine (all_cons_images p.hops Prod.snd h.2 (fun j => e j=false)).trans ?_
  rw [all_word]
  simp [and_comm]

theorem mask_slots {n m : Nat} (kind : Kind) (w : Fin (slots n m kind) → Bool) (p : Prefix n m)
    (h : Hop n m) (back : h.1=p.anchor) :
    (∀ i∈sorted kind p h,w i=false) ↔
      vertices kind w p.anchor=false ∧
        ∀ g∈fullWord p h,vertices kind w g.1=false ∧ arcs kind w g.2=false := by
  have unchanged : ∀ i, i∈sorted kind p h ↔ i∈support p h kind := fun _ => (List.mergeSort_perm _ _).mem_iff
  rw [show (∀ i∈sorted kind p h,w i=false) ↔ (∀ i∈support p h kind,w i=false) from
    forall_congr' (fun i => imp_congr (unchanged i) Iff.rfl)]
  cases kind
  · exact mask_vertices w p h back
  · exact mask_arcs w p h
  · exact mask_vertices w p h back
  · exact mask_vertices w p h back

theorem path_of_frame {n m : Nat} {out : Neighbors n m} (p : Prefix n m) (h : Hop n m)
    (head : chain out p.anchor p.hops) (last : h∈out (tip p)) (back : h.1=p.anchor) :
    Trail out p.anchor (fullWord p h) p.anchor := by
  have earlier := (reverse_chain out p.anchor p.hops).mp head
  have finish : Trail out (tip p) [h] p.anchor := back ▸ Trail.step last (Trail.nil h.1)
  exact append earlier finish

theorem frame_of_path {n m : Nat} {out : Neighbors n m} (p : Prefix n m) (h : Hop n m)
    (whole : Trail out p.anchor (fullWord p h) p.anchor) :
    chain out p.anchor p.hops ∧ h∈out (tip p) := by
  obtain ⟨v,first,last,_⟩ := close_edge whole
  have tipEq := reverse_tip first
  exact ⟨(reverse_chain out p.anchor p.hops).mpr (tipEq.symm ▸ first),tipEq.symm ▸ last⟩

theorem missed_iff {n m : Nat} (out : Neighbors n m) (kind : Kind) (w : Fin (slots n m kind) → Bool) :
    (∃ r,Eligible out kind r ∧ ∀ i∈r,w i=false) ↔ Rooted (residual out kind w) (qualified kind) := by
  constructor
  · rintro ⟨r,⟨p,h,good,edge,back,len,rfl⟩,missed⟩
    have slots := (mask_slots kind w p h back).mp missed
    have whole := lifted_trail (path_of_frame p h good.1 edge back) slots.1 slots.2
    have pieces := frame_of_path p h whole
    exact ⟨p,h,⟨pieces.1,good.2⟩,pieces.2,back,len⟩
  · rintro ⟨p,h,good,edge,back,len⟩
    have whole := path_of_frame p h good.1 edge back
    have on := trail_slots whole
    have nonempty : fullWord p h≠[] := by simp [fullWord]
    have raw := map_neighbors (fun a i got => (retained_mem out (vertices kind w) (arcs kind w) a i).mp got |>.1) whole
    have pieces := frame_of_path p h raw
    exact ⟨sorted kind p h,⟨p,h,⟨pieces.1,good.2⟩,pieces.2,back,len,rfl⟩,
      (mask_slots kind w p h back).mpr ⟨on.1 nonempty,on.2⟩⟩

theorem hit_iff {n : Nat} (kind : Kind) (es : DeletionCycleGraph.Edges n)
    (w : Fin (slots n es.length kind) → Bool) :
    DeletionCycleCNF.HitsCycles kind es w ↔
      ¬Rooted (residual (DeletionCycleGraph.adjacency kind es) kind w) (qualified kind) := by
  classical
  let out := DeletionCycleGraph.adjacency kind es
  constructor
  · intro hit bad
    obtain ⟨r,eligible,missed⟩ := (missed_iff out kind w).mpr bad
    obtain ⟨i,hit_i,cut⟩ := hit r eligible
    rw [missed i hit_i] at cut
    cases cut
  · intro no r eligible
    apply Classical.byContradiction
    intro rejected
    apply no
    apply (missed_iff out kind w).mp
    refine ⟨r,eligible,fun i member => ?_⟩
    cases cut : w i
    · rfl
    · exact (rejected ⟨i,member,cut⟩).elim

end NPFormal.DeletionCycleMasks
