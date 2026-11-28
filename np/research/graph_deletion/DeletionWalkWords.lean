import DeletionCycleSearch
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionWalkWords
open DeletionCycleSearch

inductive Trail {n m : Nat} (out : Neighbors n m) : Fin n → List (Hop n m) → Fin n → Prop
  | nil (a : Fin n) : Trail out a [] a
  | step {a b : Fin n} {h : Hop n m} {rest : List (Hop n m)} :
      h∈out a → Trail out h.1 rest b → Trail out a (h::rest) b

theorem append {n m : Nat} {out : Neighbors n m} {a b c : Fin n}
    {xs ys : List (Hop n m)} (left : Trail out a xs b) (right : Trail out b ys c) :
    Trail out a (xs++ys) c := by
  induction left with
  | nil => exact right
  | step h tail ih => exact Trail.step h (ih right)

theorem split {n m : Nat} {out : Neighbors n m} {a b : Fin n}
    (xs ys : List (Hop n m)) (path : Trail out a (xs++ys) b) :
    ∃ c, Trail out a xs c ∧ Trail out c ys b := by
  induction xs generalizing a with
  | nil => exact ⟨a,Trail.nil a,path⟩
  | cons h tail ih =>
    cases path with
    | step edge more =>
      obtain ⟨c,left,right⟩ := ih more
      exact ⟨c,Trail.step edge left,right⟩

theorem end_unique {n m : Nat} {out : Neighbors n m} {a b c : Fin n}
    {xs : List (Hop n m)} (one : Trail out a xs b) (two : Trail out a xs c) : b=c := by
  induction one with
  | nil => cases two; rfl
  | step e one ih =>
    cases two with
    | step _ rest => exact ih rest

theorem close_edge {n m : Nat} {out : Neighbors n m} {a b : Fin n}
    {xs : List (Hop n m)} {h : Hop n m} (walk : Trail out a (xs++[h]) b) :
    ∃ c,Trail out a xs c ∧ h∈out c ∧ h.1=b := by
  obtain ⟨c,path,last⟩ := split xs [h] walk
  cases last with
  | step edge endPath =>
    cases endPath
    exact ⟨c,path,edge,rfl⟩

theorem reverse_tip {n m : Nat} {out : Neighbors n m} {a b : Fin n} {xs : List (Hop n m)}
    (path : Trail out a xs.reverse b) : tip ⟨a,xs⟩=b := by
  cases xs with
  | nil => cases path; rfl
  | cons last earlier =>
    rw [List.reverse_cons] at path
    obtain ⟨_,_,_,stop⟩ := close_edge path
    exact stop

theorem reverse_chain {n m : Nat} (out : Neighbors n m) (a : Fin n) (xs : List (Hop n m)) :
    chain out a xs ↔ Trail out a xs.reverse (tip ⟨a,xs⟩) := by
  induction xs with
  | nil => exact ⟨fun _ => Trail.nil a,fun _ => trivial⟩
  | cons h rest ih =>
    rw [List.reverse_cons]
    change (h∈out (tip ⟨a,rest⟩) ∧ chain out a rest) ↔ Trail out a (rest.reverse++[h]) h.1
    constructor
    · rintro ⟨edge,old⟩
      exact append (ih.mp old) (Trail.step edge (Trail.nil _))
    · intro path
      obtain ⟨b,init,edge,_⟩ := close_edge path
      have same := reverse_tip init
      exact ⟨same.symm ▸ edge,ih.mpr (same.symm ▸ init)⟩

theorem map_neighbors {n m : Nat} {out dst : Neighbors n m}
    (included : ∀ a h,h∈out a → h∈dst a) {a b : Fin n} {xs : List (Hop n m)}
    (walk : Trail out a xs b) : Trail dst a xs b := by
  induction walk with
  | nil a => exact Trail.nil a
  | step edge tail ih => exact Trail.step (included _ _ edge) ih

theorem rotate {n m : Nat} {out : Neighbors n m} {a : Fin n} {xs : List (Hop n m)}
    (closed : Trail out a xs a) {h : Hop n m} (through : h∈xs) :
    ∃ ys,ys.Perm xs ∧ Trail out h.1 ys h.1 := by
  obtain ⟨before,tail,rfl⟩ := List.append_of_mem through
  obtain ⟨b,path,late⟩ := split before (h::tail) closed
  cases late with
  | step crossing rest =>
    refine ⟨tail++before++[h],?_,append (append rest path) (Trail.step crossing (Trail.nil _))⟩
    have moved : (tail++(before++[h])).Perm ((before++[h])++tail) := List.perm_append_comm
    simpa only [List.append_assoc,List.singleton_append] using moved

theorem repeated_targets {n m : Nat} (xs : List (Hop n m)) (nonSimple : ¬(xs.map Prod.fst).Nodup) :
    ∃ before h middle j after,xs=before++h::(middle++j::after) ∧ h.1=j.1 := by
  classical
  induction xs with
  | nil => simp at nonSimple
  | cons h rest ih =>
    by_cases duplicate : h.1∈rest.map Prod.fst
    · obtain ⟨j,present,equal⟩ := List.mem_map.mp duplicate
      obtain ⟨between,after,rfl⟩ := List.append_of_mem present
      exact ⟨[],h,between,j,after,rfl,equal.symm⟩
    · have bad : ¬(rest.map Prod.fst).Nodup := fun nodup =>
        nonSimple (List.nodup_cons.mpr ⟨duplicate,nodup⟩)
      obtain ⟨before,first,middle,second,after,equal,endpoints⟩ := ih bad
      exact ⟨h::before,first,middle,second,after,congrArg (h::·) equal,endpoints⟩

theorem split_repeat {n m : Nat} {out : Neighbors n m} {a z : Fin n} {xs : List (Hop n m)}
    (path : Trail out a xs z) (nonSimple : ¬(xs.map Prod.fst).Nodup) :
    ∃ (b : Fin n) (left right : List (Hop n m)),
      Trail out b left b ∧ Trail out a right z ∧
      0<left.length ∧ 0<right.length ∧ xs.length=left.length+right.length := by
  obtain ⟨before,h,middle,j,after,rfl,eq⟩ := repeated_targets xs nonSimple
  obtain ⟨i,prior,through⟩ := split before (h::(middle++j::after)) path
  cases through with
  | step on suffix =>
    obtain ⟨b,inside,leave⟩ := split middle (j::after) suffix
    cases leave with
    | step back endPath =>
      have last : Trail out h.1 (middle++[j]) j.1 := append inside (Trail.step back (Trail.nil j.1))
      have closing : Trail out h.1 (middle++[j]) h.1 := by
        rw [←eq] at last
        exact last
      have remaining : Trail out h.1 after z := eq.symm ▸ endPath
      refine ⟨h.1,middle++[j],before++h::after,closing,append prior (Trail.step on remaining),?_,?_,?_⟩
      all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem end_mem {n m : Nat} {out : Neighbors n m} {a b : Fin n} {xs : List (Hop n m)}
    (path : Trail out a xs b) (nonempty : xs≠[]) : b∈xs.map Prod.fst := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @step a b h rest edge tail ih =>
    by_cases empty : rest=[]
    · subst rest
      cases tail
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih empty)

end NPFormal.DeletionWalkWords
