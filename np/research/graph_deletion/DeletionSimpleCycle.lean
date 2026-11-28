import DeletionWalkWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSimpleCycle
open DeletionCycleSearch DeletionWalkWords

theorem least_nat {P : Nat → Prop} (inhabited : ∃ k,P k) : ∃ x,P x ∧ ∀ y,P y → x≤y := by
  classical
  obtain ⟨start,one⟩ := inhabited
  induction start using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ j<i,P j
    · obtain ⟨j,small,existsJ⟩ := earlier
      exact ih j small existsJ
    · refine ⟨i,one,fun j found => ?_⟩
      exact Nat.le_of_not_gt (fun small => earlier ⟨j,small,found⟩)

def ClosedWith {n m : Nat} (out : Neighbors n m) (qualify : Nat → Prop) : Prop :=
  ∃ a xs,Trail out a xs a ∧ qualify xs.length

theorem least_word {n m : Nat} (out : Neighbors n m) (qualify : Nat → Prop)
    (cuts : ∀ a b,0<a → 0<b → qualify (a+b) → qualify a ∨ qualify b)
    (closed : ClosedWith out qualify) :
    ∃ a xs,Trail out a xs a ∧ qualify xs.length ∧ (xs.map Prod.fst).Nodup ∧ ∀ h∈xs,a≤h.1 := by
  let BySize (k : Nat) := ∃ a xs,Trail out a xs a ∧ xs.length=k ∧ qualify k
  have someSize : ∃ k,BySize k := by
    obtain ⟨a,xs,path,ok⟩ := closed
    exact ⟨xs.length,a,xs,path,rfl,ok⟩
  obtain ⟨k,⟨old,first,walk,len,qualifies⟩,shortest⟩ := least_nat someSize
  let ByRoot (v : Nat) := ∃ (a : Fin n) (xs : List (Hop n m)),a.val=v ∧ Trail out a xs a ∧ xs.length=k
  have someRoot : ∃ v,ByRoot v := ⟨old.val,old,first,rfl,walk,len⟩
  obtain ⟨root,⟨a,xs,base,path,exactLen⟩,lowest⟩ := least_nat someRoot
  refine ⟨a,xs,path,exactLen.symm ▸ qualifies,?_,?_⟩
  · apply Classical.byContradiction
    intro nonSimple
    obtain ⟨b,left,right,cycleLeft,cycleRight,positiveLeft,positiveRight,shape⟩ := split_repeat path nonSimple
    have both : qualify (left.length+right.length) := (exactLen.symm.trans shape) ▸ qualifies
    rcases cuts _ _ positiveLeft positiveRight both with small | small
    · have lower := shortest left.length ⟨b,left,cycleLeft,rfl,small⟩
      omega
    · have lower := shortest right.length ⟨a,right,cycleRight,rfl,small⟩
      omega
  · intro h found
    obtain ⟨rotated,same,cycle⟩ := rotate path found
    have lower := lowest h.1.val ⟨h.1,rotated,rfl,cycle,same.length_eq.trans exactLen⟩
    change a.val≤h.1.val
    exact base ▸ lower

def Rooted {n m : Nat} (out : Neighbors n m) (qualify : Nat → Prop) : Prop :=
  ∃ p h,Good out p ∧ h∈out (tip p) ∧ h.1=p.anchor ∧ qualify (p.hops.length+1)

theorem rooted_at_least {n m : Nat} {out : Neighbors n m} (qualify : Nat → Prop)
    {a : Fin n} {xs : List (Hop n m)} (path : Trail out a xs a) (nonempty : xs≠[])
    (ok : qualify xs.length) (distinct : (xs.map Prod.fst).Nodup) (lowest : ∀ h∈xs,a≤h.1) :
    Rooted out qualify := by
  rcases List.eq_nil_or_concat xs with empty | ⟨body,close,shape⟩
  · exact (nonempty empty).elim
  · have folded : xs=body++[close] := by simpa [List.concat_eq_append] using shape
    rw [folded] at path ok distinct lowest
    obtain ⟨z,earlier,last,back⟩ := close_edge path
    let p : Prefix n m := ⟨a,body.reverse⟩
    have twice : Trail out a body.reverse.reverse z := by simpa using earlier
    have finish : tip p=z := reverse_tip twice
    have follows : chain out a body.reverse := (reverse_chain out a body.reverse).mpr (finish.symm ▸ twice)
    have nd : (body.map Prod.fst ++ [close.1]).Nodup := by simpa only [List.map_append,List.map_cons,List.map_nil] using distinct
    have information := List.pairwise_append.mp nd
    have nodup : (body.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]
      exact (List.reverse_perm _).nodup_iff.mpr information.1
    have least (h : Hop n m) (member : h∈body.reverse) : a<h.1 := by
      have inBody : h∈body := List.mem_reverse.mp member
      have lower := lowest h (List.mem_append_left _ inBody)
      have contained : h.1∈body.map Prod.fst := List.mem_map.mpr ⟨h,inBody,rfl⟩
      have unequal := information.2.2 _ contained _ (List.mem_singleton.mpr rfl)
      change a.val<h.1.val
      apply Nat.lt_of_le_of_ne lower
      exact fun equal => unequal ((Fin.ext equal).symm.trans back.symm)
    exact ⟨p,close,⟨follows,nodup,least⟩,finish.symm ▸ last,back,
      by simpa [p,List.length_append] using ok⟩

theorem rooted_of_closed {n m : Nat} (out : Neighbors n m) (qualify : Nat → Prop)
    (positive : ∀ k,qualify k → 0<k)
    (cuts : ∀ a b,0<a → 0<b → qualify (a+b) → qualify a ∨ qualify b)
    (closed : ClosedWith out qualify) : Rooted out qualify := by
  obtain ⟨a,xs,path,ok,distinct,lowest⟩ := least_word out qualify cuts closed
  exact rooted_at_least qualify path (List.length_pos_iff.mp (positive _ ok)) ok distinct lowest

theorem anchor_simple {n m : Nat} {out : Neighbors n m} (qualify : Nat → Prop)
    {a : Fin n} {xs : List (Hop n m)} (path : Trail out a xs a) (nonempty : xs≠[])
    (ok : qualify xs.length) (distinct : (xs.map Prod.fst).Nodup) : Rooted out qualify := by
  let Seen (k : Nat) := ∃ h∈xs,(h : Hop n m).1.val=k
  obtain ⟨first,found⟩ := List.exists_mem_of_ne_nil _ nonempty
  have seen : ∃ k,Seen k := ⟨first.1.val,first,found,rfl⟩
  obtain ⟨k,⟨start,here,atK⟩,least⟩ := least_nat seen
  obtain ⟨ys,perm,rotated⟩ := rotate path here
  have yNonempty : ys≠[] := by
    intro bad
    have size := perm.length_eq
    rw [bad,List.length_nil] at size
    exact nonempty (List.length_eq_zero_iff.mp size.symm)
  refine rooted_at_least qualify rotated yNonempty (perm.length_eq.symm ▸ ok)
    ((perm.map Prod.fst).nodup_iff.mpr distinct) ?_
  intro h member
  have bound := least h.1.val ⟨h,perm.mem_iff.mp member,rfl⟩
  change start.1.val≤h.1.val
  exact atK ▸ bound

theorem simple_path {n m : Nat} {out : Neighbors n m} {a b : Fin n}
    (somePath : ∃ xs,Trail out a xs b) : ∃ xs,Trail out a xs b ∧ (a::xs.map Prod.fst).Nodup := by
  let HasPath (k : Nat) := ∃ xs,Trail out a xs b ∧ xs.length=k
  have someLength : ∃ k,HasPath k := by
    obtain ⟨xs,path⟩ := somePath
    exact ⟨xs.length,xs,path,rfl⟩
  obtain ⟨k,⟨xs,path,len⟩,bound⟩ := least_nat someLength
  refine ⟨xs,path,List.nodup_cons.mpr ⟨?_,?_⟩⟩
  · intro found
    obtain ⟨hop,present,back⟩ := List.mem_map.mp found
    obtain ⟨before,after,parts⟩ := List.append_of_mem present
    rw [parts] at path len
    obtain ⟨_,_,late⟩ := split before (hop::after) path
    cases late with
    | step edge tail =>
      have newPath : Trail out a after b := back ▸ tail
      have contradiction := bound after.length ⟨after,newPath,rfl⟩
      simp only [List.length_append,List.length_cons] at len
      omega
  · apply Classical.byContradiction
    intro repeated
    obtain ⟨_,first,rest,_,shorter,more,_,lengths⟩ := split_repeat path repeated
    have contradiction := bound rest.length ⟨rest,shorter,rfl⟩
    omega

theorem closed_of_rooted {n m : Nat} (out : Neighbors n m) (qualify : Nat → Prop) :
    Rooted out qualify → ClosedWith out qualify := by
  rintro ⟨p,h,good,edge,closed,length⟩
  have trace := (reverse_chain out p.anchor p.hops).mp good.1
  have ending : Trail out (tip p) [h] p.anchor := closed ▸ Trail.step edge (Trail.nil h.1)
  exact ⟨p.anchor,p.hops.reverse++[h],append trace ending,by simpa [List.length_append] using length⟩

def Loopless {n m : Nat} (out : Neighbors n m) : Prop := ∀ a h,h∈out a → h.1≠a

theorem rooted_length {n m : Nat} {out : Neighbors n m} (clean : Loopless out)
    {p : Prefix n m} {h : Hop n m} (close : h∈out (tip p)) (back : h.1=p.anchor) :
    2≤p.hops.length+1 := by
  by_cases empty : p.hops=[]
  · have atRoot : tip p=p.anchor := by simp [tip,empty]
    exact (clean _ _ close (back.trans atRoot.symm)).elim
  · have positive : 0<p.hops.length := List.length_pos_iff.mpr empty
    omega

theorem positive_split (a b : Nat) (left : 0<a) (_ : 0<b) (_ : 0<a+b) : 0<a ∨ 0<b :=
  Or.inl left

theorem odd_positive (k : Nat) (odd : k%2≠0) : 0<k := by omega

theorem odd_split (a b : Nat) (_ : 0<a) (_ : 0<b) (odd : (a+b)%2≠0) : a%2≠0 ∨ b%2≠0 := by
  omega

end NPFormal.DeletionSimpleCycle
