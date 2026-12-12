import PortChoice
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open PortSplice SelectorWalk

def oriented {n : Nat} (dir : Bool) (x : Fin n) : Fin n :=
  if dir then x else ⟨n-1-x.val,by have := x.isLt; omega⟩

theorem oriented_involutive {n : Nat} (dir : Bool) (x : Fin n) : oriented dir (oriented dir x)=x := by
  cases dir
  · apply Fin.ext
    change n-1-(n-1-x.val)=x.val
    have := x.isLt
    omega
  · rfl

theorem oriented_step {n : Nat} (dir : Bool) (a b : Fin n) (next : a.val+1=b.val) :
    orderedStep dir (oriented dir a).val (oriented dir b).val := by
  cases dir
  · change n-1-b.val+1=n-1-a.val
    have := b.isLt
    omega
  · exact next

def enterAt (d : Nat) (dir : Bool) : Fin (rowSize d) := if dir then left d else right d
def leaveAt (d : Nat) (dir : Bool) : Fin (rowSize d) := if dir then right d else left d

theorem oriented_first (d : Nat) (dir : Bool) : oriented dir (left d)=enterAt d dir := by
  cases dir <;> rfl

theorem oriented_last (d : Nat) (dir : Bool) : oriented dir (right d)=leaveAt d dir := by
  cases dir
  · apply Fin.ext
    change 3*d+2-1-(3*d+1)=0
    omega
  · rfl

theorem enterAt_end (d : Nat) (dir : Bool) : IsEnd (enterAt d dir) := by
  cases dir
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem leaveAt_end (d : Nat) (dir : Bool) : IsEnd (leaveAt d dir) := by
  cases dir
  · exact Or.inl rfl
  · exact Or.inr rfl

def rowWord {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) : List (Vertex width m) :=
  (List.finRange (rowSize (width j))).map (fun i => .row j (oriented (bits j) i))

theorem rowWord_len {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) :
    (rowWord (m:=m) (width:=width) bits j).length=rowSize (width j) := by simp [rowWord]

theorem rowWord_at {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) (i : Fin (rowSize (width j))) :
    (rowWord (m:=m) bits j)[i.val]'(by rw [rowWord_len]; exact i.isLt)=.row j (oriented (bits j) i) := by
  simp [rowWord]

theorem rowWord_nodup {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) :
    (rowWord (m:=m) (width:=width) bits j).Nodup := by
  refine (List.nodup_finRange _).map _ ?_
  intro i k different seen
  have val := eq_of_heq (Vertex.row.inj seen).2
  apply different
  simpa only [oriented_involutive] using congrArg (oriented (bits j)) val

theorem mem_rowWord {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) (v : Vertex width m) :
    v ∈ rowWord bits j ↔ ∃ x,v=.row j x := by
  constructor
  · intro inside
    obtain ⟨i,_,same⟩ := List.mem_map.mp inside
    exact ⟨oriented (bits j) i,same.symm⟩
  · rintro ⟨x,rfl⟩
    exact List.mem_map.mpr ⟨oriented (bits j) x,List.mem_finRange _,congrArg (Vertex.row _) (oriented_involutive _ _)⟩

theorem Choice.enter_edge {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool}
    {bits : Fin r → Bool} (choice : Choice t mandatory bits) (j : Fin r) :
    link (Arc t mandatory) choice.via (.spine j.castSucc) (.row j (enterAt _ (bits j))) := by
  unfold link
  rw [choice.via_spine]
  exact ⟨rfl,enterAt_end _ _⟩

theorem Choice.leave_edge {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool}
    {bits : Fin r → Bool} (choice : Choice t mandatory bits) (j : Fin r) :
    link (Arc t mandatory) choice.via (.row j (leaveAt _ (bits j))) (.spine j.succ) := by
  unfold link
  rw [choice.via_end _ _ (leaveAt_end _ _)]
  exact ⟨rfl,leaveAt_end _ _⟩

theorem Choice.row_walk {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool}
    {bits : Fin r → Bool} (choice : Choice t mandatory bits) (j : Fin r) :
    WalkBetween (link (Arc t mandatory) choice.via) (.spine j.castSucc) (rowWord bits j) (.spine j.succ) := by
  apply SelectorWalk.of_indexed
  let d := width j
  let n := rowSize d
  let w : List (Vertex width m) := .spine j.castSucc :: (rowWord bits j ++ [.spine j.succ])
  have hn : 2≤n := by unfold n rowSize; omega
  have size : w.length=n+2 := by simp [w,rowWord_len,n,d]
  have read (k : Fin n) :
      w[k.val+1]'(by rw [size]; have := k.isLt; omega)=.row j (oriented (bits j) k) := by
    have fit : k.val<(rowWord (m:=m) (width:=width) bits j).length := by simpa only [rowWord_len] using k.isLt
    change (rowWord (m:=m) (width:=width) bits j ++ _)[k.val]'_=_
    rw [List.getElem_append_left fit,rowWord_at]
  intro i hi
  change i+1<w.length at hi
  rw [size] at hi
  change link (Arc t mandatory) choice.via (w[i]'(by rw [size]; omega)) (w[i+1]'(by rw [size]; omega))
  by_cases atStart : i=0
  · subst i
    have first : w[0+1]'(by rw [size]; omega)=.row j (oriented (bits j) (left d)) := read (left d)
    rw [first,oriented_first]
    exact choice.enter_edge j
  · by_cases atEnd : i=n
    · subst i
      have tail : w[n+1]'(by rw [size]; omega)=.spine j.succ := by
        have rowLen : (rowWord (m:=m) (width:=width) bits j).length=n := rowWord_len bits j
        change (rowWord (m:=m) (width:=width) bits j ++ [.spine j.succ])[n]'_=_
        simp only [List.getElem_append_right (show (rowWord (m:=m) (width:=width) bits j).length≤n
          from Nat.le_of_eq rowLen),rowLen,Nat.sub_self,List.getElem_cons_zero]
      have lastIndex : n=(right d).val+1 := rfl
      have source : w[n]'(by rw [size]; omega)=.row j (leaveAt d (bits j)) := by
        simpa only [← lastIndex,oriented_last] using read (right d)
      rw [source,tail]
      exact choice.leave_edge j
    · let k : Fin n := ⟨i-1,by omega⟩
      let a : Fin n := ⟨i,by omega⟩
      have idx : k.val+1=i := by change i-1+1=i; omega
      rw [show w[i]'(by rw [size]; omega)=.row j (oriented (bits j) k) by simpa only [idx] using read k]
      have next : w[i+1]'(by rw [size]; omega)=.row j (oriented (bits j) a) := read a
      rw [next]
      exact choice.row_step j _ _ (oriented_step _ _ _ idx)

end NPFormal.PortGraph
