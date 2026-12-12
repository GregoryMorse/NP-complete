import PortBaseWord
import PortCodec
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open PortSplice

def Joined {V : Type} (a b : V) (xs : List V) : Prop :=
  ∃ pre post,xs=pre ++ a :: b :: post

theorem Joined.prepend {V : Type} {a b : V} {xs : List V} (h : Joined a b xs) (pre : List V) :
    Joined a b (pre++xs) := by
  obtain ⟨left,right,rfl⟩ := h
  exact ⟨pre++left,right,by rw [List.append_assoc]⟩

theorem Joined.map {V W : Type} {a b : V} {xs : List V} (h : Joined a b xs) (f : V → W) :
    Joined (f a) (f b) (xs.map f) := by
  obtain ⟨left,right,rfl⟩ := h
  exact ⟨left.map f,right.map f,by simp⟩

theorem insert_append {V : Type} (via : V → Option V) (xs ys : List V) :
    insert via (xs++ys)=insert via xs ++ insert via ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,PortSplice.insert,ih,List.append_assoc]

theorem Joined.insert {V : Type} {a b : V} {xs : List V} (h : Joined a b xs) (via : V → Option V)
    (skip : via a=none) : Joined a b (PortSplice.insert via xs) := by
  obtain ⟨left,right,rfl⟩ := h
  refine ⟨PortSplice.insert via left,(via b).toList ++ PortSplice.insert via right,?_⟩
  simp only [insert_append,PortSplice.insert,skip,Option.toList_none,List.nil_append]

theorem rowWord_first {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) :
    ∃ tail,rowWord (m:=m) bits j=.row j (enterAt (width j) (bits j)) :: tail := by
  generalize eq : rowWord (m:=m) (width:=width) bits j = path
  cases path with
  | nil =>
    have len := rowWord_len (width:=width) (m:=m) bits j
    rw [eq] at len
    simp only [List.length_nil,rowSize] at len
    omega
  | cons h tail =>
    have first := rowWord_at (m:=m) bits j (left (width j))
    have first' : (rowWord (m:=m) bits j)[0]'(by rw [rowWord_len]; unfold rowSize; omega)=
        .row j (enterAt (width j) (bits j)) := by rwa [oriented_first] at first
    have seen := List.getElem?_eq_getElem (l:=rowWord (m:=m) (width:=width) bits j)
      (i:=0) (by rw [rowWord_len]; unfold rowSize; omega)
    have hEq : h = .row j (enterAt (width j) (bits j)) := by
      rw [first',eq] at seen
      exact Option.some.inj seen
    exact ⟨tail,congrArg (fun v => v::tail) hEq⟩

theorem entrance_suffix {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (k : Nat) (fits : k≤r)
    (j : Fin r) (room : r-k≤j.val) :
    Joined (.spine j.castSucc) (.row j (enterAt _ (bits j)))
      (.spine (startSpine r k) :: suffix (width:=width) (m:=m) bits k fits) := by
  induction k with
  | zero =>
    have := j.isLt
    omega
  | succ k ih =>
    let a := suffixRow fits
    by_cases first : j=a
    · subst j
      obtain ⟨tail,shape⟩ := rowWord_first (m:=m) (width:=width) bits a
      change Joined (.spine a.castSucc) (.row a (enterAt _ (bits a)))
        (.spine (startSpine r (k+1)) :: (rowWord bits a ++ .spine (startSpine r k) :: suffix bits k (by omega)))
      rw [shape]
      exact ⟨[],tail ++ .spine (startSpine r k) :: suffix bits k (by omega),rfl⟩
    · have diff : j.val≠r-(k+1) := fun same => first (Fin.ext same)
      have later : r-k≤j.val := by omega
      have next := ih (by omega) later
      exact next.prepend (.spine (startSpine r (k+1)) :: rowWord bits a)

theorem entrance_base {r m : Nat} {width : Fin r → Nat} (bits : Fin r → Bool) (j : Fin r) :
    Joined (.spine j.castSucc) (.row j (enterAt _ (bits j))) (baseWord (width:=width) (m:=m) bits) := by
  simpa only [baseWord,show startSpine r r=0 from Fin.ext (Nat.sub_self r)] using
    entrance_suffix (width:=width) (m:=m) bits r (Nat.le_refl r) j (by omega)

theorem joined_consecutive {n : Nat} {large : 2≤n} {adjacent : Fin n → Fin n → Bool}
    (s : PortCodec.Skeleton large adjacent) {u v : Fin n} (h : Joined u v s.word) : s.consecutive u v := by
  obtain ⟨a,b,seg⟩ := h
  have size := s.word_length
  have fit : a.length+1<n := by rw [seg,List.length_append,List.length_cons,List.length_cons] at size; omega
  let i : Fin n := ⟨a.length,by omega⟩
  have next : (HamiltonianMatrix.next i).val=a.length+1 := Nat.mod_eq_of_lt fit
  refine ⟨i,?_,?_⟩
  · have read : s.word[i.val]?=some u := by
      change s.word[a.length]?=some u
      simp [seg]
    rw [List.getElem?_eq_getElem (by rw [size]; exact i.isLt)] at read
    exact Option.some.inj read
  · have read : s.word[(HamiltonianMatrix.next i).val]?=some v := by
      simp [next,seg,show a.length≤a.length+1 by omega]
    rw [List.getElem?_eq_getElem (by rw [size]; exact (HamiltonianMatrix.next i).isLt)] at read
    exact Option.some.inj read

end NPFormal.PortGraph
