import TileCodec
import TileShort
import TileStrict
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal LocalTupleClauses FiniteRegions
variable {n : Nat}
structure Cost where
  rows : Nat
  cols : Nat
  marks : Nat

def Cost.le (a b : Cost) := a.rows≤b.rows ∧ a.cols≤b.cols ∧ a.marks≤b.marks
def Cost.plus (a b : Cost) : Cost := ⟨a.rows+b.rows,a.cols+b.cols,a.marks+b.marks⟩
def Cost.tagged (a : Cost) (t : Bool) : Cost := ⟨a.rows+bit t,a.cols,a.marks⟩

def price (e : Bool) (d : Nat) : Cost :=
  ⟨amount e d,if d=3 then if e then 4 else 3 else 1,
    match d with
    | 1 => 1
    | 2 => 3
    | 3 => if e then 12 else 9
    | _ => 0⟩

def sideMarks (s : Projection n) (g : W → Bool) :=
  ((List.finRange n).filter (fun i => g (s.p i))).length

def baseMarks (s : Projection n) := 3+sideMarks s Prod.fst+
    sideMarks s (fun t => t.2.1)+sideMarks s (fun t => t.2.2)

theorem nine (s : Projection n) : 9≤baseMarks s := by
  have two (g : W → Bool) (m : g∈[Prod.fst, fun t : W => t.2.1, fun t : W => t.2.2]) :
      2≤sideMarks s g := by
    obtain ⟨i,j,ne,a,b⟩ := s.split g m
    have nd : [i,j].Nodup := by simp [ne]
    apply nd.length_le_of_subset
    intro k h
    simp at h
    rcases h with rfl|rfl <;> simp [a,b]
  have := two Prod.fst (by simp)
  have := two (fun t => t.2.1) (by simp)
  have := two (fun t => t.2.2) (by simp)
  unfold baseMarks; omega

/-- Each source clause has its own columns and private helper rows.
A local tag may have any uniform multiplicity of at least two. -/
inductive Bid (e : Bool) : Nat → Bool → Cost → Prop where
  | empty : Bid e 0 false ⟨0,1,0⟩
  | unit {m : Nat} (cs : List (List (Contact m))) (t : Bool)
      (law : ∀ x,(∃ w,tests cs (x,false,false) w) ↔ x=true)
      (many : t=true → ∃ a b : Mask m,a≠b) :
      Bid e 1 t ⟨m,cs.length,mass cs List.length⟩
  | pair {m : Nat} (cs : List (List (Contact m))) (t : Bool)
      (law : ∀ x y,(∃ w,tests cs (x,y,false) w) ↔ (x || y)=true)
      (many : t=true → ∀ u∈[A,B,AB],∃ a b,tests cs u a ∧ tests cs u b ∧ a≠b) :
      Bid e 2 t ⟨m,cs.length,mass cs List.length⟩
  | triple {m : Nat} (s : Projection m) (cs : List (List (Contact m))) (t : Bool)
      (law : ∀ u w,s.ok u w ↔ localLaw s.p cs u w)
      (arity : ∀ c∈cs,3≤c.length)
      (unique : e=true → t=false → s.unique)
      (many : t=true → e=true ∧ ∃ k,2≤k ∧ s.uniform k) :
      Bid e 3 t ⟨m,3+cs.length,baseMarks s+mass cs List.length⟩

theorem lower {e t : Bool} {d : Nat} {b : Cost} (h : Bid e d t b) :
    ((price e d).tagged t).le b := by
  cases h with
  | empty => simp [Cost.tagged,Cost.le,price,amount,bit]
  | @unit m cs t law many =>
    obtain ⟨l,r⟩ := unitLower _ law
    have rows : bit t≤m := by
      cases t
      · exact Nat.zero_le _
      obtain ⟨a,b,ne⟩ := many rfl
      by_cases h : 1≤m
      · exact h
      exact (ne (funext fun i => by have := i.isLt; omega)).elim
    exact ⟨by simpa [Cost.tagged,price,amount] using rows,l,r⟩
  | @pair m cs t law many =>
    obtain ⟨a,l,r⟩ := binaryLower _ law
    refine ⟨?_,l,r⟩
    cases t
    · exact a
    exact binaryStrict _ law (many rfl)
  | @triple m s cs t law arity uniq many =>
    have cost := nine s
    have bare (nil : cs=[]) (u : W) (w : Mask m) (fit : covers s.p u w) : s.ok u w :=
      (law u w).mpr ⟨fit,by simp [nil]⟩
    have fee (ne : cs≠[]) : 1≤cs.length ∧ 3≤mass cs List.length := by
      cases cs with
      | nil => contradiction
      | cons c xs =>
        change 1≤xs.length+1 ∧ 3≤c.length+mass xs List.length
        have := arity c (by simp)
        omega
    cases t
    · cases e
      · exact ⟨s.decisionRows,Nat.le_add_right _ _,Nat.le_trans cost (Nat.le_add_right _ _)⟩
      have u := uniq rfl rfl
      obtain ⟨len,marks⟩ := fee (fun h => s.extra u (bare h))
      exact ⟨s.exactRows u,Nat.add_le_add (Nat.le_refl 3) len,Nat.add_le_add cost marks⟩
    · obtain ⟨rfl,k,gt,u⟩ := many rfl
      obtain ⟨len,marks⟩ := fee (fun h => s.strictExtra u (bare h))
      exact ⟨s.strictRows u gt,Nat.add_le_add (Nat.le_refl 3) len,Nat.add_le_add cost marks⟩

def bill (e : Bool) : List (Row n) → Cost
  | [] => ⟨0,0,0⟩
  | r::rs => (price e r.length).plus (bill e rs)

theorem layout (e : Bool) (j : Nat) (rs : List (Row n)) :
    bill e rs=⟨slots e rs,(make e j rs).length,mass (make e j rs) List.length⟩ := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    rw [bill,make,ih (j+amount e r.length)]
    match r with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ =>
      cases e <;> simp [block,slots,price,Cost.plus,mass,amount,List.sum_append] <;> omega

def base (n : Nat) : Cost := ⟨2*n,n,2*n⟩
def measure (p : IndexedExactCover.Instance) : Cost := ⟨p.rows,p.elements,IndexedExactCover.incidences p⟩

theorem attained (p : Input) (e t : Bool) : measure (emit p e t)=
    ((base p.val.n).plus (bill e (clauses p.val))).tagged t := by
  rw [measure,emit,entries _ _ (allClean p e t),layout e (2*p.val.n)]
  simp [matrix,base,rows,cols,markers,Cost.plus,Cost.tagged,mass,List.sum_append,
    List.map_const',List.sum_replicate_nat,Function.comp_def,Nat.mul_comm]

inductive Portfolio (e : Bool) : List (Row n) → Bool → Cost → Prop where
  | fixed : Portfolio e [] false ⟨0,0,0⟩
  | tag (r : Nat) (c i : Nat) (positive : 1≤r) : Portfolio e [] true ⟨r,c,i⟩
  | cons {r : Row n} {rs : List (Row n)} {x y : Bool} {a b : Cost} :
    Bid e r.length x a → Portfolio e rs y b → Portfolio e (r::rs) (x || y) (a.plus b)

theorem aggregate {e t : Bool} {rs : List (Row n)} {b : Cost} (rival : Portfolio e rs t b) :
    ((bill e rs).tagged t).le b := by
  induction rival with
  | fixed => simp [bill,Cost.tagged,Cost.le,bit]
  | tag r c i h => exact ⟨h,Nat.zero_le _,Nat.zero_le _⟩
  | @cons r rs x y a b h _ ih =>
    have l := lower h
    simp only [bill,Cost.tagged,Cost.le,Cost.plus] at l ih ⊢
    have le : bit (x||y)≤bit x+bit y := by cases x <;> cases y <;> decide
    omega

theorem minimum (p : Input) (e t : Bool) (b : Cost)
    (rival : Portfolio e (clauses p.val) t b) :
    (measure (emit p e t)).le ((base p.val.n).plus b) := by
  rw [attained]
  have := aggregate rival
  simp only [Cost.le,Cost.plus,Cost.tagged] at *
  omega

end CoverTiles
