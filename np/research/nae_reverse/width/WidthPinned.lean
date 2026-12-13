import WidthAtoms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeWidth
open NPFormal FiniteRegions

variable {n : Nat} {W : Type}

variable {h : Nat}

def inv (x : Bits n) : Bits n := fun i => !(x i)

theorem invInv (x : Bits n) : inv (inv x)=x := by funext i; simp [inv]

def Signed : Atom n (Bits h) → Prop
  | .port .. => True
  | .hidden p => ∀ w,p (inv w) = !(p w)

def literal (i : Fin h) (t : Bool) : Atom n (Bits h) := .hidden (fun w => w i ^^ t)

theorem literalSigned (i : Fin h) (t : Bool) : Signed (literal (n:=n) i t) := by
  intro w
  simp only [inv]
  cases w i <;> cases t <;> rfl

def Ordinary (rs : List (Triple n (Bits h))) :=
  ∀ r∈rs,Signed r.1 ∧ Signed r.2.1 ∧ Signed r.2.2

theorem flipAtom (x : Bits n) (w : Bits h) (a : Atom n (Bits h)) (ok : Signed a) :
    value (inv x) (inv w) a = !value x w a := by
  cases a with
  | port i t => simp only [value,inv]; cases x i <;> cases t <;> rfl
  | hidden => exact ok w

theorem flipAccept (rs : List (Triple n (Bits h))) (ok : Ordinary rs)
    (x : Bits n) (w : Bits h) : accepts rs (inv x) (inv w)=accepts rs x w := by
  have neg (a b c : Bool) : nae (!a) (!b) (!c)=nae a b c := by
    cases a <;> cases b <;> cases c <;> rfl
  have eq (r : Triple n (Bits h)) (m : r∈rs) : eval (inv x) (inv w) r=eval x w r := by
    obtain ⟨a,b,c⟩ := ok r m
    simp only [eval,flipAtom _ _ _ a,flipAtom _ _ _ b,flipAtom _ _ _ c,neg]
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,List.all_eq_true]
  exact ⟨fun h r m => (eq r m).symm.trans (h r m),fun h r m => (eq r m).trans (h r m)⟩

def count (rs : List (Triple n (Bits h))) (x : Bits n) :=
  card (CanonicalColumns.columns h).values (accepts rs x)

theorem flipCount (rs : List (Triple n (Bits h))) (ok : Ordinary rs) (x : Bits n) :
    count rs (inv x)=count rs x := by
  let ws := CanonicalColumns.columns h
  let e : WitnessEquiv (Bits h) (Bits h) := ⟨inv,inv,invInv,invInv⟩
  have perm : ws.values.Perm (ws.values.map inv) :=
    (List.perm_ext_iff_of_nodup ws.nodup (ws.map e).nodup).mpr
      (fun w => ⟨fun _ => (ws.map e).complete w,fun _ => ws.complete w⟩)
  apply (perm.filter (accepts rs (inv x))).length_eq.trans
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  exact fun w _ => flipAccept rs ok x w

def pin (x : Bits n) : Bits (n+1) := Fin.cases false x
def positive (x : Bits n) := (List.finRange n).any x

theorem mixedPin (x : Bits n) : Mixed (pin x) ↔ positive x=true := by
  constructor
  · intro mix
    cases h : positive x with
    | true => rfl
    | false =>
      obtain ⟨i,j,ne⟩ := mix
      have empty (a : Fin n) : x a=false := by
        cases eq : x a with
        | false => rfl
        | true =>
          have : positive x=true := List.any_eq_true.mpr ⟨a,List.mem_finRange a,eq⟩
          exact this.symm.trans h
      have off (a : Fin (n+1)) : pin x a=false := by
        refine Fin.cases rfl (fun b => ?_) a
        simp [pin,empty]
      exact (ne ((off i).trans (off j).symm)).elim
  · intro on
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp on
    exact ⟨i.succ,0,by simp [pin,hi]⟩

theorem mixedInv (x : Bits n) : Mixed (inv x) ↔ Mixed x := by simp [Mixed,inv]

theorem phases (x : Bits (n+1)) : ∃ y : Bits n,x=pin y ∨ x=inv (pin y) := by
  cases f : x 0 with
  | false =>
    refine ⟨fun i => x i.succ,.inl ?_⟩
    funext j
    refine Fin.cases f (fun i => ?_) j
    simp [pin]
  | true =>
    refine ⟨fun i => !(x i.succ),.inr ?_⟩
    funext j
    refine Fin.cases f (fun i => ?_) j
    simp [pin,inv]

/-- The extra port is the fixed false reference. Any positive multiplier
per satisfying assignment is allowed, even with arbitrarily many helpers. -/
theorem pinned (wide : 3≤n) (rs : List (Triple (n+1) (Bits h))) (ok : Ordinary rs)
    (q : Nat) (pos : 0<q)
    (law : ∀ x : Bits n,count rs (pin x)=if positive x then q else 0) : n+1≤rs.length := by
  have pattern (x : Bits (n+1)) :
      (Mixed x ∧ count rs x=q) ∨ (¬Mixed x ∧ count rs x=0) := by
    obtain ⟨y,rfl|rfl⟩ := phases x <;>
      simp only [mixedInv,mixedPin,flipCount _ ok,law] <;> cases positive y <;> simp
  apply arbitrarySignals (by omega) rs (CanonicalColumns.columns h).values q pos
  · intro x w m pass
    rcases pattern x with yes|no
    · exact yes.1
    have low : 0<count rs x :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨m,pass⟩)
    exact (Nat.ne_of_gt low no.2).elim
  · intro x good
    exact ((pattern x).resolve_right (fun k => k.1 good)).2

theorem raw (wide : 3≤n) (rs : List (Triple (n+1) (Bits h))) (ok : Ordinary rs)
    (q : Nat) (pos : 0<q)
    (law : ∀ x : Bits n,count rs (pin x)+count rs (inv (pin x))=if positive x then q else 0) :
    2∣q ∧ n+1≤rs.length := by
  have yes : positive (fun _ : Fin n => true)=true :=
    List.any_eq_true.mpr ⟨⟨0,by omega⟩,List.mem_finRange _,rfl⟩
  have first := law (fun _ => true)
  rw [flipCount _ ok,yes] at first
  simp only [ite_true] at first
  refine ⟨⟨count rs (pin (fun _ => true)),by omega⟩,pinned wide rs ok (q/2) (by omega) ?_⟩
  intro x
  have h := law x
  rw [flipCount _ ok] at h
  cases hx : positive x <;> simp only [hx,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;> omega

end NaeWidth
