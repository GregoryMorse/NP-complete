import FiberMinimum
import NPFormal.CanonicalColumns
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

open FiniteRegions

/-- Prefix gates leave the last three formal arguments (at most) and
the reference. Bit 3 is the phase. Unused argument bits are ignored. -/
def want (n x : Nat) : Bool :=
  let phase := x.testBit 3
  (x.testBit 0 != phase) || (decide (2≤n) && (x.testBit 1 != phase)) ||
    (decide (3≤n) && (x.testBit 2 != phase))

structure Block where
  h : Nat
  rs : List (Row (Fin h → Bool))

def fiber (b : Block) (x : Nat) := count (CanonicalColumns.columns b.h).values b.rs x

/-- In counting mode the multiplier can be any positive natural.
Decision mode checks only whether the fiber is inhabited. -/
def Fits (fixed : Bool) (n : Nat) (b : Block) :=
  ∃ q : Nat,0<q ∧ ∀ x : Fin 16,
    if want n x.val then (if fixed then fiber b x.val=q else 0<fiber b x.val)
    else fiber b x.val=0

theorem fiberPos (b : Block) (x : Nat) :
    0<fiber b x ↔ ∃ w,test b.rs x w=true := by
  simp [fiber,count,card,List.length_pos_iff_exists_mem,(CanonicalColumns.columns b.h).complete]

theorem wideWant : ∀ x : Fin 16,want 3 x.val=true ↔ 0<x.val ∧ x.val<15 := by decide

theorem projectWide {fixed : Bool} {b : Block} (ok : Fits fixed 3 b) : Projects b.rs := by
  obtain ⟨q,pos,h⟩ := ok
  have off (x : Fin 16) (no : want 3 x.val=false) (w : Fin b.h → Bool) :
      test b.rs x.val w=false := by
    have low := h x
    simp [no] at low
    cases t : test b.rs x.val w with
    | false => rfl
    | true =>
      have := (fiberPos b _).mpr ⟨w,t⟩
      omega
  refine ⟨off 0 rfl,off 15 rfl,?_⟩
  intro x l u
  let i : Fin 16 := ⟨x,by omega⟩
  have atI := h i
  rw [ite_eq_left ((wideWant i).mpr ⟨l,u⟩)] at atI
  apply (fiberPos b i.val).mp
  split at atI <;> omega

theorem blockBound {fixed : Bool} {b : Block} {n : Nat} (ok : Fits fixed (min n 3) b) :
    (if 3≤n then 1 else 0)≤b.h ∧
    1+(if fixed then 3 else 1)*(if 3≤n then 1 else 0)≤b.rs.length := by
  split
  · next wide =>
    rw [Nat.min_eq_right wide] at ok
    have p := projectWide ok
    obtain ⟨w,v,diff⟩ := twoStates p
    have bit : 1≤b.h := by
      by_cases good : 1≤b.h
      · exact good
      exact False.elim (diff (funext fun i => False.elim (good (Nat.le_trans (Nat.succ_pos i.val) i.isLt))))
    refine ⟨bit,?_⟩
    cases fixed with
    | false => exact decisionBound p
    | true =>
      obtain ⟨q,pos,law⟩ := ok
      apply uniformBound p (CanonicalColumns.columns b.h).values q pos
      intro x l u
      let i : Fin 16 := ⟨x,by omega⟩
      have h := law i
      rw [ite_eq_left ((wideWant i).mpr ⟨l,u⟩)] at h
      exact h
  · obtain ⟨q,pos,law⟩ := ok
    have off := law 0
    have no : want (min n 3) (0 : Fin 16).val=false := by simp [want]
    simp only [no,Bool.false_eq_true,ite_false] at off
    have early : b.rs≠[] := by
      intro nil
      have := (fiberPos b 0).mpr ⟨fun _ => false,by simp [test,nil]⟩
      exact (Nat.ne_of_gt this) off
    exact ⟨Nat.zero_le _,by simp; have := List.length_pos_iff.mpr early; omega⟩

def port {h : Nat} (i : Slot) : Signal (Fin h → Bool) := ⟨i,fun _ => false⟩
def z (neg : Bool) : Signal (Fin 1 → Bool) := ⟨8,fun w => w 0 != neg⟩

def best (fixed : Bool) (n : Nat) : Block :=
  if 3≤n then
    ⟨1,[(port 0,port 2,z true)] ++
      (if fixed then [(port 1,z false,port 6),(port 3,z false,port 6)] else []) ++
      [(z false,port 4,port 6)]⟩
  else ⟨0,[(port 0,if 2≤n then port 2 else port 6,port 6)]⟩

theorem attained (fixed : Bool) (n : Nat) : Fits fixed (min n 3) (best fixed (min n 3)) := by
  refine ⟨1,by decide,?_⟩
  have cases' : min n 3=1 ∨ min n 3=2 ∨ min n 3=3 ∨ min n 3=0 := by omega
  rcases cases' with h|h|h|h <;> rw [h] <;> cases fixed <;> decide

theorem sizes (fixed : Bool) (n : Nat) :
    (best fixed (min n 3)).h + (n-3) = n-2 ∧
    (best fixed (min n 3)).rs.length + (if fixed then 3 else 1)*(n-3) =
       1+(if fixed then 3 else 1)*(n-2) := by
  have hx : ∀ i : Fin 4, (best fixed i.val).h = i.val-2 ∧
      (best fixed i.val).rs.length = 1+(if fixed then 3 else 1)*(i.val-2) := by
    cases fixed <;> decide
  obtain ⟨x,y⟩ := hx ⟨min n 3,by omega⟩
  change (best fixed (min n 3)).h = min n 3-2 at x
  change (best fixed (min n 3)).rs.length = 1+(if fixed then 3 else 1)*(min n 3-2) at y
  rw [y,x]
  cases fixed <;> simp <;> omega

/-- Number of private bits and number of triples in a complete clause.
For lengths above three we charge the prescribed first n-3 gate steps.
All remaining rows may read any private-state functions. -/
def Allowed (fixed : Bool) (n : Nat) (cost : Nat × Nat) :=
  ∃ b : Block,Fits fixed (min n 3) b ∧
    b.h+(n-3)≤cost.1 ∧ b.rs.length+(if fixed then 3 else 1)*(n-3)≤cost.2

def price (fixed : Bool) (n : Nat) := (n-2,1+(if fixed then 3 else 1)*(n-2))

theorem priceOK (fixed : Bool) (n : Nat) : Allowed fixed n (price fixed n) :=
  ⟨_,attained fixed n,Nat.le_of_eq (sizes fixed n).1,Nat.le_of_eq (sizes fixed n).2⟩

theorem priceMin {fixed : Bool} {n : Nat} {cost : Nat × Nat} (h : Allowed fixed n cost) :
    (price fixed n).1≤cost.1 ∧ (price fixed n).2≤cost.2 := by
  obtain ⟨b,h,x,y⟩ := h
  obtain ⟨l,u⟩ := blockBound h
  unfold price
  cases fixed <;> split at l <;> simp_all <;> omega

inductive Bank (fixed : Bool) : List Nat → List (Nat × Nat) → Prop
  | nil : Bank fixed [] []
  | cons {n : Nat} {c : Nat × Nat} {ns cs} :
      Allowed fixed n c → Bank fixed ns cs → Bank fixed (n::ns) (c::cs)

theorem bankMin {fixed : Bool} {ns : List Nat} {cs : List (Nat × Nat)}
    (ok : Bank fixed ns cs) :
    (ns.map (fun n => n-2)).sum ≤ (cs.map Prod.fst).sum ∧
    ns.length+(if fixed then 3 else 1)*(ns.map (fun n => n-2)).sum ≤ (cs.map Prod.snd).sum := by
  induction ok with
  | nil => simp
  | @cons n c _ _ h _ ih =>
    obtain ⟨a,b⟩ := priceMin h
    simp only [price] at a b
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

end NaeFibers
