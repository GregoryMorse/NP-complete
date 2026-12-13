import FiberMasks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

/-- Two signs for each of the four ports. Code 8 reads an internal signal.
A signal can depend arbitrarily on the private state, independently at
each of the nine positions. -/
abbrev Slot := Fin 9
structure Signal (W : Type) where
  slot : Slot
  inner : W → Bool

abbrev Row (W : Type) := Signal W × Signal W × Signal W

def input (i : Slot) (b : Bool) (x : Nat) : Bool :=
  if i.val=8 then b else x.testBit (i.val/2) != (i.val%2==1)

def bits (i : Slot) (b : Bool) : Nat :=
  match i.val with
  | 0 => 43690
  | 1 => 21845
  | 2 => 52428
  | 3 => 13107
  | 4 => 61680
  | 5 => 3855
  | 6 => 65280
  | 7 => 255
  | _ => if b then 65535 else 0

def unequal (a b c : Bool) := (a != b || a != c)
def mask (a b c : Nat) := (a ^^^ b) ||| (a ^^^ c)

theorem literalBits : ∀ (i : Slot) (b : Bool) (x : Fin 16),
    (bits i b).testBit x.val=input i b x.val := by decide

theorem maskBits (a b c : Nat) (i : Nat) :
    (mask a b c).testBit i = unequal (a.testBit i) (b.testBit i) (c.testBit i) := by
  simp only [mask,Nat.testBit_or,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

def choices (i : Slot) := if i.val=8 then [0,65535] else [bits i false]

theorem choice : ∀ (i : Slot) (b : Bool), bits i b∈choices i := by decide

def outputs (i j k : Slot) : List Nat :=
  (choices i).flatMap fun a => (choices j).flatMap fun b =>
    (choices k).map fun c => mask a b c

def covers (ms : List Nat) := (List.range' 1 14).all fun p => ms.any fun m => m.testBit p

def classified (i : Slot) := (List.finRange 9).all fun j => (List.finRange 9).all fun k =>
  let ms := outputs i j k
  !covers ms || (List.finRange 16).any fun s => ms.all fun m => decide (m∈masks s)

private theorem slot0 : classified 0=true := by decide
private theorem slot1 : classified 1=true := by decide
private theorem slot2 : classified 2=true := by decide
private theorem slot3 : classified 3=true := by decide
private theorem slot4 : classified 4=true := by decide
private theorem slot5 : classified 5=true := by decide
private theorem slot6 : classified 6=true := by decide
private theorem slot7 : classified 7=true := by decide
private theorem slot8 : classified 8=true := by decide

theorem classes (i j k : Slot) (ok : covers (outputs i j k)=true) :
    ∃ s : Shape,∀ m∈outputs i j k,m∈masks s := by
  have check : (List.finRange 9).all classified=true := by
    rw [show List.finRange 9=[0,1,2,3,4,5,6,7,8] by decide]
    simp only [List.all_cons,List.all_nil,slot0,slot1,slot2,slot3,slot4,slot5,slot6,slot7,slot8,Bool.and_true]
  have hi := List.all_eq_true.mp check i (List.mem_finRange _)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange _)
  have hk := List.all_eq_true.mp hj k (List.mem_finRange _)
  simp only [ok,Bool.not_true,Bool.false_or] at hk
  obtain ⟨s,_,h⟩ := List.any_eq_true.mp hk
  exact ⟨s,fun m seen => of_decide_eq_true (List.all_eq_true.mp h m seen)⟩

variable {W : Type}

def value (a : Signal W) (x : Nat) (w : W) := input a.slot (a.inner w) x

def row (r : Row W) (x : Nat) (w : W) :=
  unequal (value r.1 x w) (value r.2.1 x w) (value r.2.2 x w)

def response (r : Row W) (w : W) :=
  mask (bits r.1.slot (r.1.inner w)) (bits r.2.1.slot (r.2.1.inner w)) (bits r.2.2.slot (r.2.2.inner w))

theorem responseBit (r : Row W) (w : W) {x : Nat} (lt : x<16) :
    (response r w).testBit x=row r x w := by
  have h (i : Slot) (b : Bool) : (bits i b).testBit x=input i b x := literalBits i b ⟨x,lt⟩
  simp only [response,maskBits,h,row,value]

theorem inClass (r : Row W) (good : ∀ x : Nat,0<x → x<15 → ∃ w,row r x w=true) :
    ∃ s : Shape,∀ w,response r w∈masks s := by
  have mem (w : W) : response r w∈outputs r.1.slot r.2.1.slot r.2.2.slot :=
    List.mem_flatMap.mpr ⟨_,choice _ (r.1.inner w),List.mem_flatMap.mpr
      ⟨_,choice _ (r.2.1.inner w),List.mem_map.mpr ⟨_,choice _ (r.2.2.inner w),rfl⟩⟩⟩
  have ok : covers (outputs r.1.slot r.2.1.slot r.2.2.slot)=true := by
    apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_range'] at hx
    obtain ⟨w,hw⟩ := good x (by omega) (by omega)
    exact List.any_eq_true.mpr ⟨_,mem w,(responseBit r w (x:=x) (by omega)).trans hw⟩
  obtain ⟨s,h⟩ := classes _ _ _ ok
  exact ⟨s,fun w => h _ (mem w)⟩

end NaeFibers
