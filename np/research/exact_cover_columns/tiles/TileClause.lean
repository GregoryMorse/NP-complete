import TileMatrix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal
variable {n : Nat}
abbrev Row (n : Nat) := List (Literal n)

def port (a : Literal n) (b : Bool) := 2*a.index.val+bit (a.positive==b)

def coded (x : Mask n) (w : Bits) := ∀ i : Fin n,∀ b : Bool,w (2*i.val+bit b)=(x i==b)

theorem readPort (x : Mask n) (w : Bits) (h : coded x w) (a : Literal n) (b : Bool) :
    w (port a b)=(a.eval x==b) := by
  rw [port,h]
  unfold Literal.eval
  cases a.positive <;> cases b <;> cases x a.index <;> decide

def block (exactly : Bool) (j : Nat) : Row n → Cols
  | [a] => [[port a true]]
  | [a,b] => [[port a false,port b false,j]]
  | [a,b,c] =>
    if exactly then
      [[port b true,j,j+2],[port c true,j,j+3],[port a false,j,j+1],[port c false,j+2,j+4]]
    else
      [[port a true,j,j+2],[port b false,j,j+1],[port c false,j+2,j+3]]
  | _ => [[]]

def amount (exactly : Bool) : Nat → Nat
  | 2 => 1
  | 3 => if exactly then 5 else 4
  | _ => 0

def exactWord (x y z : Bool) :=
  let u := !y && !z
  let v := !y && z
  [u,x && !u,v,y && !z,z && !v]

def decisionWord (x y z : Bool) :=
  let u := !x && y
  let v := !x && !y && z
  [u,y && !u,v,z && !v]

def localBits (exactly : Bool) (x : Mask n) : Row n → List Bool
  | [a,b] => [a.eval x && b.eval x]
  | [a,b,c] => if exactly then exactWord (a.eval x) (b.eval x) (c.eval x)
               else decisionWord (a.eval x) (b.eval x) (c.eval x)
  | _ => []

def hot (r : Row n) (x : Mask n) := (r.any fun l => l.eval x)=true

theorem wordSize (e : Bool) (r : Row n) (x : Mask n) :
    (localBits e x r).length=amount e r.length := by
  match r with
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl
  | [_,_,_] => cases e <;> rfl

def check5 (x y z a b c d f : Bool) :=
  bit y+(bit a+bit c)=1 ∧ bit z+(bit a+bit d)=1 ∧
  bit (!x)+(bit a+bit b)=1 ∧ bit (!z)+(bit c+bit f)=1

def check4 (x y z a b c d : Bool) :=
  bit x+(bit a+bit c)=1 ∧ bit (!y)+(bit a+bit b)=1 ∧ bit (!z)+(bit c+bit d)=1

theorem five : ∀ x y z a b c d f : Bool,check5 x y z a b c d f ↔
    (x || y || z)=true ∧ [a,b,c,d,f]=exactWord x y z := by
  unfold check5
  decide +kernel

theorem four : ∀ x y z a b c d : Bool,
    (check4 x y z a b c d → (x || y || z)=true) ∧
    ((x || y || z)=true → [a,b,c,d]=decisionWord x y z → check4 x y z a b c d) := by
  unfold check4
  decide +kernel

theorem localCodec (e : Bool) (j : Nat) (r : Row n) (width : r.length≤3)
    (x : Mask n) (w : Bits) (h : coded x w) :
    (accepts (block e j r) w → hot r x ∧ (e=true → fits w j (localBits e x r))) ∧
    (hot r x → fits w j (localBits e x r) → accepts (block e j r) w) := by
  match r with
  | [] => simp [accepts,block,hot]
  | [a] =>
    simp [accepts,block,hot,localBits,fits,readPort x w h,bit]
  | [a,b] =>
    simp [accepts,block,hot,localBits,fits,readPort x w h]
    cases a.eval x <;> cases b.eval x <;> cases w j <;> cases e <;> decide
  | [a,b,c] =>
    cases e
    · have law := four (a.eval x) (b.eval x) (c.eval x) (w j) (w (j+1)) (w (j+2)) (w (j+3))
      simpa [check4,block,accepts,hot,localBits,decisionWord,fits,readPort x w h,
        Bool.or_assoc,or_assoc,Nat.add_assoc] using law
    · have law := five (a.eval x) (b.eval x) (c.eval x) (w j) (w (j+1)) (w (j+2)) (w (j+3)) (w (j+4))
      have both := And.intro law.mp (fun h g => law.mpr ⟨h,g⟩)
      simpa [check5,block,accepts,hot,localBits,exactWord,fits,readPort x w h,
        Bool.or_assoc,or_assoc,Nat.add_assoc] using both
  | _::_::_::_::_ => simp at width

theorem portSmall (a : Literal n) (b : Bool) : port a b<2*n := by
  unfold port bit
  split <;> omega

theorem blockClean (e : Bool) (j k : Nat) (r : Row n) (nd : (r.map Literal.index).Nodup)
    (start : 2*n≤j) (stop : j+amount e r.length≤k) : clean k (block e j r) := by
  have sm (a : Literal n) (b : Bool) : port a b<j := Nat.lt_of_lt_of_le (portSmall a b) start
  match r with
  | [] | _::_::_::_::_ => simp [clean,block]
  | [a] =>
    have := sm a true
    simp [clean,block]; omega
  | [a,b] =>
    have ab : port a false≠port b false := by
      simp at nd
      unfold port bit
      split <;> split <;> omega
    have := sm a false
    have := sm b false
    simp [clean,block,ab,amount] at *
    omega
  | [a,b,c] =>
    have := sm a true
    have := sm a false
    have := sm b true
    have := sm b false
    have := sm c true
    have := sm c false
    cases e <;> simp [clean,block,amount] at * <;> omega

end CoverTiles
