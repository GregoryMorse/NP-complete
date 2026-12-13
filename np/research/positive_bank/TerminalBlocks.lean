import TerminalChoice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000

namespace PositiveBank.Orientation
open NPFormal.TripleBridge
abbrev Aux := Bool × Bool × Bool × Bool × Bool

/-- Order the exceptional port first, with the others cyclically next. -/
def rotate (m v : Mask) : Mask :=
  if m.2.1 == m.2.2 then v
  else if m.2.2 == m.1 then (v.2.1,v.2.2,v.1)
  else (v.2.2,v.1,v.2.1)

def invert (m v : Mask) : Mask :=
  (changeBit m.1 v.1,changeBit m.2.1 v.2.1,changeBit m.2.2 v.2.2)

def high (m : Mask) := !(rotate m m).1

def sat (v : Mask) := v.1 || v.2.1 || v.2.2

theorem signs : ∀ (one a b c x y z : Bool),
    let m := (a,b,c)
    let v := (x,y,z)
    let u := rotate m v
    allowed one m = true →
    sat u = sat v ∧ (one = true → high m = false) ∧
    rotate m (invert m v) = if high m then (u.1,!u.2.1,!u.2.2) else (!u.1,u.2.1,u.2.2) := by
  decide +kernel

/-- Evaluate the four positive rows on the three already signed ports. -/
def block (two : Bool) (ports : Mask) (aux : Aux) :=
  let (p,q,r) := ports
  let (a,b,c,d,e) := aux
  let R := truth true
  if two then R p a b && R q a c && R r b d && R a d e
  else R q a b && R r a c && R b c d && R a p e

def fill (two : Bool) (x y z : Bool) : Aux :=
  if two then
    let a := !x && !z
    let b := !x && z
    let d := z && !b
    (a,b,y && !a,d,!(a || d))
  else
    let a := !(y || z)
    let b := !a && !y
    let c := !a && !z
    (a,b,c,!(b || c),!a && x)

theorem one_lift : ∀ two x y z a b c d e : Bool,
    let h := (a,b,c,d,e)
    let u := if two then (x,!y,!z) else (!x,y,z)
    block two u h = true ↔ (x || y || z) = true ∧ h = fill two x y z := by
  decide +kernel

theorem local_exact (one : Bool) (m v : Mask) (ok : allowed one m = true) (h : Aux) :
    let u := rotate m v
    block (high m) (rotate m (invert m v)) h = true ↔
      sat v = true ∧ h = fill (high m) u.1 u.2.1 u.2.2 := by
  have law := signs one m.1 m.2.1 m.2.2 v.1 v.2.1 v.2.2 ok
  have congr : sat (rotate m v) = sat v := law.1
  dsimp only
  rw [← congr]
  rw [show rotate m (invert m v) = _ from law.2.2]
  exact one_lift _ _ _ _ _ _ _ _ _

end PositiveBank.Orientation
