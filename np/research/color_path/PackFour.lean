import TerminalInventory
import PackBits
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

/-- All contact patterns that can occur on one of four private
    vertices. PackContacts proves completeness of this list. -/
def ext : List (List Nat) :=
  let lits := [[],[3],[4],[5],[3,4],[3,5],[4,5],[3,4,5]]
  lits ++ lits.map (0 :: ·) ++ lits.map (1 :: ·) ++ [[2],[2,3],[2,4],[2,5]]

def k := ext.length

def column (p : List Nat → Bool) (i : Nat) := stripe ext (k^4) p (k^i)
def avail (r : Row) (i : Nat) (c : Color) :=
  column (fun t => t.all (fun j => base r j != c)) i

def lookup (r : Row) (i : Nat) (c : Color) :=
  if c=0 then avail r i 0 else if c=1 then avail r i 1 else avail r i 2

def space (r : Row) (w : Word) : Nat :=
  lookup r 0 (w 6) &&& lookup r 1 (w 7) &&& lookup r 2 (w 8) &&& lookup r 3 (w 9)

/-- Bit sets for at least one and at least two private completions. -/
def covered (g : Graph) (r : Row) : Nat × Nat :=
  (inventory fourNodes g reject).foldr (fun w z =>
    let m := space r w
    (z.1 ||| m, z.2 ||| (z.1 &&& m))) (0,0)

def must (g : Graph) (b : Row) : Nat :=
  (rows.filter (· != b)).foldr (fun r z => (covered g r).2 &&& z) (ones (k^4))

def meets (i j : Nat) := column (fun t => t.length == j) i
/-- Bound the total number of contacts at the first i private vertices. -/
def budget : Nat → Nat → Nat
 | 0,_ => ones (k^4)
 | i+1,cap => (List.range 5).foldr (fun j z =>
    if j ≤ cap then (meets i j &&& budget i (cap-j)) ||| z else z) 0

def singles (g : Graph) (b : Row) : Nat :=
  (rows.filter (· != b)).foldr (fun r z =>
    (((covered g r).1 ^^^ (covered g r).2) &&& z)) (ones (k^4))

def ok (g : Graph) (b : Row) : Bool :=
  let strict := must g b
  let exacts := singles g b &&& budget 4 (10 - g.length)
  let c := strict ||| exacts
  c &&& (covered g b).1 == c

def check (g : Graph) := ok g (false,false,false) && ok g (false,false,true)

end TernaryColor.Packed
