import PackFourMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

namespace Five

/-- One base-six digit per external edge, selecting its supplied
    endpoint. The degree constraints determine the private endpoints. -/
def join (r : Row) (i : Nat) (c : Color) :=
  stripe (List.range 6) (6^5) (fun u => base r u != c) (6^i)

def look (r : Row) (i : Nat) (c : Color) : Nat :=
  if c=0 then join r i 0 else if c=1 then join r i 1 else join r i 2

def pass (r : Row) (f : Word) (xs : List Nat) (i : Nat) :=
  match xs[i]? with
  | none => ones (6^5)
  | some v => look r i (f v)

def mask (xs : List Nat) (r : Row) (f : Word) : Nat :=
  pass r f xs 0 &&& pass r f xs 1 &&& pass r f xs 2 &&& pass r f xs 3 &&& pass r f xs 4

/-- Compute bit sets for at least one, two and three completions. -/
def roll (xs : List Nat) (r : Row) (ws : List Word) : Nat × Nat × Nat :=
  ws.foldr (fun w z =>
    let m := mask xs r w
    (z.1 ||| m, z.2.1 ||| (z.1 &&& m), z.2.2 ||| (z.2.1 &&& m))) (0,0,0)

def cap (xs : List Nat) (g : Graph) (r : Row) :=
  roll xs r (inventory (slots 5) g reject)

def both (xs : List Nat) (g : Graph) (b : Row) : Nat :=
  let many := (rows.filter (· != b)).foldr (fun r z => (cap xs g r).2.2 &&& z) (ones (6^5))
  let few := (rows.filter (· != b)).foldr (fun r z =>
    (((cap xs g r).1 ^^^ (cap xs g r).2.2) &&& z)) (ones (6^5))
  many ||| few

def noMatch (xs : List Nat) (g : Graph) (b : Row) :=
  both xs g b &&& (cap xs g b).1 == both xs g b

def good (xs : List Nat) (g : Graph) :=
  noMatch xs g (false,false,false) && noMatch xs g (false,false,true)

def positions (g : Graph) (extra : Nat) : List Nat :=
  (slots 5).flatMap (fun v =>
    List.replicate ((if v=extra then 4 else 3) - degree g v) v)

def caseOk (g : Graph) (extra : Nat) (n : Nat) : Bool :=
  let xs := positions g extra
  if xs.length == n then good xs g else true

def check (g : Graph) : Bool :=
  if g.length == 5 then caseOk g 0 5
  else if g.length == 6 then (slots 5).all (fun v => caseOk g v 4)
  else true

def links5 : Graph := [(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]

def front : Graph := [(6,7),(6,8),(6,9),(6,10),(7,8),(7,9)]
def rear : Graph := [(7,10),(8,9),(8,10),(9,10)]

def sectionOk (p : Graph) := (subsets rear).all (fun s => check (p++s))

end Five
end TernaryColor.Packed
