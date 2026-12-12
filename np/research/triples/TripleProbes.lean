import TripleMinimum
import NPFormal.Testing.CSPRouteProbes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TripleProbes
open Lean CSPRouteProbes TripleBridge

private def parseLiteral (n : Nat) (x : Int) : Except String (Literal n) :=
  if h : x.natAbs > 0 ∧ x.natAbs ≤ n then
    .ok ⟨⟨x.natAbs - 1, by omega⟩, decide (x > 0)⟩
  else .error "literal outside the declarations"

private def parseTriple (n : Nat) : List Int → Except String (Triple n)
  | [a,b,c] => return ⟨← parseLiteral n a, ← parseLiteral n b, ← parseLiteral n c⟩
  | _ => .error "a triple must have three literal occurrences"

private def parse (kind : Kind) (payload : Nat × List (List Int)) :
    Except String (sourceProblem kind).Instance := do
  let tape ← payload.2.mapM (parseTriple payload.1)
  let p : Input := ⟨payload.1,tape⟩
  if h : kind.wellFormed p = true then return ⟨p,h⟩
  else throw "triple outside its relation"

def kindName : Kind → String
  | .exactOne => "1-in-3sat"
  | .positiveExactOne => "positive-1-in-3sat"
  | .nae => "nae-3sat"
  | .positiveNae => "positive-nae-3sat"
  | .normalizedNae => "normalized-nae-3sat"
  | .normalizedPositiveNae => "normalized-positive-nae-3sat"

private def k5 (signed : Bool) : List (List Int) :=
  supports.zipIdx |>.map (fun (t,i) => (t.reverse.map (fun v =>
    let x := Int.ofNat (v + 1)
    if signed && i % 2 = 1 then -x else x)))

def ordinaryCases (kind : Kind) : List (Nat × List (List Int)) :=
  [(0,[]),(3,[if kind.positive then [1,2,3] else [1,-2,3]])]

def directCases (kind : Kind) : List (Nat × List (List Int)) :=
  ordinaryCases kind ++ [(2,[]),(4,[[2,3,4],[2,3,4]])] ++
  (if kind.positive && !kind.exact then []
   else [(1,[[1,1,1]]),(2,[[1,1,2]])]) ++
  (if kind.positive then [] else [(2,[[1,-1,2]]),(1,[[1,-1,1]])]) ++
  (if kind.exact then [] else [(5,k5 (!kind.positive)),(5,(k5 (!kind.positive)).drop 1)])

def data (kind : Kind) (p : Input) : Json := Json.mkObj [
  ("n", toJson p.n), ("kind", toJson (kindName kind)),
  ("clauses", toJson (p.tape.map (fun t => t.literals.map (fun a =>
    let i := Int.ofNat (a.index.val + 1)
    if a.positive then i else -i))))]

def view (kind : Kind) (direct : Bool) : View (sourceProblem kind) :=
  ofBoolean {
    width p := p.val.n
    accepts p := accepts kind p.val
    models p := WitnessEquiv.refl (Solutions (sourceProblem kind) p)
    data p := data kind p.val
    samples := match (if direct then directCases kind else ordinaryCases kind).mapM (parse kind) with
      | .ok ps => ps
      | .error msg => panic! msg
  }

end NPFormal.TripleProbes
