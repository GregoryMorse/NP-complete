import CompactMinimum
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

open Lean

def report (p : Input) (d : Mode) : Json := Id.run do
  let q := target p d
  let edges := q.rows.map fun e => [e.1.val,e.2.1.val,e.2.2.val]
  let mut pairs := #[]
  for i in [:2^p.n] do
    let w : Assignment p := fun j => i.testBit j.val
    if TripleBridge.accepts .exactOne p w then
      for t in (if d == .strict then [false,true] else [false]) do
        let y := pack p d w t
        pairs := pairs.push (Json.arr #[toJson (List.ofFn y),toJson (List.ofFn (decode p d y)),
          toJson (digit p d y).toNat])
  return Json.arr #[toJson q.q,toJson edges,Json.arr pairs]

def probe (p : Input) : IO Unit := do
  IO.println (Json.arr #[report p .decision,report p .exact,report p .strict]).compress

/-- All signed ordered two-clause tapes on a two-variable alphabet. -/
def alphabet (positive : Bool) : List (Literal 2) :=
  if positive then [⟨0,true⟩,⟨1,true⟩] else [⟨0,true⟩,⟨0,false⟩,⟨1,true⟩,⟨1,false⟩]

def pairs (positive : Bool) (start stop : Nat) : IO Unit := do
  let a := alphabet positive
  let triples := a.flatMap fun i => a.flatMap fun j =>
    a.map fun k => (⟨i,j,k⟩ : TripleBridge.Triple 2)
  for c in (triples.drop start).take (stop-start) do
    for d in triples do
      probe ⟨2,[c,d]⟩

end MatchingChoices
