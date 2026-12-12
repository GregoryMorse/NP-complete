import CutWords
import Incidence
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

namespace DeletionChoices
open Lean NPFormal.DeletionCycleSearch

def probe (k : Kind) (a : Nat) (s : Bool) : IO Unit := do
  let g := family k
  let rs := plan g a s
  let d := factor g a s
  let blocks := rs.map fun r =>
    let part := gadget k r
    Json.arr #[toJson part.n,toJson (part.es.map fun e => [e.1.val,e.2.val])]
  let mut words : Array Json := #[]
  if a ≤ 7 then
    for i in [:2^a] do
      let w := fun j : Fin a => Nat.testBit i j.val
      for t in List.finRange d do
        let y := (codec k a s).encode (w,t)
        let back := (codec k a s).decode y
        words := words.push (Json.arr #[toJson y.val,toJson (List.ofFn back.1),toJson back.2.val])
  IO.println (Json.arr #[toJson rs,toJson d,toJson blocks,toJson words]).compress

end DeletionChoices
