import BankMinimum
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace PositiveBank
open NPFormal NPFormal.TripleBridge Lean

def view (p : Input) : Json :=
  toJson (p.n,p.tape.map fun t => t.literals.map fun l => (l.index.val + 1,l.positive))

def result (p : Input) : Json := Id.run do
  let s : Signed.Instance := ⟨p,rfl⟩
  let e := compact.witnesses s
  let u := divided.witnesses s
  let mut words := #[]
  for i in [:2^p.n] do
    let x := fun j : Fin p.n => i.testBit j.val
    if h : accepts .exactOne p x = true then
      let w : Solutions Signed s := ⟨x,h⟩
      let y := e.encode w
      let mut pairs := #[]
      for t in ([0,1] : List (Fin 2)) do
        let z := u.decode (w,t)
        let back := u.encode z
        pairs := pairs.push (Json.arr #[toJson (List.ofFn z.val),
          toJson (List.ofFn back.1.val),toJson back.2.val])
      words := words.push (Json.arr #[toJson (List.ofFn x),toJson (List.ofFn y.val),
        toJson (List.ofFn (e.decode y).val),Json.arr pairs])
  return Json.arr #[view (compact.map s).val,view (divided.map s).val,Json.arr words]

def probe (p : Input) : IO Unit := IO.println (result p).compress

def alphabet (n : Nat) : List (Literal n) :=
  (List.finRange n).reverse.map (fun i => ⟨i,false⟩) ++
  (List.finRange n).map (fun i => ⟨i,true⟩)

def casesFor (n : Nat) (pairs : Bool) (start stop : Nat) : IO Unit := do
  let a := alphabet n
  let triples := a.flatMap fun i => a.flatMap fun j =>
    a.map fun k => (⟨i,j,k⟩ : Triple n)
  for c in (triples.drop start).take (stop-start) do
    if pairs then
      for d in triples do
        probe ⟨n,[c,d]⟩
    else
      probe ⟨n,[c]⟩

end PositiveBank
