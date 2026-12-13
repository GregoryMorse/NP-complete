import AliasCosts
import AliasTags
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

namespace NaeAliasesProbe
open NPFormal NPFormal.TripleBridge NPFormal.NaeAliases NPFormal.PositiveNaeWitnesses Lean

def view (p : Input) : Json :=
  toJson (p.n,p.tape.map fun t => t.literals.map fun l => (l.index.val + 1,l.positive))

def result (p : Input) : Json := Id.run do
  let s : Signed.Instance := ⟨p,rfl⟩
  let e := (reduction false).witnesses s
  let u := divided.witnesses s
  let mut words := #[]
  for i in [:2^p.n] do
    let x := fun j : Fin p.n => i.testBit j.val
    if h : accepts .nae p x = true then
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
  return Json.arr #[view ((reduction false).map s).val,view (divided.map s).val,Json.arr words]


def pinned (p : Input) : Json := Id.run do
  let s : (sourceProblem .normalizedNae).Instance := ⟨p,rfl⟩
  let e := (reduction true).witnesses s
  let mut pairs := #[]
  for i in [:2^p.n] do
    let x := fun j : Fin p.n => i.testBit j.val
    if h : accepts .normalizedNae p x = true then
      let w : Solutions (sourceProblem .normalizedNae) s := ⟨x,h⟩
      let y := e.encode w
      pairs := pairs.push (Json.arr #[toJson (List.ofFn x),toJson (List.ofFn y.val),
        toJson (List.ofFn (e.decode y).val)])
  return Json.arr #[view ((reduction true).map s).val,Json.arr pairs]

def probe (p : Input) : IO Unit := IO.println (Json.arr #[result p,pinned p]).compress
end NaeAliasesProbe
