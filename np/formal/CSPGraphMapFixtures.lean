import NPFormal.Testing.CSPRouteProbes
import NPFormal.GraphMap.OrderedGraphMap
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.FiniteDomainTables

private def vector {n m : Nat} (f : Fin n → Fin m) : List Nat :=
  List.ofFn (fun i => (f i).val)

private def sampleTags (factor : Nat) (good : 0<factor) : List (Fin factor) :=
  if factor≤120 then List.finRange factor else
    [⟨0,good⟩,⟨factor/2,by omega⟩,⟨factor-1,by omega⟩]

private def profile (p : CSPCNF.finiteProblem.Instance) : Json :=
  let mode := GraphMapRelations.Mode.homomorphism
  let original := p.val.val
  let exact := OrderedGraphMap.finite mode
  let compact := GraphMapData.factorialFinite mode
  let e := exact.witnesses p
  let c := compact.witnesses p
  let sources := (enumerate original).values
  let tags := sampleTags (compact.factor p) (compact.positive p)
  let models := sources.map (fun w =>
    let ordinary := e.encode w
    let combined := tags.map (fun tag =>
      let tagged := c.decode (w,tag)
      let back := c.encode tagged
      Json.arr #[toJson tag.val,toJson (vector tagged.val),toJson (List.ofFn back.1.val),
        toJson back.2.val,toJson (vector (c.decode back).val)])
    Json.arr #[toJson (List.ofFn w.val),toJson (vector ordinary.val),
      toJson (List.ofFn (e.decode ordinary).val),toJson (vector (e.encode (e.decode ordinary)).val),
      toJson combined])
  Json.mkObj [("exact",CSPRouteProbes.mappingData (exact.map p)),
    ("compact",CSPRouteProbes.mappingData (compact.map p)),
    ("factor",toJson (compact.factor p)),("models",toJson models)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected finite table fixtures")
  let inText ← IO.FS.readFile path
  let cases ← IO.ofExcept (Json.parse inText >>= fromJson? (α:=List TableFixtureInput.Payload))
  let out ← IO.getStdout
  for payload in cases do
    let p ← IO.ofExcept (TableFixtureInput.parseTyped payload)
    out.putStrLn (profile p).compress
  out.flush
