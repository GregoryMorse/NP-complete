import NPFormal.GraphMap.CompactEdgeArithmetic
import NPFormal.Testing.TableFixtureInput
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal NPFormal.FiniteDomainTables

private def modes : List GraphMapRelations.Mode := [.homomorphism,.subgraph,.induced]

private def fields (q : GraphMapData.Instance) : List Nat :=
  let counts := CompactEdgeArithmetic.emitted q
  [counts.1,counts.2.1,counts.2.2.1,counts.2.2.2]

private def profile (p : CSPCNF.finiteProblem.Instance) : Json :=
  let core := ActiveTables.output p.val.val
  let binary := match TableFixtureInput.asBinary p with
    | .ok q => modes.map (fun mode => fields ((GraphMapData.factorialBinary mode).map q))
    | .error _ => []
  Json.mkObj [
    ("bad",toJson (CSPCNF.bad p.val.val)),
    ("finite",toJson (modes.map (fun mode => fields ((GraphMapData.factorialFinite mode).map p)))),
    ("binary",toJson binary),
    ("sizesByBlock",toJson (CompactEdgeArithmetic.capacities core)),
    ("weightedPairs",toJson (CompactEdgeCapacities.crossCapacity core)),
    ("incidenceSlots",toJson (CompactEdgeCapacities.needCapacity core)),
    ("compatibleIncidences",toJson ((core.tables.map (fun t => t.scope.length*t.tuples.length)).sum)),
    ("removed",toJson (CompactEdgeArithmetic.missing core))]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected finite table fixtures")
  let data ← IO.FS.readFile path
  let payloads ← IO.ofExcept (Json.parse data >>= fromJson? (α := List TableFixtureInput.Payload))
  let out ← IO.getStdout
  for payload in payloads do
    let p ← IO.ofExcept (TableFixtureInput.parseTyped payload)
    out.putStrLn (profile p).compress
  out.flush
