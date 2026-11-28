import NPFormal.GraphMap.OrderedGraphMap
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.FiniteDomainTables

private def modelJson {P : Problem} (unwrap : P.Instance → Instance)
    (source : ∀ p, WitnessEquiv (Solutions P p) (Solutions problem (unwrap p)))
    (mode : GraphMapRelations.Mode) (r : ParsimoniousReduction P (GraphMapData.problem mode)) (p : P.Instance) : Json :=
  let target := r.map p
  let codec := r.witnesses p
  let forward := ((enumerate (unwrap p)).values).map fun w =>
    let ordinary := codec.encode ((source p).decode w)
    let back := (source p).encode (codec.decode ordinary)
    let again := codec.encode ((source p).decode back)
    Json.arr #[toJson (List.ofFn w.val),
      toJson (List.ofFn (fun i => (ordinary.val i).val)),toJson (List.ofFn back.val),
      toJson (List.ofFn (fun i => (again.val i).val)),toJson (GraphMapData.check mode target ordinary.val)]
  let full := target.targets ^ target.sources ≤ 256
  let reverse := if full then (GraphMapData.enumerate mode target).values.map fun w =>
    let back := codec.decode w
    let again := codec.encode back
    Json.arr #[toJson (List.ofFn (fun i => (w.val i).val)),toJson (List.ofFn ((source p).encode back).val),
      toJson (List.ofFn (fun i => (again.val i).val))]
    else []
  Json.mkObj [("target",CSPRouteProbes.mappingData target),("complete",toJson (decide full)),
    ("forward",toJson forward),("reverse",toJson reverse)]

private def modes : List GraphMapRelations.Mode := [.homomorphism,.subgraph,.induced]

private def report (p : CSPCNF.finiteProblem.Instance) : Json :=
  let finite := modes.map fun mode => modelJson (P := CSPCNF.finiteProblem)
    (fun p => p.val.val) (fun _ => WitnessEquiv.refl _)
    mode (OrderedGraphMap.finite mode) p
  let binary := match TableFixtureInput.asBinary p with
    | .ok binary => modes.map fun mode => modelJson (P := CSPCNF.binaryProblem) (fun p => p.val.val.val)
        (fun _ => WitnessEquiv.refl _) mode (OrderedGraphMap.binary mode) binary
    | .error _ => []
  Json.mkObj [("finite",toJson finite),("binary",toJson binary)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected finite table fixtures")
  let inText ← IO.FS.readFile path
  let cases ← IO.ofExcept (Json.parse inText >>= fromJson? (α:=List TableFixtureInput.Payload))
  let out ← IO.getStdout
  for payload in cases do
    let p ← IO.ofExcept (TableFixtureInput.parseTyped payload)
    out.putStrLn (report p).compress
  out.flush
