import SatPortProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.SatPortInventories
open Lean Testing.GraphCases NumericRouteProbes

def exactInventory (directed : Bool) (f : CNF) : List Json :=
  let e := (SatPorts.exact directed).witnesses f
  (List.finRange (2^f.n)).filterMap (fun code =>
    let bits := (BitCodes.equivalence f.n).decode code
    if valid : SatSubsetSum.satTruth f bits=true then
      let cycle := e.encode ((cnfModels f).decode ⟨bits,valid⟩)
      let recovered := e.decode cycle
      some (Json.arr #[toJson code.val,toJson (codeOrder cycle.val.val),toJson (BitCodes.encode f.n recovered.val)])
    else none)

def packet (directed mandatory checkWords : Bool) (f : CNF) : Json :=
  let g := (SatPorts.output directed mandatory f).val
  Json.mkObj [("n",toJson g.n),("edges",toJson (SatPortProbes.graphEdges directed mandatory f)),
    ("layout",SatPortProbes.layout mandatory f),
    ("witnesses",toJson (if mandatory && checkWords then exactInventory directed f else []))]

def batch (_label : String) (cases : List (Bool × Bool × Bool × CNF)) : IO Unit :=
  IO.println (toJson (cases.map (fun (directed,mandatory,checkWords,f) => packet directed mandatory checkWords f))).compress

end NPFormal.SatPortInventories
