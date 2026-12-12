import OptionalRoutes
import SatPortProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.OptionalProbes
open Lean Testing.GraphCases NumericRouteProbes

def probe (d : Bool) (f : CNF) : Json :=
  let e := OptionalCount.tags d f
  let counts := (List.finRange (2^f.n)).map (fun i =>
    OptionalTape.weight f ((BitCodes.equivalence f.n).decode i))
  let cap := if f.n=1 then 42 else 24
  let encode := if (SatPorts.output d false f).val.n ≤ cap then (List.finRange (2^f.n)).flatMap (fun i =>
    let bits := (BitCodes.equivalence f.n).decode i
    if sat : SatSubsetSum.satTruth f bits=true then
      let w := (cnfModels f).decode ⟨bits,sat⟩
      (List.finRange (OptionalTape.weight f w.val)).map (fun tag =>
        let y := e.decode ⟨w,tag⟩
        let back := e.encode y
        Json.arr #[toJson i.val,toJson tag.val,toJson (codeOrder y.val.val),
          toJson (BitCodes.encode f.n back.1.val),toJson back.2.val])
    else []) else []
  Json.mkObj [("counts",toJson counts),("pairs",toJson encode)]

def run (_label : String) (f : CNF) : IO Unit :=
  IO.println (toJson [probe true f,probe false f]).compress

end NPFormal.OptionalProbes
