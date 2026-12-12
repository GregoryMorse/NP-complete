import SatCircuitCompiler
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CircuitProbes
open Lean CSPRouteProbes BooleanCircuitModel

def GateName : Gate → String
  | .constant false => "false"
  | .constant true => "true"
  | .neg _ => "not"
  | .conj _ => "and"
  | .disj _ => "or"
  | .parity _ _ => "xor"

def circuitData (p : Circuit) : Json :=
  let gate g := Json.arr #[toJson (GateName g),toJson (Gate.arguments g)]
  let output := match p.output with
    | .constant b => toJson b
    | .node i => toJson i
  Json.mkObj [("inputs",toJson p.inputs),("gates",toJson (p.gates.map gate)),("output",output)]

def view (samples : List Circuit := []) : View problem := ofBoolean {
  samples := samples
  width p := p.inputs
  accepts := accepts
  models p := WitnessEquiv.refl (Solutions problem p)
  data := circuitData }

end NPFormal.CircuitProbes
