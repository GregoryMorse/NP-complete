import SatQuadraticCompiler
import QuadraticFieldWidths
import NPFormal.Testing.NumericRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatQuadraticParameters
open Lean QuadraticBridge QuadraticFieldWidths

def packet (p : Instance) : Json :=
  let w := exactWidths p
  Json.mkObj [("n",toJson p.n),("q",toJson p.terms.length),
    ("nnz_linear",toJson (((List.ofFn p.linear).filter (fun x => x != 0)).length)),
    ("b_A",toJson w.coefficient),("constant",toJson p.constant),("b_constant",toJson w.constant),
    ("B",toJson p.budget),("b_B",toJson w.budget),("integer_payload_bits",toJson (integerPayload p w)),
    ("coordinate_payload_bits",toJson (coordinatePayload p w)),("variable_id_bits",toJson w.coordinate),
    ("representation",toJson "sparse_unordered_pairs"),("witness_bits",toJson p.n)]

def probe (p : CNF) : IO Unit := do
  let q := SatQuadraticCompiler.instanceOf p
  IO.println (packet q).compress

end NPFormal.SatQuadraticParameters
