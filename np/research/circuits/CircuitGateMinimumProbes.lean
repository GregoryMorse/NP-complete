import CircuitGateMinimum
import NPFormal.Testing.NumericRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CircuitGateMinimumProbes
open Lean FunctionalBlocks CircuitGateBlocks CircuitGateMinimum
open GadgetSubstitution

def emit {n : Nat} {narrow : Bool} (f : Fragment n narrow) : Json :=
  let formula := FiniteCNF.formula f.dim (f.program.rows ++ [[f.output]])
  let words := (List.finRange (2^n)).map fun i =>
    let a := (BitCodes.equivalence n).decode i
    let w := f.program.eval a
    (BitCodes.encode f.dim w,f.output.eval w)
  Json.mkObj [("cnf",NumericRouteProbes.dataCNF formula),("images",toJson words)]

def probe (narrow : Bool) (n : Nat) (a : Signed (Fin n)) (rest : List (Signed (Fin n))) : IO Unit := do
  let payload := Json.mkObj [("direct",emit (directAnd narrow (a::rest))),
    ("fold",emit (andChain narrow a rest))]
  IO.println payload.compress

end NPFormal.CircuitGateMinimumProbes
