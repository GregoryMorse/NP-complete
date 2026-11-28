import NPFormal.ProjectedILP
import NPFormal.Testing.BooleanWitnessFixtures
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal ProjectedILP Testing.BooleanWitnessFixtures

def main : IO Unit := do
  for h in List.range 5 do
    let p := realize (xorRows h)
    let describe := fun source : {s : (Bool × Bool) × (Fin h → Bool) // decide (s.1.1≠s.1.2)=true} =>
      Json.mkObj [("ports",toJson [source.val.1.1,source.val.1.2]),("tags",toJson (values source.val.2))]
    let matrix := p.rows.map (fun row => (List.finRange p.n).map row.coefficient)
    let metadata := [("h",toJson h),("factor",toJson (2^h)),("n",toJson p.n),
      ("matrix",toJson matrix),("rhs",toJson (p.rows.map BinaryILP.Row.rhs)),
      ("coefficient_bits",toJson p.coefficientBits),("rhs_bits",toJson p.rhsBits),
      ("nonzeros",toJson (BinaryILP.nonzeros p)),("payload_bits",toJson (BinaryILP.payload p)),
      ("fiber_counts",toJson ([false,true].flatMap (fun x => [false,true].map (fun y => fiberCount (xorRows h) x y))))]
    let forward := ([false,true].flatMap (fun x => [false,true].map (fun y =>
      Json.mkObj [("ports",toJson [x,y]),("accepted",toJson (decide (x≠y)))]))).toArray
    emit metadata (ILPCountBounds.truth p) (xorBoolWitnesses h) (xorEnumeration h) describe forward
