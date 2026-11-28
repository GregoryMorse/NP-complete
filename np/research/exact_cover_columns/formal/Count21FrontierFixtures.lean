import Count21Frontier

open NPFormal NPFormal.Count21Frontier NPFormal.Count21Payload NPFormal.ILPCountBounds

def describe (p : BinaryILP.Instance) : List (List Int) :=
  let sizes := [p.n,p.rows.length,BinaryILP.nonzeros p,p.coefficientBits,p.rhsBits,BinaryILP.payload p]
  sizes.map Int.ofNat :: BinaryILP.rhsData p.rows :: p.rows.map RowCountSpectrum.coefficients

def main : IO Unit := do
  let points := [exactProduct,exactOneRow,rowTarget tenWeights (-8),rowTarget mixedTwentyWeights 0,
    rowTarget unitTwentyWeights (-19),negativeOR 6]
  IO.println (repr (points.map describe))
