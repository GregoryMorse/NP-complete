import Count21Witnesses
import NPFormal.BitCodes

open NPFormal NPFormal.Count21Witnesses

def main : IO Unit := do
  let ranks := List.finRange 21
  let exact := ranks.map (fun i => BitCodes.encode 5 (productCode.encode i).val)
  let oneRow := ranks.map (fun i => BitCodes.encode 5 (oneRowCode.encode i).val)
  let strict := ranks.flatMap (fun i => (List.finRange 3).map
    (fun tag => BitCodes.encode 6 (strictCode.encode (i,tag)).val))
  IO.println (repr [exact,oneRow,strict])
