import NPFormal.Testing.CheckedCases
import Lean.Data.Json
open Lean NPFormal NPFormal.Testing.SubsetCases NPFormal.Testing.PolarityCases

def emitCertificate (n graphMask r word : Nat) (labels : Fin n → Fin r) : IO Unit := do
  let g := graph n graphMask
  let w := values n word
  let accepted := CliquePartitionCertificate.check g r labels w
  let mut masks : Array Json := #[]
  if accepted then
    for kind in [SubsetDuality.Kind.cover,SubsetDuality.Kind.independent] do
      for k in List.range (n+1) do
        let p : SubsetDuality.Instance := ⟨g,Int.ofNat k⟩
        let mask := CliquePartitionCertificate.optimalMask kind p r w k
        let target := SubsetFieldWidths.emitted kind p true mask
        masks := masks.push (Json.mkObj [("domain",toJson (if kind==.cover then "vertex-cover" else "independent-set")),
          ("k",toJson k),("mask",toJson (codes mask)),("rhs_bits",toJson target.rhsBits),
          ("truth",toJson (truth target))])
  IO.println (Json.mkObj [("kind",toJson "certificate"),("n",toJson n),("graph",toJson graphMask),
    ("r",toJson r),("word",toJson word),("labels",toJson ((List.finRange n).map (fun i => (labels i).val))),
    ("classes",toJson (CliquePartitionCertificate.classesCheck g r labels)),
    ("independent",toJson (CliquePartitionCertificate.independentCheck g w)),
    ("size_match",toJson (decide (VertexSubsets.card w=r))),
    ("accepted",toJson accepted),("certified_masks",Json.arr masks)]).compress

def matrix (p : BinaryILP.Instance) : List (List Int) := Testing.ILPCases.matrix p

def emitOR (n : Nat) : IO Unit := do
  let exact := ILPCountBounds.negativeOR n
  let strict := ILPCountBounds.strictOR n
  let e := ILPCountBounds.exactWitnesses n
  let f := ILPCountBounds.strictWitnesses n
  let mut sources : Array Json := #[]
  let mut targets : Array Json := #[]
  for u in List.range (2^n) do
    let w := values n u
    let mut fields := [("u",toJson u),("accepted",toJson (ORFamily.source n w))]
    if accepted : ORFamily.source n w=true then
      let source := e.encode ⟨w,accepted⟩
      fields := fields++[("exact_image",toJson (codes source.val)),
        ("exact_back",toJson (codes (e.decode source).val)),
        ("strict_false",toJson (codes (f.encode (source,false)).val)),
        ("strict_true",toJson (codes (f.encode (source,true)).val))]
    sources := sources.push (Json.mkObj fields)
  for u in List.range (2^(n+1)) do
    let w := values (n+1) u
    let _ := Testing.ILPCases.acceptDecision strict w
    let mut fields := [("u",toJson u),("accepted",toJson (decide (BinaryILP.accepts strict w)))]
    if accepted : BinaryILP.accepts strict w then
      let decoded := f.decode ⟨w,accepted⟩
      fields := fields++[("decoded",toJson (codes decoded.1.val)),("tag",toJson decoded.2),
        ("target_back",toJson (codes (f.encode decoded).val))]
    targets := targets.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "or_ilp"),("n",toJson n),
    ("exact_matrix",toJson (matrix exact)),("exact_rhs",toJson (BinaryILP.rhsData exact.rows)),
    ("strict_matrix",toJson (matrix strict)),("strict_rhs",toJson (BinaryILP.rhsData strict.rows)),
    ("exact_fields",toJson [exact.coefficientBits,exact.rhsBits]),
    ("strict_fields",toJson [strict.coefficientBits,strict.rhsBits]),
    ("exact_payload",toJson (BinaryILP.payload exact)),("strict_payload",toJson (BinaryILP.payload strict)),
    ("exact_truth",toJson (truth exact)),("sources",Json.arr sources),("targets",Json.arr targets)]).compress

def main : IO Unit := do
  for n in List.range 4 do
    for mask in List.range (2^(n*(n-1)/2)) do
      for r in List.range (n+1) do
        for labels in Testing.CheckedCases.labelings r n do
          for word in List.range (2^n) do emitCertificate n mask r word labels
  for n in List.range 10 do emitOR n
