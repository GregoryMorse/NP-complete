import NPFormal.Testing.WeightedRowCases
import Lean.Data.Json
open Lean NPFormal NPFormal.Testing.SubsetCases NPFormal.Testing.WeightedRowCases

def emitRow (n code : Nat) (rhs : Int) : IO Unit := do
  let r := row n code rhs
  let coefficients := (List.finRange n).map r.coefficient
  let lower := IntegerSums.total (List.finRange n) (fun i => RowNormalization.negative (r.coefficient i))
  let mut truths : Array Bool := #[]
  let mut leValues : Array Int := #[]
  let mut geValues : Array Int := #[]
  let mut costs : Array Json := #[]
  if ClausalFrontend.classify r = .clause then
    let q := BinaryILP.rowNonzeros r
    let width := BinaryWidths.width (ClausalFrontend.totalWeight r)
    let bound := (rhs+lower).toNat
    let zeros := ((List.range width).filter (fun i => bound/2^i%2==0)).length
    let h := (RowClauseBridge.emittedClause r).length
    for three in [false,true] do
      costs := costs.push (Json.mkObj [("three",toJson three),("q",toJson q),
        ("width",toJson width),("zeros",toJson zeros),
        ("direct",toJson ((List.finRange 3).map (WeightedRowCosts.direct three h))),
        ("arithmetic",toJson ((List.finRange 3).map (WeightedRowCosts.arithmetic q width zeros)))])
  for u in List.range (2^n) do
    let w := values n u
    truths := truths.push (decide (r.lhs w≤rhs))
    leValues := leValues.push (RowNormalization.leValue (List.finRange n) r.coefficient w)
    geValues := geValues.push (RowNormalization.geValue (List.finRange n) r.coefficient w)
  IO.println (Json.mkObj [("kind",toJson "row"),("n",toJson n),("code",toJson code),("rhs",toJson rhs),
    ("coefficients",toJson coefficients),("degree",toJson (RowClauseBridge.degree r)),
    ("normalized_bound",toJson (rhs+lower)),("total_weight",toJson (ClausalFrontend.totalWeight r)),
    ("light_weight",toJson (WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r) (RowClauseBridge.degree r).toNat)),
    ("classification",toJson (className (ClausalFrontend.classify r))),
    ("clause",toJson ((RowClauseBridge.emittedClause r).map signed)),
    ("truth",toJson truths),("le_values",toJson leValues),("ge_values",toJson geValues),
    ("costs",Json.arr costs)]).compress

def emitProfile (name : String) (p : BinaryILP.Instance) : IO Unit := do
  let _ := ClausalFrontend.supportDecision p
  let mut fields := [("kind",toJson "profile"),("name",toJson name),("n",toJson p.n),
    ("matrix",toJson (Testing.ILPCases.matrix p)),("rhs",toJson (BinaryILP.rhsData p.rows)),
    ("supported",toJson (ClausalFrontend.supportCheck p)),("impossible",toJson (ClausalFrontend.anyImpossible p))]
  if supported : ClausalFrontend.Supported p then
    let raw := ClausalFrontend.output p
    let bounded := ClausalFrontend.bounded p
    let exact := ClausalFrontend.witnesses p supported
    let three := ClausalFrontend.boundedWitnesses p supported
    let mut sources : Array Json := #[]
    let mut rawTargets : Array Json := #[]
    let mut boundedTargets : Array Json := #[]
    for u in List.range (2^p.n) do
      let w := values p.n u
      let _ := Testing.ILPCases.acceptDecision p w
      let mut item := [("u",toJson u),("accepted",toJson (decide (BinaryILP.accepts p w)))]
      if accepted : BinaryILP.accepts p w then
        let source : Solutions BinaryILP.problem p := ⟨w,accepted⟩
        item := item++[("raw_image",toJson (codes (exact.encode source).val)),
          ("raw_back",toJson (codes (exact.decode (exact.encode source)).val)),
          ("bounded_image",toJson (codes (three.encode source).val)),
          ("bounded_back",toJson (codes (three.decode (three.encode source)).val))]
      sources := sources.push (Json.mkObj item)
    for u in List.range (2^raw.n) do
      let w := values raw.n u
      let _ := satDecision raw w
      let mut item := [("u",toJson u),("accepted",toJson (decide (raw.Satisfied w)))]
      if accepted : raw.Satisfied w then
        let target : Solutions satProblem raw := ⟨w,accepted⟩
        let source := exact.decode target
        item := item++[("decoded",toJson (codes source.val)),("target_back",toJson (codes (exact.encode source).val))]
      rawTargets := rawTargets.push (Json.mkObj item)
    for u in List.range (2^bounded.1) do
      let w := values bounded.1 u
      let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend w) bounded.2
      let mut item := [("u",toJson u),("accepted",toJson accepted)]
      if correct : accepted=true then
        let target : Solutions FlatCompiler.flatProblem bounded := ⟨w,correct⟩
        let source := three.decode target
        item := item++[("decoded",toJson (codes source.val)),("target_back",toJson (codes (three.encode source).val))]
      boundedTargets := boundedTargets.push (Json.mkObj item)
    fields := fields++[("raw_n",toJson raw.n),("raw_clauses",toJson (raw.clauses.map (List.map signed))),
      ("bounded_n",toJson bounded.1),("bounded_clauses",toJson (bounded.2.map (List.map flatSigned))),
      ("helpers",toJson (ClausalFrontend.helpers p)),("sources",Json.arr sources),
      ("raw_targets",Json.arr rawTargets),("bounded_targets",Json.arr boundedTargets)]
  IO.println (Json.mkObj fields).compress

def main : IO Unit := do
  for n in List.range 5 do
    for code in List.range (7^n) do
      let coefficients := (List.finRange n).map (fun i => Int.ofNat (code/7^i.val%7)-3)
      let lower := (coefficients.filter (fun a => a<0)).sum
      let upper := (coefficients.filter (fun a => 0<a)).sum
      for offset in List.range (upper-lower+3).toNat do emitRow n code (lower-1+Int.ofNat offset)
  for (name,p) in profiles do emitProfile name p
