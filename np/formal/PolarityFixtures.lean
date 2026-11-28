import NPFormal.Testing.PolarityCases
import Lean.Data.Json
open Lean NPFormal NPFormal.SubsetDuality NPFormal.Testing.SubsetCases NPFormal.Testing.IntegerCases
open NPFormal.Testing.PolarityCases

def domainName : Kind → String
  | .independent => "independent-set"
  | .cover => "vertex-cover"
  | .clique => "clique"

def costFields (p : BinaryILP.Instance) : List (String × Json) :=
  [("variables",toJson p.n),("rows",toJson p.rows.length),("nonzeros",toJson (BinaryILP.nonzeros p)),
    ("coefficient_bits",toJson p.coefficientBits),("rhs_bits",toJson p.rhsBits),
    ("payload",toJson (BinaryILP.payload p)),("matrix",toJson (NPFormal.Testing.ILPCases.matrix p)),
    ("rhs",toJson (BinaryILP.rhsData p.rows))]

def emitConstruction (n graphMask : Nat) (bound : Int) (kind : Kind) (encoding : SubsetPolarity.Encoding) : IO Unit := do
  let p : Instance := ⟨graph n graphMask,bound⟩
  let proposalBits : Vector Bool n := Vector.ofFn (SubsetGreedy.proposal kind p)
  let proposal : Fin n → Bool := fun i => proposalBits[i.val]
  let target := SubsetChecked.output kind p encoding proposal
  let e := SubsetChecked.witnesses kind p encoding proposal
  let mut sources : Array Json := #[]
  let mut targets : Array Json := #[]
  for u in List.range (2^n) do
    let w := values n u
    let _ := validDecision kind p w
    let mut fields := [("u",toJson u),("bits",toJson (codes w)),("accepted",toJson (decide (valid kind p w)))]
    if accepted : valid kind p w then
      let source : Solutions (problem kind) p := ⟨w,accepted⟩
      let image := e.encode source
      fields := fields++[("image",toJson (codes image.val)),("source_back",toJson (codes (e.decode image).val))]
    sources := sources.push (Json.mkObj fields)
  for u in List.range (2^target.n) do
    let w := values target.n u
    let _ := NPFormal.Testing.ILPCases.acceptDecision target w
    let mut fields := [("u",toJson u),("bits",toJson (codes w)),("accepted",toJson (decide (BinaryILP.accepts target w)))]
    if accepted : BinaryILP.accepts target w then
      let transformed : Solutions BinaryILP.problem target := ⟨w,accepted⟩
      let source := e.decode transformed
      fields := fields++[("decoded",toJson (codes source.val)),("target_back",toJson (codes (e.encode source).val))]
    targets := targets.push (Json.mkObj fields)
  let rowMask := SubsetChecked.selectedMask kind p encoding proposal
  IO.println (Json.mkObj ([("kind",toJson "polarity"),("n",toJson n),("mask",toJson graphMask),
    ("bound",toJson bound),("domain",toJson (domainName kind)),("encoding",toJson (encodingName encoding)),
    ("prefix",toJson (SubsetPolarity.prefixSize kind p encoding)),
    ("selected_mask",toJson (codes rowMask)),("proposal",toJson (codes proposal)),
    ("ascending_hint",toJson ((SubsetGreedy.hint (SubsetRows.conflictGraph kind p.graph) false).map Fin.val)),
    ("descending_hint",toJson ((SubsetGreedy.hint (SubsetRows.conflictGraph kind p.graph) true).map Fin.val)),
    ("eligible",toJson (decide (SubsetChecked.Eligible kind p encoding))),
    ("proposal_accepted",toJson (CheckedPolarity.acceptable kind p p.bound.toNat proposal)),
    ("inside",toJson (SubsetFieldWidths.inside kind p rowMask)),
    ("outside",toJson (SubsetFieldWidths.outside kind p rowMask)),
    ("mode",toJson (NPFormal.Testing.ILPCases.mode kind p true)),
    ("cardinality",toJson (NPFormal.Testing.ILPCases.cardinalPresent kind p true)),
    ("sources",Json.arr sources),("targets",Json.arr targets)]++costFields target)).compress

def emitSwitch (name : String) (p : BinaryILP.Instance) (maskCode : Nat) : IO Unit := do
  let mask := values p.n maskCode
  let target := BooleanSwitch.output p mask
  let e := BooleanSwitch.witnesses p mask
  let mut maps : Array Json := #[]
  let mut targetMaps : Array Json := #[]
  for u in List.range (2^p.n) do
    let w := values p.n u
    let image := BooleanSwitch.flip mask w
    let _ := NPFormal.Testing.ILPCases.acceptDecision p w
    let _ := NPFormal.Testing.ILPCases.acceptDecision target image
    let mut fields := [("u",toJson u),("image",toJson (codes image)),
      ("accepted",toJson (decide (BinaryILP.accepts p w))),
      ("image_accepted",toJson (decide (BinaryILP.accepts target image)))]
    if accepted : BinaryILP.accepts p w then
      let source : Solutions BinaryILP.problem p := ⟨w,accepted⟩
      fields := fields++[("typed_image",toJson (codes (e.encode source).val)),
        ("source_back",toJson (codes (e.decode (e.encode source)).val))]
    maps := maps.push (Json.mkObj fields)
  for u in List.range (2^target.n) do
    let w := values target.n u
    let _ := NPFormal.Testing.ILPCases.acceptDecision target w
    if accepted : BinaryILP.accepts target w then
      let transformed : Solutions BinaryILP.problem target := ⟨w,accepted⟩
      targetMaps := targetMaps.push (Json.mkObj [("u",toJson u),
        ("decoded",toJson (codes (e.decode transformed).val)),
        ("target_back",toJson (codes (e.encode (e.decode transformed)).val))])
  IO.println (Json.mkObj ([("kind",toJson "switch"),("name",toJson name),
    ("mask_code",toJson maskCode),("mask_bits",toJson (codes mask)),
    ("source_matrix",toJson (NPFormal.Testing.ILPCases.matrix p)),("source_rhs",toJson (BinaryILP.rhsData p.rows)),
    ("maps",Json.arr maps),("target_maps",Json.arr targetMaps),("truth",toJson (truth target))]++costFields target)).compress

def emitFrontier (n graphMask : Nat) (bound : Int) (kind : Kind) : IO Unit := do
  let p : Instance := ⟨graph n graphMask,bound⟩
  let raw := SubsetRows.rowOutput kind p true
  let targets := (List.range (2^n)).map (fun u => BooleanSwitch.output raw (values raw.n u))
  let minimum := targets.foldl (fun best q => min best q.rhsBits) raw.rhsBits
  let entries := targets.zipIdx |>.map (fun (q,i) =>
    let proposal := values n i
    let chosen := CheckedPolarity.chosenMask kind p bound.toNat proposal
    Json.mkObj ([("code",toJson i),("truth",toJson (truth q)),
      ("checked_accept",toJson (CheckedPolarity.acceptable kind p bound.toNat proposal)),
      ("chosen_code",toJson (BitCodes.encode n chosen))]++costFields q))
  IO.println (Json.mkObj [("kind",toJson "mask_frontier"),("n",toJson n),("mask",toJson graphMask),
    ("bound",toJson bound),("domain",toJson (domainName kind)),
    ("source_truth",toJson (sourceTruth kind p)),("base_truth",toJson (truth raw)),
    ("minimum_rhs",toJson minimum),("field_frontier",toJson (fieldFrontier targets)),
    ("selected_rhs",toJson (SubsetChecked.production kind p .payload).rhsBits),
    ("prefix_rhs",toJson (SubsetPolarity.output kind p .payload).rhsBits),
    ("targets",toJson entries)]).compress

def main : IO Unit := do
  let kinds := [Kind.independent,Kind.cover,Kind.clique]
  for n in List.range 5 do
    for mask in List.range (2^(n*(n-1)/2)) do
      for bound in thresholds n do
        for kind in kinds do
          for encoding in [SubsetPolarity.Encoding.payload,.unit] do emitConstruction n mask bound kind encoding
  for (n,mask) in [(5,0),(5,1023),(5,665),(5,657),(6,31),(6,28707)] do
    for bound in thresholds n do
      for kind in kinds do
        for encoding in [SubsetPolarity.Encoding.payload,.unit] do emitConstruction n mask bound kind encoding
  for (name,p) in NPFormal.Testing.ILPCases.linearProfiles do
    for mask in List.range (2^p.n) do emitSwitch name p mask
  for n in List.range 5 do
    for mask in List.range (2^(n*(n-1)/2)) do
      for k in List.range (n+3) do
        for kind in kinds do emitFrontier n mask (Int.ofNat k-1) kind
