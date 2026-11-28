import NPFormal.Testing.SubsetCases
import NPFormal.Testing.IntegerCases
import Lean.Data.Json
open Lean NPFormal NPFormal.SubsetDuality NPFormal.Testing.SubsetCases NPFormal.Testing.IntegerCases

def kindName : Kind → String
  | .independent => "independent-set"
  | .cover => "vertex-cover"
  | .clique => "clique"

def edgePairs (g : SymmetricGraphs.Instance) : List (Nat × Nat) :=
  ((PermutationMatrix.pairs g.n).filter (fun p => g.adjacent p.1 p.2)).map (fun p => (p.1.val,p.2.val))

def emitSubset (n mask : Nat) (bound : Int) (source target : Kind) : IO Unit := do
  let p : Instance := ⟨graph n mask,bound⟩
  let q := output source target p
  let dims := SubsetBounds.parameters target q
  let e := (reduction source target).witnesses p
  let mut rows : Array Json := #[]
  for u in List.range (2^n) do
    let w := values n u
    let _ := validDecision source p w
    let _ := validDecision target q w
    let mut fields := [("u",toJson u),("bits",toJson (codes w)),
      ("source",toJson (decide (valid source p w))),("target",toJson (decide (valid target q w))),
      ("converted",toJson (codes (convert source target w)))]
    if accepted : valid source p w then
      let original : Solutions (problem source) p := ⟨w,accepted⟩
      let image := e.encode original
      fields := fields++[("image",toJson (codes image.val)),("source_back",toJson (codes (e.decode image).val))]
    if accepted : valid target q w then
      let transformed : Solutions (problem target) q := ⟨w,accepted⟩
      let back := e.decode transformed
      fields := fields++[("decoded",toJson (codes back.val)),("target_back",toJson (codes (e.encode back).val))]
    rows := rows.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "subset"),("n",toJson n),("mask",toJson mask),
    ("bound",toJson bound),("source_kind",toJson (kindName source)),("target_kind",toJson (kindName target)),
    ("target_edges",toJson (edgePairs q.graph)),("vertices",toJson dims.vertices),("edges",toJson dims.edges),
    ("threshold",toJson dims.threshold),("threshold_bits",toJson dims.thresholdBits),
    ("vertex_id_bits",toJson dims.vertexIdBits),("witness_bits",toJson dims.witnessBits),
    ("at_most",toJson dims.atMost),("values",Json.arr rows)]).compress

def emitSigned (z : Int) : IO Unit := do
  let bits := SignedWidths.width z
  let sizes := ((List.range 7)++[bits-1,bits,bits+1,128,129,130]).eraseDups
  let ranges := sizes.map (fun b => Json.mkObj [("bits",toJson b),
    ("valid",toJson (decide (0<b ∧ SignedWidths.fits z b)))])
  IO.println (Json.mkObj [("kind",toJson "signed"),("value",toJson z),
    ("magnitude",toJson (SignedWidths.magnitude z)),("bits",toJson bits),("ranges",toJson ranges)]).compress

def emitField (zs : List Int) : IO Unit := do
  let bits := SignedWidths.fieldWidth zs
  let sizes := ((List.range 5)++[bits-1,bits,bits+1,128,129,130]).eraseDups
  let ranges := sizes.map (fun b => Json.mkObj [("bits",toJson b),
    ("valid",toJson (decide (0<b) && zs.all (fun z => decide (SignedWidths.fits z b))))])
  IO.println (Json.mkObj [("kind",toJson "field"),("values",toJson zs),("bits",toJson bits),
    ("ranges",toJson ranges)]).compress

def emitSubtraction (x y : Int) : IO Unit := do
  let b := max (SignedWidths.width x) (SignedWidths.width y)
  IO.println (Json.mkObj [("kind",toJson "subtraction"),("x",toJson x),("y",toJson y),
    ("difference",toJson (x-y)),("bits",toJson (SignedWidths.width (x-y))),("upper",toJson (b+1)),
    ("fits",toJson (decide (SignedWidths.fits (x-y) (b+1))))]).compress

def emitSignature (n firstMask lastMask : Nat) (kind : Kind) (bound : Int) (guard : Bool) : IO Unit := do
  let first : Instance := ⟨graph n firstMask,bound⟩
  let last : Instance := ⟨graph n lastMask,bound⟩
  let mut rows : Array Json := #[]
  let mut same := true
  let mut firstCount := 0
  let mut lastCount := 0
  for u in List.range (2^n) do
    let w := values n u
    let _ := validDecision kind first w
    let _ := validDecision kind last w
    let a := decide (valid kind first w)
    let b := decide (valid kind last w)
    same := same && (a==b)
    if a then firstCount := firstCount+1
    if b then lastCount := lastCount+1
    rows := rows.push (Json.mkObj [("u",toJson u),("first",toJson a),("last",toJson b)])
  IO.println (Json.mkObj [("kind",toJson (if guard then "signature_guard" else "signature")),
    ("n",toJson n),("first_mask",toJson firstMask),("last_mask",toJson lastMask),
    ("domain",toJson (kindName kind)),("bound",toJson bound),("equal_witnesses",toJson same),
    ("equal_edges",toJson (edgePairs first.graph==edgePairs last.graph)),
    ("first_count",toJson firstCount),("last_count",toJson lastCount),("values",Json.arr rows)]).compress

def main : IO Unit := do
  let kinds := [Kind.independent,Kind.cover,Kind.clique]
  for n in List.range 5 do
    for mask in List.range (2^(n*(n-1)/2)) do
      for k in thresholds n do
        for source in kinds do
          for target in kinds do
            if source != target then emitSubset n mask k source target
  for (n,mask) in [(5,0),(5,1023),(5,665),(5,657),(6,31),(6,28707)] do
    for k in thresholds n do
      for source in kinds do
        for target in kinds do
          if source != target then emitSubset n mask k source target
  for z in signedValues do emitSigned z
  for zs in fieldValues do emitField zs
  for (x,y) in subtractionValues do emitSubtraction x y
  for n in List.range 4 do
    for a in List.range (2^(n*(n-1)/2)) do
      for b in List.range (2^(n*(n-1)/2)) do
        for kind in kinds do emitSignature n a b kind (SubsetSignatures.looseBound kind n) false
  emitSignature 3 0 1 Kind.clique 3 true
