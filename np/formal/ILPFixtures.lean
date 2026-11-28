import NPFormal.Testing.ILPCases
import Lean.Data.Json
open Lean NPFormal NPFormal.SubsetDuality NPFormal.Testing.SubsetCases NPFormal.Testing.IntegerCases

def kindName : Kind → String
  | .independent => "independent-set"
  | .cover => "vertex-cover"
  | .clique => "clique"

def dimensions (p : BinaryILP.Instance) : List (String × Json) :=
  [("variables",toJson p.n),("rows",toJson p.rows.length),("nonzeros",toJson (BinaryILP.nonzeros p)),
    ("coefficient_bits",toJson p.coefficientBits),("rhs_bits",toJson p.rhsBits),
    ("payload",toJson (BinaryILP.payload p)),("matrix",toJson (NPFormal.Testing.ILPCases.matrix p)),
    ("rhs",toJson (BinaryILP.rhsData p.rows))]

def emitSubsetILP (n mask : Nat) (bound : Int) (kind : Kind) (compact : Bool) : IO Unit := do
  let p : Instance := ⟨graph n mask,bound⟩
  let target := SubsetILP.output kind p compact
  let e := (SubsetILP.reduction kind compact).witnesses p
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
    let mut fields := [("u",toJson u),("bits",toJson (codes w)),
      ("accepted",toJson (decide (BinaryILP.accepts target w)))]
    if accepted : BinaryILP.accepts target w then
      let transformed : Solutions BinaryILP.problem target := ⟨w,accepted⟩
      let source := e.decode transformed
      fields := fields++[("decoded",toJson (codes source.val)),("target_back",toJson (codes (e.encode source).val))]
    targets := targets.push (Json.mkObj fields)
  IO.println (Json.mkObj ([("kind",toJson "subset_ilp"),("n",toJson n),("mask",toJson mask),
    ("bound",toJson bound),("domain",toJson (kindName kind)),("compact",toJson compact),
    ("mode",toJson (NPFormal.Testing.ILPCases.mode kind p compact)),
    ("cardinality",toJson (NPFormal.Testing.ILPCases.cardinalPresent kind p compact)),
    ("sources",Json.arr sources),("targets",Json.arr targets)]++dimensions target)).compress

def emitLinear (name : String) (p : BinaryILP.Instance) : IO Unit := do
  let mut rows : Array Json := #[]
  for u in List.range (2^p.n) do
    let w := values p.n u
    let _ := NPFormal.Testing.ILPCases.acceptDecision p w
    rows := rows.push (Json.mkObj [("u",toJson u),("bits",toJson (codes w)),
      ("accepted",toJson (decide (BinaryILP.accepts p w)))])
  IO.println (Json.mkObj ([("kind",toJson "linear"),("name",toJson name),("values",Json.arr rows)]++dimensions p)).compress

def emitGuards : IO Unit := do
  let duplicate := IntegerSums.total [0,0] (IntegerSums.delta 0 1)
  let alias := IntegerSums.dot [0,1] (IntegerSums.pairCoeff 0 0 1) (fun _ => true)
  let aliasSupport := ([0,1].filter (fun i => decide (IntegerSums.pairCoeff 0 0 1 i≠0))).length
  let zeroSupport := ([0,1].filter (fun i => decide (IntegerSums.pairCoeff 0 1 0 i≠0))).length
  IO.println (Json.mkObj [("kind",toJson "guards"),("duplicate_sum",toJson duplicate),
    ("alias_dot",toJson alias),("alias_support",toJson aliasSupport),("zero_support",toJson zeroSupport)]).compress

def main : IO Unit := do
  let kinds := [Kind.independent,Kind.cover,Kind.clique]
  for n in List.range 5 do
    for mask in List.range (2^(n*(n-1)/2)) do
      for bound in thresholds n do
        for kind in kinds do
          for compact in [false,true] do emitSubsetILP n mask bound kind compact
  for (n,mask) in [(5,0),(5,1023),(5,665),(5,657),(6,31),(6,28707)] do
    for bound in thresholds n do
      for kind in kinds do
        for compact in [false,true] do emitSubsetILP n mask bound kind compact
  for (name,problem) in NPFormal.Testing.ILPCases.linearProfiles do emitLinear name problem
  emitGuards
