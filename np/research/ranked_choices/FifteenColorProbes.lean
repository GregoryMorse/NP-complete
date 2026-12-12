import RankedFifteenColor
import RankedNumericProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.FifteenColorProbes
open Lean ThreeColorWords ThreeColorExtension RankedNumericProbes

def graphData (g : Graph) : Json := Json.mkObj [
  ("n",toJson g.n),("edges",toJson ((edges g).map (fun (u,v) => [u.val,v.val])))]

def rawData (g : Graph) (w : Solutions RawColorWords.three g) : Json :=
  toJson (List.ofFn w.val)

def normData (g : Graph) (w : Solutions normalizedProblem g) : Json :=
  toJson ((List.ofFn w.val).map Fin.val)

def exactRows {Q : Problem} (b : Nat) (g : Q.Instance)
    (e : WitnessEquiv (Fin (RankedFifteenBounds.amount b)) (Solutions Q g))
    (graph : Q.Instance → Json) (render : (g : Q.Instance) → Solutions Q g → Json)
    (samples : List (Solutions ordinals b)) : Json :=
  Json.mkObj [("target",graph g),("pairs",toJson (samples.map fun i =>
    let w := e.encode i.val
    Json.arr #[toJson i.val.val,render g w,toJson (e.decode w).val]))]

def strictRows {Q : Problem} (b : Nat) (r : UniformReduction ordinals Q)
    (graph : Q.Instance → Json) (render : (g : Q.Instance) → Solutions Q g → Json)
    (samples : List (Solutions ordinals b)) : Json :=
  let g := r.map b
  let e := r.witnesses b
  Json.mkObj [("target",graph g),("factor",toJson (r.factor b)),("pairs",
    toJson (samples.flatMap fun i => (List.finRange (r.factor b)).map fun tag =>
      let word := e.decode (i,tag)
      let back := e.encode word
      Json.arr #[toJson i.val.val,toJson tag.val,render g word,toJson back.1.val.val,toJson back.2.val]))]

def probe (b : Nat) (full : Bool) : IO Unit := do
  let words := FifteenChoiceProbes.sampleWords (P:=ordinals) b (RankedFifteenBounds.amount b) (rank b) full
  let rawExact := if live : 0<b then
    exactRows (Q:=RawColorWords.three) b (RankedFifteenColor.exactGraph b)
      (RankedFifteenColor.exactCode b live) graphData rawData words
    else Json.null
  let rawStrict := strictRows b (RankedFifteenColor.taggedWords id rank) graphData rawData words
  let normalized := exactRows (Q:=normalizedProblem) b (RankedFifteenColor.normGraph b)
    (RankedFifteenColor.normCode b) graphData normData words
  let normStrict := strictRows b (RankedFifteenColor.normalizedTagged id rank) graphData normData words
  IO.println (Json.mkObj [("exponent",toJson b),("rawExact",rawExact),("rawStrict",rawStrict),
    ("normExact",normalized),("normStrict",normStrict)]).compress

end NPFormal.FifteenColorProbes
