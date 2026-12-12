import SatPorts
import NPFormal.Testing.GraphCases
import NPFormal.Testing.NumericRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.SatPortProbes
open Lean Testing.GraphCases NumericRouteProbes PortGraphs PortGraph PortNumbering PortTape SatPortClauses

def sparseGraph (directed : Bool) (f : CNF) (order : RowOrder f) (mandatory : Bool) (live : 0<f.n) :
    List (Nat × Nat) :=
  let edges := (emitNumbered (liveWidths f order live) (tape f order) mandatory).map
    (fun (u,v) => (u.val,v.val))
  if directed then edges else
    let n := (directedGraph f order mandatory live).n
    (List.range n).flatMap (fun j => [(3*j,3*j+1),(3*j+1,3*j+2)]) ++
      edges.map (fun (u,v) => (min (3*u+2) (3*v),max (3*u+2) (3*v)))

def graphEdges (directed mandatory : Bool) (f : CNF) : List (Nat × Nat) :=
  if ok : ExactOneEmission.bad f=false then
    if live : 0<f.n then
      if mandatory then sparseGraph directed (tripleInput f ok) (rowOrder f ok) true (SatPorts.exactInput_live f ok live)
      else sparseGraph directed f (WitnessEquiv.refl _) false live
    else if directed then [(0,1),(1,0)] else [(0,1),(0,2),(1,2)]
  else []

def layout (mandatory : Bool) (f : CNF) : Json :=
  if ok : ExactOneEmission.bad f=false then
    if 0<f.n then
      let tape := if mandatory then tripleInput f ok else f
      let row : RowOrder tape := if mode : mandatory then (by simpa only [tape,mode,ite_true] using rowOrder f ok)
        else WitnessEquiv.refl _
      let indices := (List.finRange tape.n).map (fun i => (row.encode i).val+1)
      Json.mkObj [("row_order",toJson indices),("constraints",toJson (codeFormula tape))]
    else Json.null
  else Json.null

def checkWord (g : HamiltonianEncoding.Instance) (word : List Nat) : Option (Solutions HamiltonianEncoding.problem g) :=
  let labels := word.toArray
  let lookup : Fin g.n → Nat := fun i => labels[i.val]?.getD 0
  if word.length=g.n then
    if fits : ∀ i,lookup i<g.n then
      let p : Fin g.n → Fin g.n := fun i => ⟨lookup i,fits i⟩
      let _ := bijDecision p
      if bij : PermutationMatrix.Bijection g.n p then
        let p' : PermutationMatrix.Permutation g.n := ⟨p,bij⟩
        let _ := acceptDecision g p'
        if good : HamiltonianEncoding.accepts g p' then some ⟨p',good⟩ else none
      else none
    else none
  else none

def probe (directed mandatory : Bool) (f : CNF) (words : List (List Nat)) : Json :=
  let g := (SatPorts.output directed mandatory f).val
  let e := (SatPorts.exact directed).witnesses f
  let encoded := if mandatory then
    (List.finRange (2^f.n)).filterMap (fun code =>
      let bits := (BitCodes.equivalence f.n).decode code
      if valid : SatSubsetSum.satTruth f bits=true then
        let target := e.encode ((cnfModels f).decode ⟨bits,valid⟩)
        some (toJson (code.val,codeOrder target.val.val))
      else none)
  else []
  let read := if mandatory then words.map (fun word =>
    let gExact := (SatPorts.exact directed).map f
    match checkWord gExact.val word with
    | none => Json.null
    | some target =>
      let source := e.decode target
      toJson (BitCodes.encode f.n source.val,codeOrder (e.encode source).val.val))
  else words.map (fun word => toJson (checkWord g word).isSome)
  Json.mkObj [("n",toJson g.n),("edges",toJson (graphEdges directed mandatory f)),
    ("layout",layout mandatory f),("encode",toJson encoded),("decode",toJson read)]

def runGroup (_label : String) (cases : List (Bool × Bool × CNF × List (List Nat))) : IO Unit :=
  IO.println (toJson (cases.map (fun (directed,mandatory,f,words) => probe directed mandatory f words))).compress

end NPFormal.SatPortProbes
