import TerminalRoutes
import SatPortProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TerminalProbes
open Lean TerminalPort SatPortProbes Testing.GraphCases NumericRouteProbes

def ends : List TerminalPort.End :=
  [.dhc,.uhc,.dhp,.st,.uhp,.path,.cycle,.tsp true,.tsp false]

def edges (f : CNF) : List (Nat × Nat) :=
  if ok : ExactOneEmission.bad f=false then
    if live : 0<f.n then sparseGraph true (tape f) (WitnessEquiv.refl _) true (positive f ok live)
    else [(0,1),(1,0)]
  else []

def observe (p : CNF) (strict : Bool) : Json :=
  let f := ClauseMaxSat.emit (ClauseFrontier.output p) strict
  let plans := [Plan.optional, Plan.terminal, Plan.pinned]
  let dims := plans.map fun plan => ends.map fun k => cost k plan f
  let actual := if (undirectedSize .terminal f).1 ≤ 15 then
    ends.map (fun k => measured k .terminal f) else []
  let e := (exactVia (ParsimoniousReduction.refl satProblem) directed).witnesses p
  let u := (strictVia (ParsimoniousReduction.refl satProblem) directed).witnesses p
  let pairs := if (size .terminal f).1≤45 && p.n≤4 then
    (List.finRange (2^p.n)).flatMap fun code =>
      let bits := (BitCodes.equivalence p.n).decode code
      if valid : SatSubsetSum.satTruth p bits=true then
        let w := (cnfModels p).decode ⟨bits,valid⟩
        if strict then
          (List.finRange 2).map fun tag =>
            let tour := u.decode (w,tag)
            let back := u.encode tour
            Json.arr #[toJson code.val,toJson tag.val,toJson (codeOrder tour.val.val),
              toJson (BitCodes.encode p.n back.1.val),toJson back.2.val]
        else
          let tour := e.encode w
          [Json.arr #[toJson code.val,toJson 0,toJson (codeOrder tour.val.val),
             toJson (BitCodes.encode p.n (e.decode tour).val),toJson 0]]
      else []
    else []
  Json.arr #[toJson f.n,toJson (codeFormula f),toJson (tape f).n,toJson (codeFormula (tape f)),
    toJson dims,toJson actual,toJson (edges f),toJson pairs]

def probe (_label : String) (p : CNF) : IO Unit := do
  IO.println (Json.arr #[observe p false,observe p true]).compress

end NPFormal.TerminalProbes
