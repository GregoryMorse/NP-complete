import SatPortProbes
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatPortRouteProbes
open Lean CSPRouteProbes ReductionRoute TypedGraphRoutes

def probes {P A : Problem} {directed : Bool} (id : String) (witnessCap : Nat) (route : Route P (cycleProblem directed))
    (factorOne : ∀ p,(factorTrace route p).prod=1) (prefixRoute : Route P A) (asCNF : A.Instance → CNF)
    (source : View P) : IO Unit := do
  for p in source.samples do
    let cnf := asCNF (evaluate prefixRoute p)
    let g := (evaluate route p).val
    let e := exactWitnesses route p (factorOne p)
    let checks := g.n≤witnessCap
    let witnesses := if checks then
      (source.models p).map (fun w =>
        let output := e.encode w
        Json.arr #[source.word p w,toJson (Testing.GraphCases.codeOrder output.val.val),
          source.word p (e.decode output)])
      else []
    IO.println (Json.mkObj [("route",toJson id),("source",source.data p),
      ("cnf",NumericRouteProbes.dataCNF cnf),("n",toJson g.n),
      ("edges",toJson (SatPortProbes.graphEdges directed true cnf)),
      ("factors",toJson (factorTrace route p)),("check_words",toJson (decide checks)),
      ("witnesses",toJson witnesses)]).compress

end NPFormal.SatPortRouteProbes
