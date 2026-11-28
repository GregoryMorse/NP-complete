import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.GraphMapCNFProbe
open CSPRouteProbes

def boundaries : List GraphMapData.Instance :=
  [false,true].flatMap (fun directed =>
    (List.range 3).flatMap (fun n => (List.range 3).flatMap (fun h =>
      (List.range (2^(Testing.GraphCases.positions n directed).length)).flatMap (fun p =>
        (List.range (2^(Testing.GraphCases.positions h directed).length)).map
          (graphMapCase directed n p h)))))

def satView : View satProblem where
  samples := []
  data f := Lean.Json.mkObj [("n",Lean.toJson f.n),
    ("clauses",Lean.toJson (f.clauses.map (fun c => c.map
      (fun l => if l.positive then (l.index.val+1 : Int) else -(l.index.val+1 : Int)))))]
  worlds f := 2^f.n
  models f := (OrdinaryCNF.enumeration f).values
  word f w := Lean.toJson (BitCodes.encode f.n w.val)

def threeView : View NumericRoutes.threeSatProblem where
  samples := []
  data f := satView.data f.val
  worlds f := satView.worlds f.val
  models f := satView.models f.val
  word f w := satView.word f.val w

end NPFormal.GraphMapCNFProbe
