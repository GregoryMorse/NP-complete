import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

open NPFormal NPFormal.CSPRouteProbes

private def allSmall : List GraphMapData.Instance :=
  [false,true].flatMap (fun directed =>
    (List.range 3).flatMap (fun n => (List.range 3).flatMap (fun h =>
      (List.range (2^(Testing.GraphCases.positions n directed).length)).flatMap (fun p =>
        (List.range (2^(Testing.GraphCases.positions h directed).length)).map
          (graphMapCase directed n p h)))))

private def direct (mode : GraphMapRelations.Mode) (id : String) : IO Unit :=
  let route : ReductionRoute.Route (GraphMapData.problem mode) CSPCNF.binaryProblem :=
    .cons (GraphMapTables.toBinary mode).toUniform (.identity _)
  probes id route (fun _ => rfl) { mappingView mode with samples := allSmall ++ mapSamples } (binaryView [])

def main : IO Unit := do
  direct .homomorphism "GM06-graph-homomorphism"
  direct .subgraph "GM06-subgraph-isomorphism"
  direct .induced "GM06-induced-subgraph-isomorphism"
