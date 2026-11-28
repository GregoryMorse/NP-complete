import NPFormal.GraphMap.BinaryPlanCompiler
import NPFormal.Testing.GraphMapCNFProbe
set_option autoImplicit false
set_option warningAsError true

open NPFormal NPFormal.CSPRouteProbes NPFormal.GraphMapCNFProbe

private def cases : List GraphMapData.Instance :=
  boundaries ++ mapSamples ++ [
    graphMapCase true 2 1 3 1, graphMapCase true 2 1 4 241,
    graphMapCase false 2 1 4 18, graphMapCase true 2 3 4 9,
    graphMapCase false 1 0 5 0, graphMapCase true 2 1 5 4,
    graphMapCase true 2 1 9 1, graphMapCase true 2 1 17 1]

private def direct (mode : GraphMapRelations.Mode) (kind : String) : IO Unit := do
  let source := { mappingView mode with samples := cases }
  for prefer in [false,true] do
    let label := if prefer then "supports" else "forbidden"
    let raw : ReductionRoute.Route (GraphMapData.problem mode) satProblem :=
      .cons (BinaryPlanCompiler.reduction false prefer mode).toUniform (.identity _)
    let narrow : ReductionRoute.Route (GraphMapData.problem mode) NumericRoutes.threeSatProblem :=
      .cons (BinaryPlanCompiler.three prefer mode).toUniform (.identity _)
    probes s!"GM07-{kind}-sat-binary-{label}" raw (fun _ => rfl) source satView
    probes s!"GM07-{kind}-3sat-binary-{label}" narrow (fun _ => rfl) source threeView

def main : IO Unit := do
  direct .homomorphism "graph-homomorphism"
  direct .subgraph "subgraph-isomorphism"
  direct .induced "induced-subgraph-isomorphism"
