import NPFormal.GraphMap.GraphMapCompactCNF
import NPFormal.Testing.GraphMapCNFProbe
set_option autoImplicit false
set_option warningAsError true

open NPFormal NPFormal.CSPRouteProbes NPFormal.GraphMapCNFProbe

private def sourceView (mode : GraphMapRelations.Mode) : View (GraphMapData.problem mode) :=
  { mappingView mode with samples := boundaries ++ mapSamples ++ [
      graphMapCase false 2 1 4 25,graphMapCase true 2 1 4 3,
      graphMapCase true 2 3 4 9, graphMapCase false 1 0 4 0, graphMapCase false 1 0 5 0] }

private def direct (mode : GraphMapRelations.Mode) (kind : String) : IO Unit := do
  let raw : ReductionRoute.Route (GraphMapData.problem mode) satProblem :=
    .cons (GraphMapOneHotReduction.reduction mode).toUniform (.identity _)
  probes s!"GM07-{kind}-sat-direct-forbidden" raw (fun _ => rfl) (sourceView mode) satView
  let compact : ReductionRoute.Route (GraphMapData.problem mode) satProblem :=
    .cons (GraphMapCompactCNF.compactSAT mode).toUniform (.identity _)
  probes s!"GM07-{kind}-sat-compact-forbidden" compact (fun _ => rfl) (sourceView mode) satView
  let bounded : ReductionRoute.Route (GraphMapData.problem mode) NumericRoutes.threeSatProblem :=
    .cons (GraphMapCompactCNF.compactThree mode).toUniform (.identity _)
  probes s!"GM07-{kind}-3sat-compact-forbidden" bounded (fun _ => rfl) (sourceView mode) threeView

def main : IO Unit := do
  direct .homomorphism "graph-homomorphism"
  direct .subgraph "subgraph-isomorphism"
  direct .induced "induced-subgraph-isomorphism"
