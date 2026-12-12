import DeletionFallbackSelector
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionMeasuredChoice
open DeletionFallbackSelector (Candidate GraphRecipe Score score selectGraph)

/-- A recipe can give its exact comparison score before serializing its CNF. -/
structure Plan (W : Type) (P : Problem) (tape : P.Instance → CNF) where
  measure : Score
  emit : Unit → Candidate W P
  measured : measure = score (tape (emit ()).output)

def select {W : Type} {P : Problem} {tape : P.Instance → CNF}
    (cycles reach : Plan W P tape) : GraphRecipe × Candidate W P :=
  if cycles.measure.LE reach.measure then (.cycles,cycles.emit ())
  else (.reachability,reach.emit ())

theorem select_agrees {W : Type} {P : Problem} {tape : P.Instance → CNF}
    (cycles reach : Plan W P tape) :
    select cycles reach = selectGraph tape .auto (some cycles.emit) reach.emit := by
  simp [select,selectGraph,cycles.measured,reach.measured]

theorem minimum {W : Type} {P : Problem} {tape : P.Instance → CNF}
    (cycles reach : Plan W P tape) :
    let achieved := score (tape (select cycles reach).2.output)
    achieved.LE cycles.measure ∧ achieved.LE reach.measure := by
  rw [select_agrees,cycles.measured,reach.measured]
  exact DeletionFallbackSelector.graph_auto_minimum tape cycles.emit reach.emit

end NPFormal.DeletionMeasuredChoice
