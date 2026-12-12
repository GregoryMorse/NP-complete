import WalkDispatch
import OneHotPrefixGuards
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkGuardedPrefix
open WalkWords WalkDomains WalkLiveCNF GadgetSubstitution GuardedPrograms

theorem live_guard (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) :
    GuardedDecisionPrefix.Guard (WalkLiveCNF.output g cyclic false false large) := by
  change GuardedDecisionPrefix.Guard
    (GuardedPrograms.output (sourceConstraints
      (VariableOneHot.sequence (fun _ => false) (exactlyOneRows g cyclic)).script
      (WalkClauseRows.assertions g cyclic large)))
  rw [OneHotPrefixGuards.raw_tape]
  apply OneHotPrefixGuards.guarded_rows
  intro r found
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp found
  simpa only [List.length_map] using WalkWidth.test_width g cyclic large old mem

def live (cyclic : Bool) : ParsimoniousReduction (WalkLiveCNF.liveProblem cyclic) NumericRoutes.threeSatProblem :=
  GuardedDecisionPrefix.reduction (WalkLiveCNF.reduction cyclic false false)
    (fun g => live_guard g.graph cyclic g.order)

theorem branch_guard (g : WalkWords.Instance) (cyclic : Bool) :
    (WalkDispatch.build g cyclic false false).branch=.live →
      GuardedDecisionPrefix.Guard (WalkDispatch.build g cyclic false false).formula := by
  unfold WalkDispatch.build
  split
  · intro no
    cases no
  · split
    · rename_i fits one
      have only := WalkDispatch.path_only g cyclic (by omega)
      cases only.1
      intro no
      cases no
    · split
      · split
        · intro no
          cases no
        · rename_i fit notOne empty low
          have only := WalkDispatch.path_only g cyclic (by omega)
          cases only.1
          intro no
          cases no
      · split
        · dsimp only
          split
          · intro no
            cases no
          · split
            · split
              · rename_i fits notOne notEmpty symmetry small h forest
                cases h.1
                intro no
                cases no
              · exact fun _ => live_guard g cyclic _
            · exact fun _ => live_guard g cyclic _
        · exact fun _ => live_guard g cyclic _

def route (cyclic : Bool) : ParsimoniousReduction (boundedProblem cyclic) NumericRoutes.threeSatProblem where
  map g :=
    let b := WalkDispatch.build g cyclic false false
    if b.branch=.live then TypedCNF.decisionPrefix.map b.formula else (WalkDispatch.three cyclic true).map g
  witnesses g := by
    let b := WalkDispatch.build g cyclic false false
    change WitnessEquiv _ (Solutions NumericRoutes.threeSatProblem
      (if b.branch=.live then TypedCNF.decisionPrefix.map b.formula else (WalkDispatch.three cyclic true).map g))
    split
    · rename_i liveBranch
      exact b.codec.trans (GuardedDecisionPrefix.asExact b.formula (branch_guard g cyclic liveBranch))
    · exact (WalkDispatch.three cyclic true).witnesses g

def path : ParsimoniousReduction RegisteredLongestPath.problem NumericRoutes.threeSatProblem :=
  sourcePath.trans (route false)

def cycle : ParsimoniousReduction SpanningLongestCycle.problem NumericRoutes.threeSatProblem :=
  sourceCycle.trans (route true)

end NPFormal.WalkGuardedPrefix
