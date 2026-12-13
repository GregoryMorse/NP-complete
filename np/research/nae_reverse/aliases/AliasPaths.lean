import AliasTags
import FiberDecision

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

variable {S : Problem} (before : ParsimoniousReduction S satProblem) (p : S.Instance)

def pinnedRoute := (before.trans (NaeWitnesses.normalized true)).trans (reduction true)
def rawRoute := (NaeFibers.Split.through before).trans (reduction false).toUniform

theorem decideThrough : Nonempty (Solutions S p) ↔
    Nonempty (Solutions Positive ((reduction false).map
      (NaeFibers.Split.decision.map (before.map p)))) :=
  (NaeFibers.Split.decideThrough before p).trans ((reduction false).preserves_decision _)

theorem pinnedCount (a : Enumeration (Solutions S p))
    [BEq (Solutions (sourceProblem (positiveKind true)) ((pinnedRoute before).map p))]
    [LawfulBEq (Solutions (sourceProblem (positiveKind true)) ((pinnedRoute before).map p))]
    (b : Enumeration (Solutions (sourceProblem (positiveKind true)) ((pinnedRoute before).map p))) :
    a.values.length = b.values.length :=
  witness_count_eq ((pinnedRoute before).witnesses p) a b

theorem rawCount [BEq (Solutions S p)] [LawfulBEq (Solutions S p)]
    (a : Enumeration (Solutions S p)) (b : Enumeration (Solutions Positive ((rawRoute before).map p))) :
    b.values.length = a.values.length*2 ∧ b.values.length/2 = a.values.length :=
  ⟨uniform_count_eq ((rawRoute before).witnesses p) a b,
   uniform_count_recover ((rawRoute before).witnesses p) ((rawRoute before).positive p) a b⟩

end NPFormal.NaeAliases
