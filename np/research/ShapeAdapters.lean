import TripleBridge
import SatCliquePartitions
import NPFormal.Hamiltonian.TypedGraphRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ShapeAdapters
open TripleBridge

def sat : ParsimoniousReduction satProblem satProblem := .refl _

def three : ParsimoniousReduction NumericRoutes.threeSatProblem NumericRoutes.threeSatProblem := .refl _

def cycle (directed : Bool) :
    ParsimoniousReduction (TypedGraphRoutes.cycleProblem directed) (TypedGraphRoutes.cycleProblem directed) := .refl _

private def dropPositivity (src dst : Kind) (signed : dst.positive=false)
    (sameRelation : src.exact=dst.exact) (samePin : src.normalized=dst.normalized) :
    ParsimoniousReduction (sourceProblem src) (sourceProblem dst) where
  map p := ⟨p.val,by simp [Kind.wellFormed,signed]⟩
  witnesses p := (WitnessEquiv.refl (Fin p.val.n → Bool)).restrict _ _ (fun w => by
    change accepts src p.val w=true ↔ accepts dst p.val w=true
    simp only [accepts,sameRelation,samePin])

def signedExactOne : ParsimoniousReduction (sourceProblem .positiveExactOne) (sourceProblem .exactOne) :=
  dropPositivity _ _ rfl rfl rfl

def signedNae : ParsimoniousReduction (sourceProblem .positiveNae) (sourceProblem .nae) :=
  dropPositivity _ _ rfl rfl rfl

def signedNormalizedNae :
    ParsimoniousReduction (sourceProblem .normalizedPositiveNae) (sourceProblem .normalizedNae) :=
  dropPositivity _ _ rfl rfl rfl

def normalizedColor : ParsimoniousReduction PalettePermutations.normalizedProblem CliquePartitionWords.colorProblem :=
  SatCliquePartitions.paletteView

end NPFormal.ShapeAdapters
