import NPFormal.CSP.CSPPrefixNormal
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TableEndpoints
open FiniteDomainTables HiddenTableLayout

abbrev finiteProblem := HiddenTableLayout.sourceProblem

def Binary (p : Instance) : Prop :=
  ∀ t∈p.tables,t.scope.length≤2

def binaryProblem : Problem where
  Instance := {p : finiteProblem.Instance // Binary p.val}
  Witness p := finiteProblem.Witness p.val
  valid p w := finiteProblem.valid p.val w

def satToCSP : ParsimoniousReduction satProblem finiteProblem :=
  CSPPrefixNormal.typedPrefix

def threeToCSP : ParsimoniousReduction NumericRoutes.threeSatProblem finiteProblem :=
  TypedCNF.inclusion.trans satToCSP

def toBinary : ParsimoniousReduction finiteProblem binaryProblem where
  map p := ⟨⟨output p.val,emitted_normalized p.val p.property⟩,binary_width p.val⟩
  witnesses p := witnesses p.val p.property

def toFinite : ParsimoniousReduction binaryProblem finiteProblem where
  map := Subtype.val
  witnesses p := WitnessEquiv.refl (Solutions finiteProblem p.val)

theorem finite_round_trip (p : binaryProblem.Instance) :
    (toFinite.map p).val=p.val.val := rfl

theorem binary_shape (p : finiteProblem.Instance) :
    ((toBinary.map p).val.val).n=p.val.n+(wide p.val).length ∧
    ((toBinary.map p).val.val).tables.length=
      (small p.val).length+((wide p.val).map (fun t => t.scope.length)).sum :=
  parameters p.val

end NPFormal.TableEndpoints
