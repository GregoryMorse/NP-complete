import NPFormal.TripleCatalogues.ExactOne4
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev xorExactOneH1Holds := ExactOne4Holds
abbrev xorExactOneH1Worlds := ExactOne4Worlds
def xorExactOneH1Project (u : Nat) : Nat := u % 8
def xorExactOneH1Wanted (x : Nat) : Bool := #[true,false,false,true,false,true,true,false][x]?.getD false
def xorExactOneH1Positive : List Nat := [0,3,5,6]
theorem xorExactOneH1Checked : check xorExactOneH1Holds xorExactOneH1Worlds (List.range 8) xorExactOneH1Project xorExactOneH1Wanted 1 none xorExactOneH1Positive (List.range 65) = true := by decide +kernel
open TripleCatalogues
theorem xorExactOneH1Infeasible (rows : Formula (Fin 4)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .exactOne xorExactOneH1Worlds xorExactOneH1Project xorExactOneH1Wanted 1 none rows :=
  infeasible .exactOne xorExactOneH1Worlds (List.range 8) xorExactOneH1Project xorExactOneH1Wanted 1 none 65
    ExactOne4Represent xorExactOneH1Holds ExactOne4Reflected xorExactOneH1Positive xorExactOneH1Checked rows arity
end NPFormal.RepresentationExamples
