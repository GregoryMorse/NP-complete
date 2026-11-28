import NPFormal.TripleCatalogues.ExactOne3
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev xorExactOneH0Holds := ExactOne3Holds
abbrev xorExactOneH0Worlds := ExactOne3Worlds
def xorExactOneH0Project (u : Nat) : Nat := u % 8
def xorExactOneH0Wanted (x : Nat) : Bool := #[true,false,false,true,false,true,true,false][x]?.getD false
def xorExactOneH0Positive : List Nat := [0,3,5,6]
theorem xorExactOneH0Checked : check xorExactOneH0Holds xorExactOneH0Worlds (List.range 8) xorExactOneH0Project xorExactOneH0Wanted 1 none xorExactOneH0Positive (List.range 27) = true := by decide +kernel
open TripleCatalogues
theorem xorExactOneH0Infeasible (rows : Formula (Fin 3)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .exactOne xorExactOneH0Worlds xorExactOneH0Project xorExactOneH0Wanted 1 none rows :=
  infeasible .exactOne xorExactOneH0Worlds (List.range 8) xorExactOneH0Project xorExactOneH0Wanted 1 none 27
    ExactOne3Represent xorExactOneH0Holds ExactOne3Reflected xorExactOneH0Positive xorExactOneH0Checked rows arity
end NPFormal.RepresentationExamples
