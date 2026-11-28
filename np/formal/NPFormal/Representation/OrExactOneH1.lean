import NPFormal.TripleCatalogues.ExactOne4
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev orExactOneH1Holds := ExactOne4Holds
abbrev orExactOneH1Worlds := ExactOne4Worlds
def orExactOneH1Project (u : Nat) : Nat := u % 8
def orExactOneH1Wanted (x : Nat) : Bool := #[true,false,false,false,false,true,true,true][x]?.getD false
def orExactOneH1Positive : List Nat := [0,5,6,7]
theorem orExactOneH1Checked : check orExactOneH1Holds orExactOneH1Worlds (List.range 8) orExactOneH1Project orExactOneH1Wanted 1 none orExactOneH1Positive (List.range 65) = true := by decide +kernel
open TripleCatalogues
theorem orExactOneH1Infeasible (rows : Formula (Fin 4)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .exactOne orExactOneH1Worlds orExactOneH1Project orExactOneH1Wanted 1 none rows :=
  infeasible .exactOne orExactOneH1Worlds (List.range 8) orExactOneH1Project orExactOneH1Wanted 1 none 65
    ExactOne4Represent orExactOneH1Holds ExactOne4Reflected orExactOneH1Positive orExactOneH1Checked rows arity
end NPFormal.RepresentationExamples
