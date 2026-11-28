import NPFormal.TripleCatalogues.ExactOne3
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev orExactOneH0Holds := ExactOne3Holds
abbrev orExactOneH0Worlds := ExactOne3Worlds
def orExactOneH0Project (u : Nat) : Nat := u % 8
def orExactOneH0Wanted (x : Nat) : Bool := #[true,false,false,false,false,true,true,true][x]?.getD false
def orExactOneH0Positive : List Nat := [0,5,6,7]
theorem orExactOneH0Checked : check orExactOneH0Holds orExactOneH0Worlds (List.range 8) orExactOneH0Project orExactOneH0Wanted 1 none orExactOneH0Positive (List.range 27) = true := by decide +kernel
open TripleCatalogues
theorem orExactOneH0Infeasible (rows : Formula (Fin 3)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .exactOne orExactOneH0Worlds orExactOneH0Project orExactOneH0Wanted 1 none rows :=
  infeasible .exactOne orExactOneH0Worlds (List.range 8) orExactOneH0Project orExactOneH0Wanted 1 none 27
    ExactOne3Represent orExactOneH0Holds ExactOne3Reflected orExactOneH0Positive orExactOneH0Checked rows arity
end NPFormal.RepresentationExamples
