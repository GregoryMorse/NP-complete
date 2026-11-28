import NPFormal.TripleCatalogues.ExactOne5
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev orExactOneH2Holds := ExactOne5Holds
abbrev orExactOneH2Worlds := ExactOne5Worlds
def orExactOneH2Project (u : Nat) : Nat := u % 8
def orExactOneH2Wanted (x : Nat) : Bool := #[true,false,false,false,false,true,true,true][x]?.getD false
def orExactOneH2Positive : List Nat := [0,5,6,7]
end NPFormal.RepresentationExamples
