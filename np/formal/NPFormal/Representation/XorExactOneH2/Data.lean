import NPFormal.TripleCatalogues.ExactOne5
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev xorExactOneH2Holds := ExactOne5Holds
abbrev xorExactOneH2Worlds := ExactOne5Worlds
def xorExactOneH2Project (u : Nat) : Nat := u % 8
def xorExactOneH2Wanted (x : Nat) : Bool := #[true,false,false,true,false,true,true,false][x]?.getD false
def xorExactOneH2Positive : List Nat := [0,3,5,6]
end NPFormal.RepresentationExamples
