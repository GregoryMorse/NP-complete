import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool2_3 : List Nat := [12,18,28,29,42,45,57,60,66,74,98,99,104,117,126]
theorem orExactOneH2Leaf2_3 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool2_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
