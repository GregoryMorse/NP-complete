import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool1_3 : List Nat := [12,16,28,31,40,47,57,62,64,74,94,101,106,119,126]
theorem orExactOneH2Leaf1_3 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool1_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
