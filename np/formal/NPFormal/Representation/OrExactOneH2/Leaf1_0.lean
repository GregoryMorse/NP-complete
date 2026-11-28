import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool1_0 : List Nat := [12,17,28,30,41,47,57,59,65,71,97,100,103,119,123]
theorem orExactOneH2Leaf1_0 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool1_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
