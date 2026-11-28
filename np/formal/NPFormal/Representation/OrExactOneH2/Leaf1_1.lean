import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool1_1 : List Nat := [12,16,17,28,40,41,57,64,65,94,95,97,107,110,129]
theorem orExactOneH2Leaf1_1 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool1_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
