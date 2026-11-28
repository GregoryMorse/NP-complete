import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool3_3 : List Nat := [12,16,18,28,40,42,57,64,66,94,96,98,108,109,130]
theorem orExactOneH2Leaf3_3 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool3_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
