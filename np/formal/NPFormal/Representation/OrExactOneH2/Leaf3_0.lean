import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool3_0 : List Nat := [12,28,30,32,57,59,61,100,102,103,105,108,109]
theorem orExactOneH2Leaf3_0 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool3_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
