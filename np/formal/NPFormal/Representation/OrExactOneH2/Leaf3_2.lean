import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool3_2 : List Nat := [12,18,28,30,42,48,57,59,66,72,98,100,103,120,124]
theorem orExactOneH2Leaf3_2 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool3_2 = true := by decide +kernel
end NPFormal.RepresentationExamples
