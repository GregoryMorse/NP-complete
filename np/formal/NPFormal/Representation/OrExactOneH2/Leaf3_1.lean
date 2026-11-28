import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool3_1 : List Nat := [12,16,28,32,40,48,57,61,64,73,94,102,105,120,125]
theorem orExactOneH2Leaf3_1 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool3_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
