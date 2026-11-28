import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool0_1 : List Nat := [12,17,28,29,41,44,57,60,65,73,97,99,104,116,125]
theorem orExactOneH2Leaf0_1 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool0_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
