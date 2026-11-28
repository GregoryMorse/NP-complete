import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool0_3 : List Nat := [12,28,29,31,57,60,62,99,101,104,106,108,109]
theorem orExactOneH2Leaf0_3 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool0_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
