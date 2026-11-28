import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool0_0 : List Nat := [12,15,17,28,39,41,57,63,65,91,92,97,108,109,128]
theorem orExactOneH2Leaf0_0 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool0_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
