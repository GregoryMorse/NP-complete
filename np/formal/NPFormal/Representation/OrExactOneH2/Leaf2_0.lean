import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool2_0 : List Nat := [12,15,28,32,39,45,57,61,63,71,91,102,105,117,123]
theorem orExactOneH2Leaf2_0 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool2_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
