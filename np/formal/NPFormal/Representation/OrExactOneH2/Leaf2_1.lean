import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool2_1 : List Nat := [12,28,29,32,57,60,61,99,102,104,105,107,110]
theorem orExactOneH2Leaf2_1 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool2_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
