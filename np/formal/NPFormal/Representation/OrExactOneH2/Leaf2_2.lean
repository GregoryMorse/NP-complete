import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool2_2 : List Nat := [12,15,18,28,39,42,57,63,66,91,93,98,107,110,127]
theorem orExactOneH2Leaf2_2 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool2_2 = true := by decide +kernel
end NPFormal.RepresentationExamples
