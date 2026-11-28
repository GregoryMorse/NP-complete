import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool1_2 : List Nat := [12,28,30,31,57,59,62,100,101,103,106,107,110]
theorem orExactOneH2Leaf1_2 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool1_2 = true := by decide +kernel
end NPFormal.RepresentationExamples
