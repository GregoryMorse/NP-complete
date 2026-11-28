import NPFormal.Representation.OrExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def orExactOneH2Pool0_2 : List Nat := [12,15,28,31,39,44,57,62,63,72,91,101,106,116,124]
theorem orExactOneH2Leaf0_2 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] orExactOneH2Pool0_2 = true := by decide +kernel
end NPFormal.RepresentationExamples
