import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool1_2 : List Nat := [14,28,40,41,52,67,70,88,89,103,106,123,126]
theorem xorExactOneH2Leaf1_2 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool1_2 = true := by decide +kernel
end NPFormal.RepresentationExamples
