import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool2_1 : List Nat := [14,28,39,42,52,68,69,87,90,104,105,123,126]
theorem xorExactOneH2Leaf2_1 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool2_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
