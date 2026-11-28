import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool1_1 : List Nat := [14,16,17,28,30,31,52,54,55,118,119,121,123,126,129]
theorem xorExactOneH2Leaf1_1 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool1_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
