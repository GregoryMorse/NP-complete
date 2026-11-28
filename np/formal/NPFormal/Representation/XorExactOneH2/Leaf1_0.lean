import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool1_0 : List Nat := [14,17,28,31,40,47,52,55,67,71,88,95,103,107,121]
theorem xorExactOneH2Leaf1_0 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool1_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
