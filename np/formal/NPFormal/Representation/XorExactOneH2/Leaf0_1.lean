import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool0_1 : List Nat := [14,17,28,31,39,44,52,55,68,73,87,92,104,109,121]
theorem xorExactOneH2Leaf0_1 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool0_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
