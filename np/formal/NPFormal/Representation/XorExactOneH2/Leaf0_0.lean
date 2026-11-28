import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool0_0 : List Nat := [14,15,17,28,29,31,52,53,55,115,116,121,124,125,128]
theorem xorExactOneH2Leaf0_0 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool0_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
