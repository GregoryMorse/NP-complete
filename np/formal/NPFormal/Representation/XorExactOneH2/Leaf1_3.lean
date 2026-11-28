import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool1_3 : List Nat := [14,16,28,30,41,47,52,54,70,74,89,95,106,110,118]
theorem xorExactOneH2Leaf1_3 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool1_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
