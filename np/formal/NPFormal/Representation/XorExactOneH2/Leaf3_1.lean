import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool3_1 : List Nat := [14,16,28,30,42,48,52,54,69,73,90,96,105,109,118]
theorem xorExactOneH2Leaf3_1 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool3_1 = true := by decide +kernel
end NPFormal.RepresentationExamples
