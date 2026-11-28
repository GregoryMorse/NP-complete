import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool3_3 : List Nat := [14,16,18,28,30,32,52,54,56,118,120,122,124,125,130]
theorem xorExactOneH2Leaf3_3 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool3_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
