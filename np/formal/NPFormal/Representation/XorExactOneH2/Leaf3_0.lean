import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool3_0 : List Nat := [14,28,40,42,52,67,69,88,90,103,105,124,125]
theorem xorExactOneH2Leaf3_0 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool3_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
