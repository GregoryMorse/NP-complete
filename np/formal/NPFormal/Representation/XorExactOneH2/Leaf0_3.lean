import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool0_3 : List Nat := [14,28,39,41,52,68,70,87,89,104,106,124,125]
theorem xorExactOneH2Leaf0_3 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool0_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
