import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool2_3 : List Nat := [14,18,28,32,39,45,52,56,68,74,87,93,104,110,122]
theorem xorExactOneH2Leaf2_3 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool2_3 = true := by decide +kernel
end NPFormal.RepresentationExamples
