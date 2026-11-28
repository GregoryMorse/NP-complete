import NPFormal.Representation.XorExactOneH2.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
def xorExactOneH2Pool2_0 : List Nat := [14,15,28,29,42,45,52,53,69,71,90,93,105,107,115]
theorem xorExactOneH2Leaf2_0 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] xorExactOneH2Pool2_0 = true := by decide +kernel
end NPFormal.RepresentationExamples
