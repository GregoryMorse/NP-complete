import NPFormal.ThreeClauseSpectrum
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace NPFormal.OR5Signatures.S31
theorem excluded : ThreeClauseSpectrum.Excluded 3 1 := by unfold ThreeClauseSpectrum.Excluded; decide +kernel
end NPFormal.OR5Signatures.S31
