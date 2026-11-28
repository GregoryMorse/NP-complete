import NPFormal.ParityCensus
set_option autoImplicit false
set_option warningAsError true

/-! Compatibility names for the former staged census. The proofs now live in
NPFormal.ParityCensus; ordinary-CNF transport and bounds are in ParityBounds.
-/
namespace NPFormal.Research.ParitySliceCapacity
export NPFormal.ParityCensus (evenWorlds chosen majority closed code maximumMasks
  capacity maximum_patterns maximum_balanced fixed_capacity)
#print axioms NPFormal.Research.ParitySliceCapacity.capacity
#print axioms NPFormal.Research.ParitySliceCapacity.maximum_patterns
#print axioms NPFormal.Research.ParitySliceCapacity.maximum_balanced
#print axioms NPFormal.Research.ParitySliceCapacity.fixed_capacity
end NPFormal.Research.ParitySliceCapacity
