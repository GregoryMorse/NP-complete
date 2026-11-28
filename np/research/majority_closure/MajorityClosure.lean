import NPFormal.MajorityClosure

-- Compatibility namespace; the canonical module owns these proofs.
namespace NPFormal.Research.MajorityClosure
export NPFormal.MajorityClosure (
  majority combine Closed signed_eval binary_or
  row_closed evaluate_eq formula_closed project Projected
  projected_closed obstruction width_lower fiberCount fiberCount_positive
  Counted counted_projected counted_width_lower coded_projected coded_width_lower
  bits halfAdder fullAdder xorGate andGate
  orGate halfAdder_not_closed fullAdder_not_closed xorGate_not_closed andGate_not_closed
  orGate_not_closed halfAdder_no_width_two fullAdder_no_width_two xorGate_no_width_two andGate_no_width_two
  orGate_no_width_two zero_factor_counterexample)
end NPFormal.Research.MajorityClosure
