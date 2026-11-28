import NPFormal.SubsetChecked
import NPFormal.Testing.ILPCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.Testing.PolarityCases
open SubsetDuality Testing.SubsetCases

def encodingName : SubsetPolarity.Encoding → String
  | .payload => "payload"
  | .unit => "unit-rhs"
  | .identity => "identity"

def truth (p : BinaryILP.Instance) : List Bool :=
  (List.range (2^p.n)).map (fun u =>
    let w := values p.n u
    let _ := Testing.ILPCases.acceptDecision p w
    decide (BinaryILP.accepts p w))

def sourceTruth (kind : Kind) (p : Instance) : List Bool :=
  (List.range (2^p.graph.n)).map (fun u =>
    let w := values p.graph.n u
    let _ := validDecision kind p w
    decide (valid kind p w))

def fieldFrontier (targets : List BinaryILP.Instance) : List (Nat × Nat) :=
  let fields := (targets.map (fun p => (p.coefficientBits,p.rhsBits))).eraseDups
  fields.filter (fun point => !(fields.any (fun q =>
    decide (q≠point) && decide (q.1≤point.1 ∧ q.2≤point.2))))

end NPFormal.Testing.PolarityCases
