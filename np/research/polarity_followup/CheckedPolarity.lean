import NPFormal.SubsetPolaritySelection
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.CheckedPolarityPrototype
open SubsetDuality SubsetRows VertexSubsets

def acceptable (kind : Kind) (p : Instance) (k : Nat) (proposal : Fin p.graph.n → Bool) : Bool :=
  decide (card proposal=k) && !(SubsetFieldWidths.edgeRHSPositive kind p proposal)

def chosenMask (kind : Kind) (p : Instance) (k : Nat) (proposal : Fin p.graph.n → Bool) :
    Fin p.graph.n → Bool :=
  if acceptable kind p k proposal then proposal else FiniteSelections.ofSize p.graph.n k

def target (kind : Kind) (p : Instance) (k : Nat) (proposal : Fin p.graph.n → Bool) :=
  BooleanSwitch.output (rowOutput kind p true) (chosenMask kind p k proposal)

def witnesses (kind : Kind) (p : Instance) (k : Nat) (proposal : Fin p.graph.n → Bool) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (target kind p k proposal)) :=
  (SubsetILP.rawWitnesses kind p).trans
    (BooleanSwitch.witnesses (rowOutput kind p true) (chosenMask kind p k proposal))

theorem accepted_rhs (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (proposal : Fin p.graph.n → Bool) (accepted : acceptable kind p k proposal=true) :
    (SubsetFieldWidths.emitted kind p true proposal).rhsBits=1 := by
  have both : decide (card proposal=k)=true ∧ (!(SubsetFieldWidths.edgeRHSPositive kind p proposal))=true := by
    simpa only [acceptable,Bool.and_eq_true] using accepted
  have selected : card proposal=k := of_decide_eq_true both.1
  have clear : SubsetFieldWidths.edgeRHSPositive kind p proposal=false := by
    cases value : SubsetFieldWidths.edgeRHSPositive kind p proposal <;> simp_all
  rw [SubsetFieldWidths.rhs_bits]
  simp [SubsetFieldWidths.rhsWidth,SubsetFieldWidths.shiftedBound,clear,selected,bound,
    SignedWidths.zero_width]

theorem accepted_optimal (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (proposal : Fin p.graph.n → Bool) (accepted : acceptable kind p k proposal=true)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p) (other : Fin p.graph.n → Bool) :
    ILPCosts.Below (target kind p k proposal) (SubsetFieldWidths.emitted kind p true other) := by
  simp only [target,chosenMask,accepted,ite_true]
  exact SubsetSwitch.one_optimal kind p proposal other e member (accepted_rhs kind p k bound proposal accepted)

theorem never_worse_than_prefix (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (proposal : Fin p.graph.n → Bool)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p) :
    ILPCosts.Below (target kind p k proposal)
      (SubsetFieldWidths.emitted kind p true (FiniteSelections.ofSize p.graph.n k)) := by
  by_cases accepted : acceptable kind p k proposal=true
  · exact accepted_optimal kind p k bound proposal accepted e member _
  · simp only [target,chosenMask,ite_eq_right accepted]
    exact ILPCosts.refl _

theorem rhs_capacity (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (upper : k≤p.graph.n) (proposal : Fin p.graph.n → Bool) :
    (target kind p k proposal).rhsBits≤2 := by
  by_cases accepted : acceptable kind p k proposal=true
  · simp only [target,chosenMask,accepted,ite_true]
    have width := accepted_rhs kind p k bound proposal accepted
    dsimp only [SubsetFieldWidths.emitted] at width
    omega
  · simp only [target,chosenMask,ite_eq_right accepted]
    exact SubsetSwitch.prefix_rhs kind p k bound upper

end NPFormal.CheckedPolarityPrototype

#print axioms NPFormal.CheckedPolarityPrototype.witnesses
#print axioms NPFormal.CheckedPolarityPrototype.never_worse_than_prefix
#print axioms NPFormal.CheckedPolarityPrototype.rhs_capacity
