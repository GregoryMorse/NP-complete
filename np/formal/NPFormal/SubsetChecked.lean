import NPFormal.CheckedPolarity
import NPFormal.SubsetGreedy
import NPFormal.SubsetMaskBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetChecked
open SubsetDuality SubsetRows SubsetKernels SubsetPolarity SubsetPolaritySelection VertexSubsets

def Eligible (kind : Kind) (p : Instance) (encoding : Encoding) : Prop :=
  encoding≠.identity ∧ Regular kind p ∧ keepCard kind p=true ∧ conflicts kind p≠[] ∧
    SubsetFieldWidths.edgeRHSPositive kind p (rowMask kind p encoding)=true

instance eligibleDecision (kind : Kind) (p : Instance) (encoding : Encoding) : Decidable (Eligible kind p encoding) := by
  unfold Eligible Regular
  infer_instance

def output (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool) : BinaryILP.Instance :=
  if Eligible kind p encoding then CheckedPolarity.target kind p p.bound.toNat proposal
  else SubsetPolarity.output kind p encoding

def selectedMask (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool) : Fin p.graph.n → Bool :=
  if Eligible kind p encoding then CheckedPolarity.chosenMask kind p p.bound.toNat proposal
  else rowMask kind p encoding

def witnesses (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (output kind p encoding proposal)) := by
  by_cases use : Eligible kind p encoding
  · simp only [output,ite_eq_left use]
    exact CheckedPolarity.witnesses kind p p.bound.toNat proposal
  · simp only [output,ite_eq_right use]
    exact (SubsetPolarity.reduction kind encoding).witnesses p

def production (kind : Kind) (p : Instance) (encoding : Encoding) :=
  output kind p encoding (SubsetGreedy.proposal kind p)

def reduction (kind : Kind) (encoding : Encoding) : ParsimoniousReduction (problem kind) BinaryILP.problem where
  map p := production kind p encoding
  witnesses p := witnesses kind p encoding (SubsetGreedy.proposal kind p)

theorem count_eq (kind : Kind) (p : Instance) (encoding : Encoding)
    [BEq (Solutions BinaryILP.problem (production kind p encoding))]
    [LawfulBEq (Solutions BinaryILP.problem (production kind p encoding))]
    (original : Enumeration (Solutions (problem kind) p))
    (transformed : Enumeration (Solutions BinaryILP.problem (production kind p encoding))) :
    original.values.length=transformed.values.length := by
  let e : WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (production kind p encoding)) :=
    (reduction kind encoding).witnesses p
  exact witness_count_eq e original transformed

theorem fallback (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool)
    (skip : ¬Eligible kind p encoding) : output kind p encoding proposal=SubsetPolarity.output kind p encoding :=
  ite_eq_right skip

theorem dominance (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool) :
    ILPCosts.Below (output kind p encoding proposal) (SubsetPolarity.output kind p encoding) := by
  by_cases use : Eligible kind p encoding
  · have chosen := use
    obtain ⟨active,regular,kept,nonempty,_⟩ := use
    have interval := regular_nat kind p regular kept
    have edge : ∃ e, e∈conflicts kind p := by
      cases table : conflicts kind p with
      | nil => exact False.elim (nonempty table)
      | cons e rest => exact ⟨e,by simp [table]⟩
    obtain ⟨e,member⟩ := edge
    rw [output,ite_eq_left chosen,output_nonempty kind p regular kept nonempty encoding active]
    exact CheckedPolarity.never_worse_than_prefix kind p p.bound.toNat interval.2.2 proposal e member
  · rw [fallback kind p encoding proposal use]
    exact ILPCosts.refl _

theorem payload_below_raw (kind : Kind) (p : Instance) (proposal : Fin p.graph.n → Bool) :
    BinaryILP.payload (output kind p .payload proposal)≤BinaryILP.payload (SubsetILP.output kind p false) :=
  Nat.le_trans (dominance kind p .payload proposal).2.2.2.2.2 (SubsetPolaritySelection.payload_below_raw kind p)

theorem unit_capacity (kind : Kind) (p : Instance) (proposal : Fin p.graph.n → Bool) :
    (output kind p .unit proposal).coefficientBits≤2 ∧ (output kind p .unit proposal).rhsBits≤2 := by
  have order := dominance kind p .unit proposal
  have old := SubsetPolaritySelection.unit_capacity kind p
  exact ⟨Nat.le_trans order.2.2.2.1 old.1,Nat.le_trans order.2.2.2.2.1 old.2⟩

def expected (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool) : SubsetILPBounds.Parameters :=
  if Eligible kind p encoding then SubsetMaskBounds.vector kind p true (CheckedPolarity.chosenMask kind p p.bound.toNat proposal)
  else SubsetPolarityBounds.expected kind p encoding

theorem output_parameters (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool) :
    SubsetILPBounds.parameters (output kind p encoding proposal)=expected kind p encoding proposal := by
  by_cases use : Eligible kind p encoding
  · simp only [output,expected,ite_eq_left use]
    exact SubsetMaskBounds.parameters kind p true (CheckedPolarity.chosenMask kind p p.bound.toNat proposal)
  · simp only [output,expected,ite_eq_right use]
    exact SubsetPolarityBounds.output_parameters kind p encoding

theorem accepted_optimal (kind : Kind) (p : Instance) (encoding : Encoding) (proposal : Fin p.graph.n → Bool)
    (use : Eligible kind p encoding)
    (accepted : CheckedPolarity.acceptable kind p p.bound.toNat proposal=true)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p) (other : Fin p.graph.n → Bool) :
    ILPCosts.Below (output kind p encoding proposal) (SubsetFieldWidths.emitted kind p true other) := by
  have interval := regular_nat kind p use.2.1 use.2.2.1
  rw [output,ite_eq_left use]
  exact CheckedPolarity.accepted_optimal kind p p.bound.toNat interval.2.2 proposal accepted e member other

end NPFormal.SubsetChecked
