import NPFormal.SubsetPolarityBounds
import NPFormal.CardinalityPolarity
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetPolaritySelection
open SubsetDuality SubsetRows SubsetKernels SubsetPolarity VertexSubsets

def Regular (kind : Kind) (p : Instance) : Prop := impossible kind p=false ∧ extreme kind p=false

theorem regular_interval (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) : 0<p.bound ∧ p.bound<(p.graph.n : Int) := by
  obtain ⟨possible,nonextreme⟩ := regular
  unfold impossible at possible
  unfold extreme at nonextreme
  unfold keepCard at kept
  cases mode : isCover kind <;> simp [mode] at possible nonextreme kept <;> omega

theorem regular_nat (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) :
    0<p.bound.toNat ∧ p.bound.toNat<p.graph.n ∧ p.bound=(p.bound.toNat : Int) := by
  have interval := regular_interval kind p regular kept
  omega

theorem output_regular (kind : Kind) (p : Instance) (regular : Regular kind p) (encoding : Encoding) :
    SubsetPolarity.output kind p encoding=
      SubsetFieldWidths.emitted kind p (keepCard kind p) (rowMask kind p encoding) := by
  obtain ⟨possible,nonextreme⟩ := regular
  simp only [SubsetPolarity.output,base,SubsetILP.output,Bool.true_eq,ite_true,possible,
    nonextreme,Bool.false_eq_true,ite_false]
  rfl

theorem mask_of_prefix (kind : Kind) (p : Instance) (encoding : Encoding) (k : Nat)
    (size : prefixSize kind p encoding=k) :
    rowMask kind p encoding=FiniteSelections.ofSize p.graph.n k := by
  funext i
  simp only [rowMask,size]
  exact (FiniteSelections.ofSize_value p.graph.n k i).symm

theorem payload_mask_empty (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) :
    rowMask kind p .payload=CardinalityPolarity.negativeMask kind p := by
  obtain ⟨possible,nonextreme⟩ := regular
  funext i
  cases mode : isCover kind <;>
    simp [rowMask,prefixSize,possible,nonextreme,kept,empty,mode,
      CardinalityPolarity.negativeMask,i.isLt]

theorem unit_mask_empty (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) :
    rowMask kind p .unit=if gap kind p=1 then CardinalityPolarity.negativeMask kind p
      else FiniteSelections.ofSize p.graph.n p.bound.toNat := by
  obtain ⟨possible,nonextreme⟩ := regular
  by_cases one : gap kind p=1
  · simp only [ite_eq_left one]
    funext i
    cases mode : isCover kind <;>
      simp [rowMask,prefixSize,possible,nonextreme,kept,empty,one,mode,
        CardinalityPolarity.negativeMask,i.isLt]
  · simp only [ite_eq_right one]
    apply mask_of_prefix
    simp [prefixSize,possible,nonextreme,kept,empty,one]

theorem mask_nonempty (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (nonempty : conflicts kind p≠[])
    (encoding : Encoding) (active : encoding≠.identity) :
    rowMask kind p encoding=FiniteSelections.ofSize p.graph.n p.bound.toNat := by
  obtain ⟨possible,nonextreme⟩ := regular
  apply mask_of_prefix
  simp [prefixSize,possible,nonextreme,kept,nonempty,active]

theorem payload_empty (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) :
    SubsetPolarity.output kind p .payload=CardinalityPolarity.negative kind p := by
  rw [output_regular kind p regular,kept,payload_mask_empty kind p regular kept empty]
  rfl

theorem unit_empty (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) :
    SubsetPolarity.output kind p .unit=if gap kind p=1 then CardinalityPolarity.negative kind p
      else CardinalityPolarity.balanced kind p p.bound.toNat := by
  rw [output_regular kind p regular,kept,unit_mask_empty kind p regular kept empty]
  split <;> rfl

theorem output_nonempty (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (nonempty : conflicts kind p≠[])
    (encoding : Encoding) (active : encoding≠.identity) :
    SubsetPolarity.output kind p encoding=CardinalityPolarity.balanced kind p p.bound.toNat := by
  rw [output_regular kind p regular,kept,mask_nonempty kind p regular kept nonempty encoding active]
  rfl

theorem empty_portfolio (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) (mask : Fin p.graph.n → Bool) :
    ILPCosts.Below (SubsetPolarity.output kind p .payload) (SubsetFieldWidths.emitted kind p true mask) ∨
      ILPCosts.Below (SubsetPolarity.output kind p .unit) (SubsetFieldWidths.emitted kind p true mask) := by
  have interval := regular_nat kind p regular kept
  rw [payload_empty kind p regular kept empty,unit_empty kind p regular kept empty]
  by_cases one : gap kind p=1
  · exact Or.inl (CardinalityPolarity.gap_one_minimum kind p empty one mask)
  · rw [ite_eq_right one]
    exact CardinalityPolarity.two_candidate_cover kind p empty p.bound.toNat interval.2.2 (by omega) mask

theorem empty_payload_minimum (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) (mask : Fin p.graph.n → Bool) :
    BinaryILP.payload (SubsetPolarity.output kind p .payload)≤
      BinaryILP.payload (SubsetFieldWidths.emitted kind p true mask) := by
  have interval := regular_nat kind p regular kept
  rw [payload_empty kind p regular kept empty]
  exact CardinalityPolarity.payload_minimum kind p empty p.bound.toNat interval.2.2 interval.1 interval.2.1 mask

theorem no_one_optimal (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p)
    (encoding : Encoding) (active : encoding≠.identity)
    (absent : ¬(if isCover kind then
      ∃ w : Fin p.graph.n → Bool, independent (conflictGraph kind p.graph) w ∧ card w=p.bound.toNat
    else ∃ w : Fin p.graph.n → Bool, cover (conflictGraph kind p.graph) w ∧ card w=p.bound.toNat))
    (mask : Fin p.graph.n → Bool) :
    ILPCosts.Below (SubsetPolarity.output kind p encoding) (SubsetFieldWidths.emitted kind p true mask) := by
  have nonempty : conflicts kind p≠[] := by intro none; simp [none] at member
  have interval := regular_nat kind p regular kept
  rw [output_nonempty kind p regular kept nonempty encoding active]
  exact SubsetSwitch.no_one_optimal kind p p.bound.toNat interval.2.2 (by omega) e member absent mask

theorem empty_incomparable (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) (large : 2≤gap kind p) :
    ¬ILPCosts.Below (SubsetPolarity.output kind p .payload) (SubsetPolarity.output kind p .unit) ∧
      ¬ILPCosts.Below (SubsetPolarity.output kind p .unit) (SubsetPolarity.output kind p .payload) := by
  have interval := regular_nat kind p regular kept
  have notOne : gap kind p≠1 := by omega
  rw [payload_empty kind p regular kept empty,unit_empty kind p regular kept empty,ite_eq_right notOne]
  exact CardinalityPolarity.incomparable kind p empty p.bound.toNat interval.2.2 interval.1 interval.2.1 large

theorem loose_mask (kind : Kind) (p : Instance) (regular : Regular kind p)
    (omitted : keepCard kind p=false) (encoding : Encoding) (active : encoding≠.identity) :
    conflicts kind p=[] ∨ rowMask kind p encoding=(fun _ => !(isCover kind)) := by
  by_cases empty : conflicts kind p=[]
  · exact Or.inl empty
  · apply Or.inr
    obtain ⟨possible,nonextreme⟩ := regular
    funext i
    cases mode : isCover kind <;>
      simp [rowMask,prefixSize,possible,nonextreme,omitted,active,empty,mode,i.isLt]

theorem loose_fields (kind : Kind) (p : Instance) (regular : Regular kind p)
    (omitted : keepCard kind p=false) (encoding : Encoding) (active : encoding≠.identity) :
    (SubsetPolarity.output kind p encoding).coefficientBits=1 ∧
      (SubsetPolarity.output kind p encoding).rhsBits=1 := by
  rw [output_regular kind p regular,omitted]
  have a := SubsetFieldWidths.coefficient_bits kind p false (rowMask kind p encoding)
  have b := SubsetFieldWidths.rhs_bits kind p false (rowMask kind p encoding)
  rcases loose_mask kind p regular omitted encoding active with empty | same
  · simpa [SubsetFieldWidths.coefficientWidth,SubsetFieldWidths.rhsWidth,
      SubsetFieldWidths.edgeCoefficientPositive,SubsetFieldWidths.edgeRHSPositive,empty] using And.intro a b
  · cases mode : isCover kind <;>
      simpa [SubsetFieldWidths.coefficientWidth,SubsetFieldWidths.rhsWidth,
        SubsetFieldWidths.edgeCoefficientPositive,SubsetFieldWidths.edgeRHSPositive,same,mode] using And.intro a b

theorem loose_optimal (kind : Kind) (p : Instance) (regular : Regular kind p)
    (omitted : keepCard kind p=false) (encoding : Encoding) (active : encoding≠.identity)
    (mask : Fin p.graph.n → Bool) :
    ILPCosts.Below (SubsetPolarity.output kind p encoding) (SubsetFieldWidths.emitted kind p false mask) := by
  have fields := loose_fields kind p regular omitted encoding active
  rw [output_regular kind p regular,omitted] at fields ⊢
  apply BooleanSwitch.cost_dominance
  · have positive := (SubsetFieldWidths.emitted kind p false mask).coefficientPositive
    dsimp only [SubsetFieldWidths.emitted] at *
    omega
  · have positive := (SubsetFieldWidths.emitted kind p false mask).rhsPositive
    dsimp only [SubsetFieldWidths.emitted] at *
    omega

theorem identity_rhs_lower (kind : Kind) (p : Instance) (positiveBound : 0<p.bound)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p) :
    2≤(BooleanSwitch.output (rowOutput kind p true) (fun _ => false)).rhsBits := by
  let target := BooleanSwitch.output (rowOutput kind p true) (fun _ => false)
  have positive := target.rhsPositive
  have noSelected : card (fun _ : Fin p.graph.n => false)=0 := by simp [card,FiniteRegions.card]
  have notOne : target.rhsBits≠1 := by
    intro one
    have all := (SubsetSwitch.pack_one p.graph.n _).mp one
    have facts := (SubsetSwitch.row_one kind p (fun _ => false)).mp all
    cases mode : isCover kind
    · have invalid := facts.1 e member
      simp [mode] at invalid
    · have invalid := facts.2
      simp only [mode,ite_true] at invalid
      rw [noSelected] at invalid
      omega
  dsimp only [target] at positive notOne
  omega

theorem nonempty_dominance (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p)
    (encoding : Encoding) (active : encoding≠.identity) :
    ILPCosts.Below (SubsetPolarity.output kind p encoding)
      (BooleanSwitch.output (rowOutput kind p true) (fun _ => false)) := by
  have nonempty : conflicts kind p≠[] := by intro none; simp [none] at member
  have interval := regular_nat kind p regular kept
  have positive := (regular_interval kind p regular kept).1
  rw [output_nonempty kind p regular kept nonempty encoding active]
  apply BooleanSwitch.cost_dominance
  · have a := SubsetSwitch.coefficient_two kind p (FiniteSelections.ofSize p.graph.n p.bound.toNat) e member
    have b := SubsetSwitch.coefficient_two kind p (fun _ : Fin p.graph.n => false) e member
    exact Nat.le_of_eq (a.trans b.symm)
  · exact Nat.le_trans (SubsetSwitch.prefix_rhs kind p p.bound.toNat interval.2.2 (by omega))
      (identity_rhs_lower kind p positive e member)

theorem base_regular (kind : Kind) (p : Instance) (regular : Regular kind p) :
    base kind p=rowOutput kind p (keepCard kind p) := by
  obtain ⟨possible,nonextreme⟩ := regular
  simp [base,SubsetILP.output,possible,nonextreme]

theorem payload_dominance (kind : Kind) (p : Instance) :
    BinaryILP.payload (SubsetPolarity.output kind p .payload)≤BinaryILP.payload (base kind p) := by
  by_cases bad : impossible kind p=true
  · rw [zero_prefix_output kind p .payload (prefix_resolved kind p (by simp [bad]) .payload)]
    exact Nat.le_refl _
  · by_cases boundary : extreme kind p=true
    · rw [zero_prefix_output kind p .payload (prefix_resolved kind p (by simp [boundary]) .payload)]
      exact Nat.le_refl _
    · have regular : Regular kind p := by simp [Regular] at *; exact ⟨bad,boundary⟩
      by_cases kept : keepCard kind p=true
      · by_cases empty : conflicts kind p=[]
        · have order := empty_payload_minimum kind p regular kept empty (fun _ => false)
          rw [base_regular kind p regular,kept]
          rw [SubsetFieldWidths.zero_output kind p true] at order
          exact order
        · have existsEdge : ∃ e, e∈conflicts kind p := by
            cases table : conflicts kind p with
            | nil => exact False.elim (empty table)
            | cons e rest => exact ⟨e,by simp [table]⟩
          obtain ⟨e,member⟩ := existsEdge
          have order := (nonempty_dominance kind p regular kept e member .payload (by decide)).2.2.2.2.2
          rw [base_regular kind p regular,kept]
          change BinaryILP.payload (SubsetPolarity.output kind p .payload)≤
            BinaryILP.payload (SubsetFieldWidths.emitted kind p true (fun _ => false)) at order
          rw [SubsetFieldWidths.zero_output kind p true] at order
          exact order
      · have omitted : keepCard kind p=false := by cases value : keepCard kind p <;> simp_all
        have order := (loose_optimal kind p regular omitted .payload (by decide) (fun _ => false)).2.2.2.2.2
        rw [base_regular kind p regular,omitted]
        rw [SubsetFieldWidths.zero_output kind p false] at order
        exact order

theorem payload_below_raw (kind : Kind) (p : Instance) :
    BinaryILP.payload (SubsetPolarity.output kind p .payload)≤
      BinaryILP.payload (SubsetILP.output kind p false) :=
  Nat.le_trans (payload_dominance kind p) (SubsetILPBounds.compact_dominance kind p).2.2.2.2.2

theorem empty_payload_minimal (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) (large : 2≤gap kind p)
    (mask : Fin p.graph.n → Bool)
    (smaller : ILPCosts.Below (SubsetFieldWidths.emitted kind p true mask)
      (SubsetPolarity.output kind p .payload)) :
    ILPCosts.Below (SubsetPolarity.output kind p .payload) (SubsetFieldWidths.emitted kind p true mask) := by
  have interval := regular_nat kind p regular kept
  rw [payload_empty kind p regular kept empty] at smaller ⊢
  exact CardinalityPolarity.negative_minimal kind p empty p.bound.toNat interval.2.2 interval.1 interval.2.1
    large mask smaller

theorem empty_unit_minimal (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) (large : 2≤gap kind p)
    (mask : Fin p.graph.n → Bool)
    (smaller : ILPCosts.Below (SubsetFieldWidths.emitted kind p true mask)
      (SubsetPolarity.output kind p .unit)) :
    ILPCosts.Below (SubsetPolarity.output kind p .unit) (SubsetFieldWidths.emitted kind p true mask) := by
  have interval := regular_nat kind p regular kept
  have notOne : gap kind p≠1 := by omega
  rw [unit_empty kind p regular kept empty,ite_eq_right notOne] at smaller ⊢
  exact CardinalityPolarity.balanced_minimal kind p empty p.bound.toNat interval.2.2 interval.1 interval.2.1
    large mask smaller

theorem empty_gap_one (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) (one : gap kind p=1) :
    SubsetPolarity.output kind p .unit=SubsetPolarity.output kind p .payload := by
  rw [unit_empty kind p regular kept empty,ite_eq_left one,payload_empty kind p regular kept empty]

theorem unit_empty_fields (kind : Kind) (p : Instance) (regular : Regular kind p)
    (kept : keepCard kind p=true) (empty : conflicts kind p=[]) :
    (SubsetPolarity.output kind p .unit).coefficientBits≤2 ∧
      (SubsetPolarity.output kind p .unit).rhsBits=1 := by
  have interval := regular_nat kind p regular kept
  rw [unit_empty kind p regular kept empty]
  split
  · next one =>
    have fields := CardinalityPolarity.negative_fields kind p empty
    rw [one,SignedWidths.minus_one_width] at fields
    constructor <;> omega
  · exact CardinalityPolarity.balanced_fields kind p empty p.bound.toNat interval.2.2 (by omega)

theorem base_resolved_fields (kind : Kind) (p : Instance)
    (resolved : (impossible kind p || extreme kind p)=true) :
    (base kind p).coefficientBits=1 ∧ (base kind p).rhsBits=1 := by
  have falseFields : BinaryILP.falseInstance.coefficientBits=1 ∧ BinaryILP.falseInstance.rhsBits=1 := by
    have facts := BinaryILP.false_parameters
    omega
  have trueFields : BinaryILP.trueInstance.coefficientBits=1 ∧ BinaryILP.trueInstance.rhsBits=1 := by
    have facts := BinaryILP.true_parameters
    omega
  unfold base SubsetILP.output
  simp only [Bool.true_eq,ite_true]
  split
  · exact falseFields
  · next possible =>
    have boundary : extreme kind p=true := by
      cases a : impossible kind p <;> cases b : extreme kind p <;> simp_all
    rw [ite_eq_left boundary]
    split
    · exact trueFields
    · exact falseFields

theorem unit_capacity (kind : Kind) (p : Instance) :
    (SubsetPolarity.output kind p .unit).coefficientBits≤2 ∧
      (SubsetPolarity.output kind p .unit).rhsBits≤2 := by
  by_cases resolved : (impossible kind p || extreme kind p)=true
  · rw [zero_prefix_output kind p .unit (prefix_resolved kind p resolved .unit)]
    have fields := base_resolved_fields kind p resolved
    constructor <;> omega
  · have regular : Regular kind p := by
      cases a : impossible kind p <;> cases b : extreme kind p <;> simp_all [Regular]
    by_cases kept : keepCard kind p=true
    · by_cases empty : conflicts kind p=[]
      · have fields := unit_empty_fields kind p regular kept empty
        constructor <;> omega
      · have existsEdge : ∃ e, e∈conflicts kind p := by
          cases table : conflicts kind p with
          | nil => exact False.elim (empty table)
          | cons e rest => exact ⟨e,by simp [table]⟩
        obtain ⟨e,member⟩ := existsEdge
        have interval := regular_nat kind p regular kept
        rw [output_nonempty kind p regular kept empty .unit (by decide)]
        have a := SubsetSwitch.coefficient_two kind p (FiniteSelections.ofSize p.graph.n p.bound.toNat) e member
        have b := SubsetSwitch.prefix_rhs kind p p.bound.toNat interval.2.2 (by omega)
        dsimp only [CardinalityPolarity.balanced,SubsetFieldWidths.emitted] at *
        constructor <;> omega
    · have omitted : keepCard kind p=false := by cases value : keepCard kind p <;> simp_all
      have fields := loose_fields kind p regular omitted .unit (by decide)
      constructor <;> omega

end NPFormal.SubsetPolaritySelection
