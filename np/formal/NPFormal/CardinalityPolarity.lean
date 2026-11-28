import NPFormal.SubsetPolarity
import NPFormal.SubsetFieldWidths
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.CardinalityPolarity
open SubsetDuality SubsetRows VertexSubsets BooleanSwitch

def negativeMask (kind : Kind) (p : Instance) : Fin p.graph.n → Bool := fun _ => isCover kind

def negative (kind : Kind) (p : Instance) :=
  SubsetFieldWidths.emitted kind p true (negativeMask kind p)

def balanced (kind : Kind) (p : Instance) (k : Nat) :=
  SubsetFieldWidths.emitted kind p true (FiniteSelections.ofSize p.graph.n k)

theorem negative_card (kind : Kind) (p : Instance) :
    card (negativeMask kind p)=if isCover kind then p.graph.n else 0 := by
  unfold negativeMask
  cases mode : isCover kind
  · simp [mode,card,FiniteRegions.card]
  · simp only [mode,ite_true]
    exact FiniteSelections.all_card p.graph.n

theorem empty_rhs (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (mask : Fin p.graph.n → Bool) :
    (SubsetFieldWidths.emitted kind p true mask).rhsBits=
      SignedWidths.width (SubsetFieldWidths.shiftedBound kind p mask) := by
  rw [SubsetFieldWidths.rhs_bits]
  have bits : 1≤SignedWidths.width (SubsetFieldWidths.shiftedBound kind p mask) := by
    have positive := SignedWidths.positive (SubsetFieldWidths.shiftedBound kind p mask)
    omega
  simp [SubsetFieldWidths.rhsWidth,SubsetFieldWidths.edgeRHSPositive,empty,Nat.max_eq_right bits]

theorem negative_shift (kind : Kind) (p : Instance) :
    SubsetFieldWidths.shiftedBound kind p (negativeMask kind p)= -SubsetPolarity.gap kind p := by
  unfold SubsetFieldWidths.shiftedBound
  rw [negative_card]
  cases mode : isCover kind <;> simp [mode,SubsetPolarity.gap] <;> omega

theorem negative_fields (kind : Kind) (p : Instance) (empty : conflicts kind p=[]) :
    (negative kind p).coefficientBits=1 ∧
    (negative kind p).rhsBits=SignedWidths.width (-SubsetPolarity.gap kind p) := by
  have a := SubsetFieldWidths.closed_coefficient kind p true (negativeMask kind p)
  constructor
  · change (SubsetFieldWidths.emitted kind p true (negativeMask kind p)).coefficientBits=1
    cases mode : isCover kind <;>
      simpa [SubsetFieldWidths.closedCoefficientWidth,SubsetFieldWidths.inside,
        SubsetFieldWidths.outside,FiniteRegions.card,empty,negative_card,mode] using a
  · exact (empty_rhs kind p empty (negativeMask kind p)).trans (congrArg SignedWidths.width (negative_shift kind p))

theorem balanced_fields (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (upper : k≤p.graph.n) :
    (balanced kind p k).coefficientBits≤2 ∧ (balanced kind p k).rhsBits=1 := by
  have count := FiniteSelections.ofSize_card p.graph.n k upper
  constructor
  · change (SubsetFieldWidths.emitted kind p true (FiniteSelections.ofSize p.graph.n k)).coefficientBits≤2
    rw [SubsetFieldWidths.coefficient_bits]
    unfold SubsetFieldWidths.coefficientWidth
    split <;> omega
  · change (SubsetFieldWidths.emitted kind p true (FiniteSelections.ofSize p.graph.n k)).rhsBits=1
    rw [empty_rhs kind p empty]
    simp [SubsetFieldWidths.shiftedBound,count,bound,SignedWidths.zero_width]

theorem balanced_coefficient_two (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (positive : 0<k) (upper : k<p.graph.n) :
    (balanced kind p k).coefficientBits=2 := by
  have a := SubsetFieldWidths.closed_coefficient kind p true (FiniteSelections.ofSize p.graph.n k)
  have count := FiniteSelections.ofSize_card p.graph.n k (by omega)
  change (SubsetFieldWidths.emitted kind p true (FiniteSelections.ofSize p.graph.n k)).coefficientBits=2
  cases mode : isCover kind <;>
    simpa [SubsetFieldWidths.closedCoefficientWidth,SubsetFieldWidths.inside,
      SubsetFieldWidths.outside,FiniteRegions.card,empty,count,positive,upper,mode] using a

theorem one_coefficient_rhs (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (mask : Fin p.graph.n → Bool)
    (one : (SubsetFieldWidths.emitted kind p true mask).coefficientBits=1) :
    (SubsetFieldWidths.emitted kind p true mask).rhsBits=
      SignedWidths.width (-SubsetPolarity.gap kind p) := by
  have a := SubsetFieldWidths.closed_coefficient kind p true mask
  have total := complement_card mask
  rw [empty_rhs kind p empty]
  apply congrArg SignedWidths.width
  cases mode : isCover kind
  · have zero : card mask=0 := by
      simp [SubsetFieldWidths.closedCoefficientWidth,SubsetFieldWidths.inside,
        SubsetFieldWidths.outside,FiniteRegions.card,empty,mode,one] at a
      exact a
    simp [SubsetFieldWidths.shiftedBound,mode,zero,SubsetPolarity.gap]
  · have full : card mask=p.graph.n := by
      simp [SubsetFieldWidths.closedCoefficientWidth,SubsetFieldWidths.inside,
        SubsetFieldWidths.outside,FiniteRegions.card,empty,mode,one] at a
      omega
    simp [SubsetFieldWidths.shiftedBound,mode,full,SubsetPolarity.gap]
    omega

theorem two_candidate_cover (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (upper : k≤p.graph.n) (mask : Fin p.graph.n → Bool) :
    ILPCosts.Below (negative kind p) (SubsetFieldWidths.emitted kind p true mask) ∨
      ILPCosts.Below (balanced kind p k) (SubsetFieldWidths.emitted kind p true mask) := by
  have neg := negative_fields kind p empty
  have unit := balanced_fields kind p empty k bound upper
  by_cases one : (SubsetFieldWidths.emitted kind p true mask).coefficientBits=1
  · apply Or.inl
    apply BooleanSwitch.cost_dominance
    · dsimp only [negative,balanced,SubsetFieldWidths.emitted] at *
      omega
    · have same := one_coefficient_rhs kind p empty mask one
      dsimp only [negative,balanced,SubsetFieldWidths.emitted] at *
      omega
  · apply Or.inr
    apply BooleanSwitch.cost_dominance
    · have positive := (SubsetFieldWidths.emitted kind p true mask).coefficientPositive
      dsimp only [negative,balanced,SubsetFieldWidths.emitted] at *
      omega
    · have positive := (SubsetFieldWidths.emitted kind p true mask).rhsPositive
      dsimp only [negative,balanced,SubsetFieldWidths.emitted] at *
      omega

theorem gap_width (kind : Kind) (p : Instance) (large : 2≤SubsetPolarity.gap kind p) :
    2≤SignedWidths.width (-SubsetPolarity.gap kind p) := by
  have positive := SignedWidths.positive (-SubsetPolarity.gap kind p)
  have capacity := SignedWidths.fits_width (-SubsetPolarity.gap kind p)
  by_cases one : SignedWidths.width (-SubsetPolarity.gap kind p)=1
  · rw [one,SubsetSwitch.fits_one] at capacity
    omega
  · omega

theorem incomparable (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (positive : 0<k) (upper : k<p.graph.n)
    (large : 2≤SubsetPolarity.gap kind p) :
    ¬ILPCosts.Below (negative kind p) (balanced kind p k) ∧
      ¬ILPCosts.Below (balanced kind p k) (negative kind p) := by
  have neg := negative_fields kind p empty
  have unit := balanced_fields kind p empty k bound (by omega)
  have two := balanced_coefficient_two kind p empty k positive upper
  have width := gap_width kind p large
  constructor <;> intro order <;> unfold ILPCosts.Below at order <;> omega

theorem negative_minimal (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (positive : 0<k) (upper : k<p.graph.n)
    (large : 2≤SubsetPolarity.gap kind p) (mask : Fin p.graph.n → Bool)
    (smaller : ILPCosts.Below (SubsetFieldWidths.emitted kind p true mask) (negative kind p)) :
    ILPCosts.Below (negative kind p) (SubsetFieldWidths.emitted kind p true mask) := by
  rcases two_candidate_cover kind p empty k bound (by omega) mask with neg | unit
  · exact neg
  · exact False.elim ((incomparable kind p empty k bound positive upper large).2
      (ILPCosts.trans unit smaller))

theorem balanced_minimal (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (positive : 0<k) (upper : k<p.graph.n)
    (large : 2≤SubsetPolarity.gap kind p) (mask : Fin p.graph.n → Bool)
    (smaller : ILPCosts.Below (SubsetFieldWidths.emitted kind p true mask) (balanced kind p k)) :
    ILPCosts.Below (balanced kind p k) (SubsetFieldWidths.emitted kind p true mask) := by
  rcases two_candidate_cover kind p empty k bound (by omega) mask with neg | unit
  · exact False.elim ((incomparable kind p empty k bound positive upper large).1
      (ILPCosts.trans neg smaller))
  · exact unit

theorem gap_one_minimum (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (one : SubsetPolarity.gap kind p=1) (mask : Fin p.graph.n → Bool) :
    ILPCosts.Below (negative kind p) (SubsetFieldWidths.emitted kind p true mask) := by
  have fields := negative_fields kind p empty
  have width : SignedWidths.width (-SubsetPolarity.gap kind p)=1 := by
    rw [one]
    exact SignedWidths.minus_one_width
  apply BooleanSwitch.cost_dominance
  · have positive := (SubsetFieldWidths.emitted kind p true mask).coefficientPositive
    dsimp only [negative,SubsetFieldWidths.emitted] at *
    omega
  · have positive := (SubsetFieldWidths.emitted kind p true mask).rhsPositive
    dsimp only [negative,SubsetFieldWidths.emitted] at *
    omega

theorem power_above (n : Nat) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have positive := Nat.two_pow_pos n
    omega

theorem negative_width_le (d : Int) (n : Nat) (positive : 0≤d) (small : d≤(n : Int)) :
    SignedWidths.width (-d)≤n+1 := by
  apply SignedWidths.minimum (-d) (n+1) (by omega)
  change -((2^n : Nat) : Int)≤ -d ∧ -d<((2^n : Nat) : Int)
  have power := power_above n
  constructor <;> omega

theorem gap_width_le (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (positive : 0<k) (upper : k<p.graph.n) :
    SignedWidths.width (-SubsetPolarity.gap kind p)≤p.graph.n := by
  have gpos : 0≤SubsetPolarity.gap kind p := by
    unfold SubsetPolarity.gap
    cases isCover kind <;> simp [bound] <;> omega
  have gsmall : SubsetPolarity.gap kind p≤((p.graph.n-1 : Nat) : Int) := by
    unfold SubsetPolarity.gap
    cases isCover kind <;> simp [bound] <;> omega
  have width := negative_width_le (SubsetPolarity.gap kind p) (p.graph.n-1) gpos gsmall
  omega

theorem dimensions (kind : Kind) (p : Instance) (empty : conflicts kind p=[]) (mask : Fin p.graph.n → Bool) :
    (SubsetFieldWidths.emitted kind p true mask).n=p.graph.n ∧
    (SubsetFieldWidths.emitted kind p true mask).rows.length=1 ∧
    BinaryILP.nonzeros (SubsetFieldWidths.emitted kind p true mask)=p.graph.n := by
  have dims := BooleanSwitch.dimensions (rowOutput kind p true) mask
  have rows := SubsetRowBounds.row_count kind p true
  have nz := SubsetRowBounds.row_nonzeros kind p true
  simp only [SubsetRowBounds.q,empty,List.length_nil,SubsetRowBounds.active,ite_true,
    Nat.zero_add,Nat.mul_zero,Nat.one_mul] at rows nz
  exact ⟨dims.1,dims.2.1.trans rows,dims.2.2.trans nz⟩

theorem negative_payload (kind : Kind) (p : Instance) (empty : conflicts kind p=[]) :
    BinaryILP.payload (negative kind p)=p.graph.n+SignedWidths.width (-SubsetPolarity.gap kind p) := by
  have dims := dimensions kind p empty (negativeMask kind p)
  have fields := negative_fields kind p empty
  dsimp only [negative] at *
  unfold BinaryILP.payload
  rw [dims.2.1,fields.1,fields.2,dims.1]
  simp

theorem balanced_payload (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (positive : 0<k) (upper : k<p.graph.n) :
    BinaryILP.payload (balanced kind p k)=2*p.graph.n+1 := by
  have dims := dimensions kind p empty (FiniteSelections.ofSize p.graph.n k)
  have fields := balanced_fields kind p empty k bound (by omega)
  have two := balanced_coefficient_two kind p empty k positive upper
  dsimp only [balanced] at *
  unfold BinaryILP.payload
  rw [dims.2.1,two,fields.2,dims.1]
  omega

theorem negative_payload_strict (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (positive : 0<k) (upper : k<p.graph.n) :
    BinaryILP.payload (negative kind p)<BinaryILP.payload (balanced kind p k) := by
  rw [negative_payload kind p empty,balanced_payload kind p empty k bound positive upper]
  have width := gap_width_le kind p k bound positive upper
  omega

theorem payload_minimum (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (k : Nat) (bound : p.bound=(k : Int)) (positive : 0<k) (upper : k<p.graph.n)
    (mask : Fin p.graph.n → Bool) :
    BinaryILP.payload (negative kind p)≤BinaryILP.payload (SubsetFieldWidths.emitted kind p true mask) := by
  rcases two_candidate_cover kind p empty k bound (by omega) mask with neg | unit
  · exact neg.2.2.2.2.2
  · exact Nat.le_trans (Nat.le_of_lt (negative_payload_strict kind p empty k bound positive upper))
      unit.2.2.2.2.2

end NPFormal.CardinalityPolarity
