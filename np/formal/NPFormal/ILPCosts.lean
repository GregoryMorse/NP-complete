import NPFormal.BinaryILP
import NPFormal.LayoutCosts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPCosts
open BinaryILP

def Below (small large : Instance) : Prop := small.n≤large.n ∧ small.rows.length≤large.rows.length ∧
  nonzeros small≤nonzeros large ∧ small.coefficientBits≤large.coefficientBits ∧
  small.rhsBits≤large.rhsBits ∧ payload small≤payload large

theorem refl (p : Instance) : Below p p :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem trans {a b c : Instance} (first : Below a b) (second : Below b c) : Below a c := by
  rcases first with ⟨n,m,z,ca,br,bits⟩
  rcases second with ⟨n',m',z',ca',br',bits'⟩
  exact ⟨Nat.le_trans n n',Nat.le_trans m m',Nat.le_trans z z',
    Nat.le_trans ca ca',Nat.le_trans br br',Nat.le_trans bits bits'⟩

theorem true_minimum (p : Instance) : Below trueInstance p := true_format_minimum p
theorem false_minimum (p : Instance) (empty : ∀ w, ¬accepts p w) : Below falseInstance p :=
  false_format_minimum p empty

/-- A size statement only: semantic correctness of deleting rows is separate. -/
theorem pack_sublist (n : Nat) (small large : List (Row n)) (sub : small.Sublist large) :
    Below (pack n small) (pack n large) := by
  have rowBound := sub.length_le
  have coefficientBound := SignedWidths.field_subset (coefficientData n small) (coefficientData n large) (by
    intro z member
    obtain ⟨r,inSmall,i,equal⟩ := (coefficient_member small z).mp member
    exact (coefficient_member large z).mpr ⟨r,sub.subset inSmall,i,equal⟩)
  have rhsBound := SignedWidths.field_subset (rhsData small) (rhsData large) (by
    intro z member
    obtain ⟨r,inSmall,equal⟩ := (rhs_member small z).mp member
    exact (rhs_member large z).mpr ⟨r,sub.subset inSmall,equal⟩)
  have nonzeroBound := LayoutCosts.sublist_slack rowNonzeros 0 sub (fun _ _ => Nat.zero_le _)
  simp only [Nat.zero_mul,Nat.add_zero] at nonzeroBound
  have cells := Nat.mul_le_mul_left n rowBound
  have matrix := Nat.mul_le_mul cells coefficientBound
  have rhs := Nat.mul_le_mul rowBound rhsBound
  exact ⟨Nat.le_refl n,rowBound,nonzeroBound,coefficientBound,rhsBound,Nat.add_le_add matrix rhs⟩

theorem field_minimum (p : Instance) (a b : Nat) (aPositive : 0<a) (bPositive : 0<b)
    (coefficientFits : ∀ r∈p.rows, ∀ i, SignedWidths.fits (r.coefficient i) a)
    (rhsFits : ∀ r∈p.rows, SignedWidths.fits r.rhs b) :
    (pack p.n p.rows).coefficientBits≤a ∧ (pack p.n p.rows).rhsBits≤b := by
  constructor
  · apply SignedWidths.field_minimum _ _ aPositive
    intro z member
    obtain ⟨r,inRows,i,equal⟩ := (coefficient_member p.rows z).mp member
    exact equal ▸ coefficientFits r inRows i
  · apply SignedWidths.field_minimum _ _ bPositive
    intro z member
    obtain ⟨r,inRows,equal⟩ := (rhs_member p.rows z).mp member
    exact equal ▸ rhsFits r inRows

end NPFormal.ILPCosts
