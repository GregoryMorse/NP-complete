import NPFormal.SignedWidths
import QuadraticBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticFieldWidths
open QuadraticBridge

def coefficientStream (p : Instance) : List Int := List.ofFn p.linear ++ p.terms.map Term.coefficient

structure Widths where
  coefficient : Nat
  constant : Nat
  budget : Nat
  coordinate : Nat

def exactWidths (p : Instance) : Widths :=
  ⟨SignedWidths.fieldWidth (coefficientStream p),SignedWidths.width p.constant,
    SignedWidths.width p.budget,BinaryWidths.width (p.n-1)⟩

def Fits (p : Instance) (w : Widths) : Prop :=
  0<w.coefficient ∧ 0<w.constant ∧ 0<w.budget ∧ 0<w.coordinate ∧
    (∀ a∈coefficientStream p,SignedWidths.fits a w.coefficient) ∧
    SignedWidths.fits p.constant w.constant ∧ SignedWidths.fits p.budget w.budget ∧
      ∀ i : Fin p.n,i.val<2^w.coordinate

def integerPayload (p : Instance) (w : Widths) : Nat :=
  (p.n+p.terms.length)*w.coefficient+w.constant+w.budget

def coordinatePayload (p : Instance) (w : Widths) : Nat := 2*p.terms.length*w.coordinate

theorem exact_fits (p : Instance) : Fits p (exactWidths p) := by
  refine ⟨SignedWidths.field_positive _,SignedWidths.positive _,SignedWidths.positive _,
    BinaryWidths.positive _,SignedWidths.field_fits _,SignedWidths.fits_width _,SignedWidths.fits_width _,?_⟩
  intro i
  have limit := BinaryWidths.fits (p.n-1)
  have index := i.isLt
  change i.val<2^BinaryWidths.width (p.n-1)
  omega

theorem fields_minimum (p : Instance) (w : Widths) (fit : Fits p w) :
    (exactWidths p).coefficient≤w.coefficient ∧ (exactWidths p).constant≤w.constant ∧
      (exactWidths p).budget≤w.budget ∧ (exactWidths p).coordinate≤w.coordinate := by
  obtain ⟨c,s,b,i,coefficients,shift,bound,indices⟩ := fit
  refine ⟨SignedWidths.field_minimum _ _ c coefficients,SignedWidths.minimum _ _ s shift,
    SignedWidths.minimum _ _ b bound,?_⟩
  apply BinaryWidths.minimum _ _ i
  by_cases empty : p.n=0
  · simp [empty,Nat.two_pow_pos]
  · exact indices ⟨p.n-1,by omega⟩

theorem payload_minimum (p : Instance) (w : Widths) (fit : Fits p w) :
    integerPayload p (exactWidths p)≤integerPayload p w ∧
      coordinatePayload p (exactWidths p)≤coordinatePayload p w := by
  obtain ⟨coeff,shift,budget,coord⟩ := fields_minimum p w fit
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ coeff) shift) budget,
    Nat.mul_le_mul_left _ coord⟩

end NPFormal.QuadraticFieldWidths
