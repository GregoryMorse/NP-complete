import CutSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CutBridge
open BinaryILP SignedWidths

/-- The retained source labels, one distinct edge flag per edge, fixed first-side
    and score rows, and uniform signed fields define this layout class. Each
    block's rows use only its two endpoints and its flag. -/
structure IndependentLayout (p : Instance) (exact : Bool) where
  constraints : List (List ProductRows.Row)
  length_exact : constraints.length = p.edges.length
  a : Nat
  b : Nat
  aPositive : 0<a
  bPositive : 0<b
  anchorFits : 0<p.n → fits 1 a
  thresholdFits : fits (-p.threshold) b
  blockFits : ∀ rows ∈ constraints, CutRows.Sound rows exact ∧
    ProductRows.CoefficientsFit rows a ∧ ProductRows.BoundsFit rows b

def IndependentLayout.rowCount {p : Instance} {exact : Bool} (l : IndependentLayout p exact) : Nat :=
  (l.constraints.map List.length).sum+pinCount p+1

def IndependentLayout.nonzeros {p : Instance} {exact : Bool} (l : IndependentLayout p exact) : Nat :=
  (l.constraints.map ProductRows.cost).sum+p.edges.length+pinCount p

def IndependentLayout.payload {p : Instance} {exact : Bool} (l : IndependentLayout p exact) : Nat :=
  l.rowCount*((p.n+p.edges.length)*l.a+l.b)

private theorem sum_bound {α : Type} (f : α → Nat) (k : Nat) (xs : List α)
    (localBound : ∀ x∈xs, k≤f x) : k*xs.length≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have a := localBound x (List.mem_cons_self ..)
    have b := ih (fun y mem => localBound y (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem independent_minimum (p : Instance) (exact : Bool) (l : IndependentLayout p exact) :
    (output p exact).n = p.n+p.edges.length ∧ (output p exact).rows.length ≤ l.rowCount ∧
    BinaryILP.nonzeros (output p exact) ≤ l.nonzeros ∧
    (output p exact).coefficientBits ≤ l.a ∧ (output p exact).rhsBits ≤ l.b ∧
    BinaryILP.payload (output p exact) ≤ l.payload := by
  obtain ⟨dimension,m,nz,a,b,_⟩ := parameters p exact
  have localBound (rows : List ProductRows.Row) (mem : rows∈l.constraints) :=
    CutRows.minimum rows exact l.a l.b (l.blockFits rows mem).1
      (l.blockFits rows mem).2.1 (l.blockFits rows mem).2.2
  have nrows := sum_bound List.length _ l.constraints (fun r mem => (localBound r mem).1)
  have nterms := sum_bound ProductRows.cost _ l.constraints (fun r mem => (localBound r mem).2.1)
  rw [l.length_exact] at nrows nterms
  have mMin : (output p exact).rows.length ≤ l.rowCount := by
    rw [m,IndependentLayout.rowCount]
    omega
  have nzMin : BinaryILP.nonzeros (output p exact) ≤ l.nonzeros := by
    rw [nz,IndependentLayout.nonzeros]
    cases exact <;> simp at nterms ⊢ <;> omega
  have aMin : (output p exact).coefficientBits≤l.a := by
    rw [a]
    split
    next h =>
      have lower := SignedWidths.minimum 1 l.a l.aPositive (l.anchorFits h)
      rwa [one_width] at lower
    next => exact l.aPositive
  have bMin : (output p exact).rhsBits≤l.b := by
    rw [b,Nat.max_le]
    refine ⟨SignedWidths.minimum _ _ l.bPositive l.thresholdFits,?_⟩
    by_cases empty : p.edges.isEmpty
    · rw [ite_eq_left empty]
      exact l.bPositive
    · rw [ite_eq_right empty]
      cases rows : l.constraints with
      | nil =>
        have count := l.length_exact
        rw [rows] at count
        have eq := List.length_eq_zero_iff.mp count.symm
        simp [eq] at empty
      | cons head tail =>
        exact (localBound head (by rw [rows]; simp)).2.2.2
  refine ⟨dimension,mMin,nzMin,aMin,bMin,?_⟩
  change (p.n+p.edges.length)*(output p exact).rows.length*(output p exact).coefficientBits +
    (output p exact).rows.length*(output p exact).rhsBits ≤ l.payload
  rw [IndependentLayout.payload,Nat.mul_add]
  have le := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left (p.n+p.edges.length) mMin) aMin)
    (Nat.mul_le_mul mMin bMin)
  have eq : (p.n+p.edges.length)*l.rowCount*l.a=l.rowCount*((p.n+p.edges.length)*l.a) := by ac_rfl
  rw [eq] at le
  exact le

end NPFormal.CutBridge
