import QuadraticSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticBridge
open BinaryILP SignedWidths

/-- In the independent layout, each product has its labeled output bit, its own
    conjunction rows on exactly the three product coordinates, and no other
    auxiliaries. The final row is the fixed objective. These are the two shared
    signed field widths of that whole instance. -/
structure IndependentLayout (p : Instance) where
  blocks : List (List ProductRows.Row)
  length_exact : blocks.length = p.terms.length
  coefficientBits : Nat
  rhsBits : Nat
  objectiveFits : fieldWidth (objectiveTape p) ≤ coefficientBits
  thresholdFits : width (p.budget-p.constant) ≤ rhsBits
  productFits : ∀ rows ∈ blocks, ProductRows.Represents rows ∧
    ProductRows.CoefficientsFit rows coefficientBits ∧ ProductRows.BoundsFit rows rhsBits

def IndependentLayout.rowCount {p : Instance} (l : IndependentLayout p) : Nat :=
  (l.blocks.map List.length).sum+1

def IndependentLayout.nonzeros {p : Instance} (l : IndependentLayout p) : Nat :=
  (l.blocks.map ProductRows.cost).sum+p.terms.length+linearSupport p

def IndependentLayout.payload {p : Instance} (l : IndependentLayout p) : Nat :=
  l.rowCount*((p.n+p.terms.length)*l.coefficientBits+l.rhsBits)

private theorem sum_bound {α : Type} (f : α → Nat) (k : Nat) (xs : List α)
    (localBound : ∀ x ∈ xs, k ≤ f x) : k*xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have head := localBound x (List.mem_cons_self ..)
    have rest := ih (fun y mem => localBound y (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem field_and_layout_lower_bounds (p : Instance) (l : IndependentLayout p) :
    let two := decide (3≤l.coefficientBits)
    let rows := if two then 2 else 3
    let nz := if two then 6 else 7
    rows*p.terms.length ≤ (l.blocks.map List.length).sum ∧
    nz*p.terms.length ≤ (l.blocks.map ProductRows.cost).sum ∧
    (if p.terms.isEmpty then 1 else if two then 3 else 2) ≤ l.coefficientBits ∧
    (if p.terms.isEmpty then 1 else 2) ≤ l.rhsBits := by
  dsimp only
  have localPoint (rows : List ProductRows.Row) (mem : rows∈l.blocks) :=
    ProductRows.frontier rows _ _ (l.productFits rows mem).1
      (l.productFits rows mem).2.1 (l.productFits rows mem).2.2
  have a : 1 ≤ l.coefficientBits := Nat.le_trans (field_positive (objectiveTape p)) l.objectiveFits
  have b : 1 ≤ l.rhsBits := Nat.le_trans (positive (p.budget-p.constant)) l.thresholdFits
  have fields : p.terms.isEmpty = false → 2≤l.coefficientBits ∧ 2≤l.rhsBits := by
    intro nonempty
    cases h : l.blocks with
    | nil =>
      have length := l.length_exact
      rw [h] at length
      have absent : p.terms=[] := List.length_eq_zero_iff.mp length.symm
      simp [absent] at nonempty
    | cons head tail =>
      rcases localPoint head (by rw [h]; simp) with wide | narrow
      · exact ⟨by omega,wide.2.2.2⟩
      · exact ⟨narrow.2.2.1,narrow.2.2.2⟩
  have bounds (rows : List ProductRows.Row) (mem : rows∈l.blocks) :
      (if 3≤l.coefficientBits then 2 else 3)≤rows.length ∧
        (if 3≤l.coefficientBits then 6 else 7)≤ProductRows.cost rows := by
    split <;> rcases localPoint rows mem with wide | narrow <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · simp only [decide_eq_true_eq,← l.length_exact]
    exact sum_bound _ _ _ (fun rows mem => (bounds rows mem).1)
  · simp only [decide_eq_true_eq,← l.length_exact]
    exact sum_bound _ _ _ (fun rows mem => (bounds rows mem).2)
  · cases h : p.terms.isEmpty
    · have low := (fields h).1
      by_cases wide : 3≤l.coefficientBits <;> simp [h,wide] <;> omega
    · simpa [h] using a
  · cases h : p.terms.isEmpty
    · simpa [h] using (fields h).2
    · simpa [h] using b

/-- One of the two attained encodings dominates every layout in the class,
    including layouts that mix encodings with a common field declaration. -/
theorem independent_layout_frontier (p : Instance) (l : IndependentLayout p) :
    let candidate := output p (decide (3≤l.coefficientBits))
    candidate.n = p.n+p.terms.length ∧ candidate.rows.length ≤ l.rowCount ∧
    BinaryILP.nonzeros candidate ≤ l.nonzeros ∧ candidate.coefficientBits ≤ l.coefficientBits ∧
    candidate.rhsBits ≤ l.rhsBits ∧ BinaryILP.payload candidate ≤ l.payload := by
  let two := decide (3≤l.coefficientBits)
  obtain ⟨hr,hs,ha,hb⟩ := field_and_layout_lower_bounds p l
  obtain ⟨hn,rowSize,supportSize,coeffSize,rhsSize,_⟩ := parameters p two
  have rows : (output p two).rows.length ≤ l.rowCount := by
    rw [rowSize,IndependentLayout.rowCount]
    exact Nat.add_le_add_right hr 1
  have nz : BinaryILP.nonzeros (output p two) ≤ l.nonzeros := by
    have shift (choice : Bool) (q : Nat) :
        (if choice then 7 else 8)*q = (if choice then 6 else 7)*q+q := by
      cases choice <;> simp <;> omega
    rw [supportSize,IndependentLayout.nonzeros,shift]
    exact Nat.add_le_add_right (Nat.add_le_add_right hs _) _
  have a : (output p two).coefficientBits ≤ l.coefficientBits := by
    rw [coeffSize,Nat.max_le]
    exact ⟨l.objectiveFits,ha⟩
  have b : (output p two).rhsBits ≤ l.rhsBits := by
    rw [rhsSize,Nat.max_le]
    exact ⟨l.thresholdFits,hb⟩
  refine ⟨hn,rows,nz,a,b,?_⟩
  change (p.n+p.terms.length)*(output p two).rows.length*(output p two).coefficientBits +
    (output p two).rows.length*(output p two).rhsBits ≤ l.payload
  rw [IndependentLayout.payload,Nat.mul_add]
  have bound := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left (p.n+p.terms.length) rows) a)
    (Nat.mul_le_mul rows b)
  exact Nat.le_trans bound (by
    have same : (p.n+p.terms.length)*l.rowCount*l.coefficientBits =
        l.rowCount*((p.n+p.terms.length)*l.coefficientBits) := by ac_rfl
    simpa only [same] using Nat.le_refl
      (l.rowCount*((p.n+p.terms.length)*l.coefficientBits)+l.rowCount*l.rhsBits))

end NPFormal.QuadraticBridge
