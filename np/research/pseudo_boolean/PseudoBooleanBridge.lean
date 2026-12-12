import NPFormal.LinearPairs
import NPFormal.Numeric.NumericRoutes
import NPFormal.ILPCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PseudoBooleanBridge
open BinaryILP IntegerSums

inductive Sense where
  | upper
  | lower
  | equal
  deriving DecidableEq

/-- The underlying tape stores the original signed data and their declared widths. -/
structure Instance where
  base : BinaryILP.Instance
  sense : Fin base.rows.length → Sense

def relation (kind : Sense) (lhs rhs : Int) : Prop :=
  match kind with
  | .upper => lhs ≤ rhs
  | .lower => rhs ≤ lhs
  | .equal => lhs = rhs

instance (kind : Sense) (lhs rhs : Int) : Decidable (relation kind lhs rhs) := by
  cases kind <;> unfold relation <;> infer_instance

def accepts (p : Instance) (w : Fin p.base.n → Bool) : Prop :=
  ∀ i, relation (p.sense i) ((p.base.rows.get i).lhs w) (p.base.rows.get i).rhs

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.base.n → Bool
  valid := accepts

def negative {n : Nat} (row : Row n) : Row n :=
  ⟨fun j => -row.coefficient j,-row.rhs⟩

def expand {n : Nat} (row : Row n) (kind : Sense) : List (Row n) :=
  match kind with
  | .upper => [row]
  | .lower => [negative row]
  | .equal => [row,negative row]

def outputRows (p : Instance) : List (Row p.base.n) :=
  (List.finRange p.base.rows.length).flatMap (fun i => expand (p.base.rows.get i) (p.sense i))

def output (p : Instance) : BinaryILP.Instance := pack p.base.n (outputRows p)

theorem expand_iff {n : Nat} (row : Row n) (kind : Sense) (w : Fin n → Bool) :
    (∀ r ∈ expand row kind, r.lhs w ≤ r.rhs) ↔ relation kind (row.lhs w) row.rhs := by
  have minus : (negative row).lhs w = -(row.lhs w) :=
    LinearPairs.dot_neg _ row.coefficient w
  have bound : (negative row).rhs = -row.rhs := rfl
  cases kind <;> simp [expand,relation,minus,bound] <;> omega

theorem semantics (p : Instance) (w : Fin p.base.n → Bool) :
    accepts p w ↔ BinaryILP.accepts (output p) w := by
  apply Iff.trans ?_ (BinaryILP.accepts_iff (output p) w).symm
  change accepts p w ↔ ∀ r ∈ outputRows p, r.lhs w ≤ r.rhs
  constructor
  · intro h r member
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp member
    exact (expand_iff _ _ _).mpr (h i) r inside
  · intro h i
    apply (expand_iff _ _ _).mp
    intro r member
    exact h r (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,member⟩)

def toILP : ParsimoniousReduction problem BinaryILP.problem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

def upperView (p : BinaryILP.Instance) : Instance := ⟨p,fun _ => .upper⟩

theorem upper_iff (p : BinaryILP.Instance) (w : Fin p.n → Bool) :
    BinaryILP.accepts p w ↔ accepts (upperView p) w := by
  rw [BinaryILP.accepts_iff]
  constructor
  · intro h i
    exact h _ (List.get_mem _ _)
  · intro h r member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    exact h i

def fromILP : ParsimoniousReduction BinaryILP.problem problem where
  map := upperView
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (upper_iff p)

theorem negative_nonzeros {n : Nat} (row : Row n) : rowNonzeros (negative row) = rowNonzeros row := by
  simp [rowNonzeros,negative]

def equalCount (p : Instance) : Nat :=
  ((List.finRange p.base.rows.length).filter (fun i => decide (p.sense i = .equal))).length

def equalNonzeros (p : Instance) : Nat :=
  (((List.finRange p.base.rows.length).filter (fun i => decide (p.sense i = .equal))).map
    (fun i => rowNonzeros (p.base.rows.get i))).sum

private theorem length_rows {n k : Nat} (rows : Fin k → Row n) (sense : Fin k → Sense)
    (indices : List (Fin k)) :
    (indices.flatMap (fun i => expand (rows i) (sense i))).length =
      indices.length + (indices.filter (fun i => decide (sense i = .equal))).length := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    cases h : sense i <;> simp [expand,h] <;> omega

private theorem nonzeros_rows {n k : Nat} (rows : Fin k → Row n) (sense : Fin k → Sense)
    (indices : List (Fin k)) :
    ((indices.flatMap (fun i => expand (rows i) (sense i))).map rowNonzeros).sum =
      (indices.map (fun i => rowNonzeros (rows i))).sum +
        ((indices.filter (fun i => decide (sense i = .equal))).map (fun i => rowNonzeros (rows i))).sum := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    cases h : sense i <;> simp [expand,h,negative_nonzeros] <;> omega

theorem row_count (p : Instance) : (output p).rows.length = p.base.rows.length + equalCount p := by
  change (outputRows p).length = p.base.rows.length + equalCount p
  rw [outputRows,length_rows,List.length_finRange,equalCount]

theorem support_count (p : Instance) : nonzeros (output p) = nonzeros p.base + equalNonzeros p := by
  change ((outputRows p).map rowNonzeros).sum = _
  rw [outputRows,nonzeros_rows]
  have inventory : (List.finRange p.base.rows.length).map p.base.rows.get = p.base.rows := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have supports := congrArg (fun rows => (rows.map rowNonzeros).sum) inventory
  simp only [List.map_map,Function.comp_def] at supports
  exact congrArg (· + equalNonzeros p) supports

/-- The two streams are the raw signed data after direction expansion;
    no bit-width declaration from the source enters the target widths. -/
def coefficientTape (p : Instance) : List Int :=
  (List.finRange p.base.rows.length).flatMap fun i =>
    let c := (List.finRange p.base.n).map (p.base.rows.get i).coefficient
    match p.sense i with
    | .upper => c
    | .lower => c.map (fun x => -x)
    | .equal => c ++ c.map (fun x => -x)

def boundTape (p : Instance) : List Int :=
  (List.finRange p.base.rows.length).flatMap fun i =>
    let b := (p.base.rows.get i).rhs
    match p.sense i with
    | .upper => [b]
    | .lower => [-b]
    | .equal => [b,-b]

theorem parameters (p : Instance) :
    let q := output p
    let m := p.base.rows.length + equalCount p
    let a := SignedWidths.fieldWidth (coefficientTape p)
    let b := SignedWidths.fieldWidth (boundTape p)
    q.n = p.base.n ∧ q.rows.length = m ∧ nonzeros q = nonzeros p.base + equalNonzeros p ∧
      q.coefficientBits = a ∧ q.rhsBits = b ∧ payload q = p.base.n*m*a+m*b := by
  have a : (output p).coefficientBits = SignedWidths.fieldWidth (coefficientTape p) := by
    change SignedWidths.fieldWidth (coefficientData p.base.n (outputRows p)) = _
    unfold coefficientData outputRows coefficientTape
    rw [List.flatMap_assoc]
    congr 1
    apply congrArg ((List.finRange p.base.rows.length).flatMap ·)
    funext i
    cases h : p.sense i <;> simp [expand,h,negative,List.map_map,Function.comp_def]
  have b : (output p).rhsBits = SignedWidths.fieldWidth (boundTape p) := by
    change SignedWidths.fieldWidth (rhsData (outputRows p)) = _
    unfold rhsData outputRows boundTape
    rw [List.map_flatMap]
    congr 1
    apply congrArg ((List.finRange p.base.rows.length).flatMap ·)
    funext i
    cases h : p.sense i <;> simp [expand,h,negative]
  refine ⟨rfl,row_count p,support_count p,a,b,?_⟩
  rw [payload,row_count,a,b]
  rfl

/-- Keep the expanded signed tape and selection coordinates, and vary their
    uniform field declarations. Packing attains both field minima jointly. -/
theorem field_minimum (p : Instance) (q : BinaryILP.Instance)
    (same : ∀ r ∈ (output p).rows, (∀ i, SignedWidths.fits (r.coefficient i) q.coefficientBits) ∧
      SignedWidths.fits r.rhs q.rhsBits) :
    (output p).coefficientBits ≤ q.coefficientBits ∧ (output p).rhsBits ≤ q.rhsBits := by
  exact ILPCosts.field_minimum (output p) q.coefficientBits q.rhsBits
    q.coefficientPositive q.rhsPositive (fun r mem => (same r mem).1) (fun r mem => (same r mem).2)

end NPFormal.PseudoBooleanBridge
