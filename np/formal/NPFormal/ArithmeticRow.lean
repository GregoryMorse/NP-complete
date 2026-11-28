import NPFormal.WeightedRows
import NPFormal.ClausalFrontend
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ArithmeticRow
open GadgetSubstitution BinaryILP RowNormalization

def literal {n : Nat} (r : Row n) (i : Fin n) : Signed (Fin n) :=
  ⟨i,decide (0<r.coefficient i)⟩

def term {n : Nat} (r : Row n) (i : Fin n) : WeightedWords.Term n :=
  (literal r i,(weight (r.coefficient i)).toNat)

def termsFor {n : Nat} (r : Row n) (indices : List (Fin n)) : List (WeightedWords.Term n) :=
  (indices.filter (fun i => decide (r.coefficient i≠0))).map (term r)

def terms {n : Nat} (r : Row n) : List (WeightedWords.Term n) := termsFor r (List.finRange n)

def normalizedBound {n : Nat} (r : Row n) : Int := r.rhs+negativeBias (List.finRange n) r.coefficient

def bound {n : Nat} (r : Row n) : Nat := (normalizedBound r).toNat

def bitCount {n : Nat} (r : Row n) : Nat := BinaryWidths.width (WeightedWords.mass (terms r))

theorem term_cast {n : Nat} (r : Row n) (i : Fin n) (w : Fin n → Bool) :
    ((if (literal r i).eval w then (term r i).2 else 0 : Nat) : Int)=
      weight (r.coefficient i)*IntegerSums.bit (leLiteral (r.coefficient i) (w i)) := by
  have cast := Int.toNat_of_nonneg (weight_nonnegative (r.coefficient i))
  by_cases zero : r.coefficient i=0
  · simp [term,weight,zero,IntegerSums.bit]
  · by_cases positive : 0<r.coefficient i
    · have nonnegative : ¬r.coefficient i<0 := by omega
      cases value : w i <;> simp [literal,Signed.eval,term,positive,leLiteral,nonnegative,IntegerSums.bit,value,cast]
    · have negative : r.coefficient i<0 := by omega
      cases value : w i <;> simp [literal,Signed.eval,term,positive,leLiteral,negative,IntegerSums.bit,value,cast]

theorem termsFor_cast {n : Nat} (r : Row n) (indices : List (Fin n)) (w : Fin n → Bool) :
    (WeightedWords.total (termsFor r indices) w : Int)=leValue indices r.coefficient w := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    by_cases zero : r.coefficient i=0
    · simpa [termsFor,zero,leValue,IntegerSums.total,weight] using ih
    · have head := term_cast r i w
      simp only [termsFor,List.filter_cons,ne_eq,zero,not_false_eq_true,decide_true,↓reduceIte,
        List.map_cons,WeightedWords.total,List.sum_cons,Int.natCast_add] at ih ⊢
      change ((if (literal r i).eval w then (term r i).2 else 0 : Nat) : Int)+_= _
      rw [head]
      change _+(WeightedWords.total (termsFor r rest) w : Int)=_
      change (WeightedWords.total (termsFor r rest) w : Int)=leValue rest r.coefficient w at ih
      rw [ih]
      rfl

theorem value_cast {n : Nat} (r : Row n) (w : Fin n → Bool) :
    (WeightedWords.total (terms r) w : Int)=leValue (List.finRange n) r.coefficient w := termsFor_cast r _ w

theorem termsFor_mass {n : Nat} (r : Row n) (indices : List (Fin n)) :
    WeightedWords.mass (termsFor r indices)=WeightedClause.mass indices (RowClauseBridge.weights r) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    by_cases zero : r.coefficient i=0
    · simpa [termsFor,zero,WeightedClause.mass,RowClauseBridge.weights,weight] using ih
    · simpa [termsFor,zero,WeightedWords.mass,WeightedClause.mass,term,RowClauseBridge.weights] using
        congrArg (fun v => (weight (r.coefficient i)).toNat+v) ih

theorem mass_eq {n : Nat} (r : Row n) : WeightedWords.mass (terms r)=ClausalFrontend.totalWeight r :=
  termsFor_mass r _

theorem terms_length {n : Nat} (r : Row n) : (terms r).length=rowNonzeros r := by
  simp [terms,termsFor,rowNonzeros]

theorem weight_split (a : Int) : weight a=positive a+negative a := by
  unfold weight positive negative
  split <;> split <;> omega

theorem mass_split {n : Nat} (r : Row n) :
    (WeightedWords.mass (terms r) : Int)=positiveBias (List.finRange n) r.coefficient+
      negativeBias (List.finRange n) r.coefficient := by
  rw [mass_eq]
  change (WeightedClause.mass (List.finRange n) (RowClauseBridge.weights r) : Int)=_
  rw [RowClauseBridge.mass_cast]
  have converted := IntegerSums.total_congr (List.finRange n)
    (fun i => ((RowClauseBridge.weights r i : Nat) : Int))
    (fun i => positive (r.coefficient i)+negative (r.coefficient i)) (fun i _ => by
      rw [show ((RowClauseBridge.weights r i : Nat) : Int)=weight (r.coefficient i) from
        Int.toNat_of_nonneg (weight_nonnegative _)];exact weight_split _)
  exact converted.trans (IntegerSums.total_add _ _ _)

theorem bound_active {n : Nat} (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) :
    0≤normalizedBound r ∧ bound r<WeightedWords.mass (terms r) := by
  have mass := mass_split r
  have capacity : (RowClauseBridge.degree r).toNat≤WeightedWords.mass (terms r) := by
    have fromBool : ¬ ClausalFrontend.totalWeight r<(RowClauseBridge.degree r).toNat :=
      of_decide_eq_false possible
    rw [mass_eq]
    omega
  have degreeCast := Int.toNat_of_nonneg (show 0≤RowClauseBridge.degree r by omega)
  have converted := Int.ofNat_le.mpr capacity
  have nonnegative : 0≤normalizedBound r := by
    dsimp [RowClauseBridge.degree,normalizedBound] at *
    omega
  have castBound := Int.toNat_of_nonneg nonnegative
  refine ⟨nonnegative,?_⟩
  dsimp [bound,normalizedBound,RowClauseBridge.degree] at *
  omega

theorem capacity {n : Nat} (r : Row n) : WeightedWords.mass (terms r)<2^bitCount r := BinaryWidths.fits _

theorem bound_fits {n : Nat} (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) : bound r<2^bitCount r :=
  Nat.lt_trans (bound_active r active possible).2 (capacity r)

theorem integer_semantics {n : Nat} (r : Row n) (nonnegative : 0≤normalizedBound r) (w : Fin n → Bool) :
    r.lhs w≤r.rhs ↔ WeightedWords.total (terms r) w≤bound r := by
  have converted := @Int.ofNat_le (WeightedWords.total (terms r) w) (bound r)
  rw [value_cast,show (bound r : Int)=normalizedBound r from Int.toNat_of_nonneg nonnegative] at converted
  exact (row_le_semantics r w).trans converted

end NPFormal.ArithmeticRow
