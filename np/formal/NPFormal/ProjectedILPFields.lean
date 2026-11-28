import NPFormal.ProjectedILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ProjectedILPFields
open BinaryILP ProjectedILP

theorem first_positive_of_flip {h : Nat} (rows : List (ProjectedRow h)) (y : Bool)
    (good : projectedAccepts rows false y) (bad : ¬projectedAccepts rows true y) :
    ∃ r∈rows, 0<r.first := by
  apply Classical.byContradiction
  intro none
  obtain ⟨w,accepted⟩ := good
  apply bad
  refine ⟨w,?_⟩
  intro r member
  have nonpositive : r.first≤0 := by
    apply Int.le_of_not_gt
    intro positive
    exact none ⟨r,member,positive⟩
  have original := accepted r member
  simp only [IntegerSums.bit,Bool.false_eq_true,ite_false,ite_true,Int.mul_zero,
    Int.mul_one,Int.zero_add] at original ⊢
  omega

theorem first_negative_of_flip {h : Nat} (rows : List (ProjectedRow h)) (y : Bool)
    (good : projectedAccepts rows true y) (bad : ¬projectedAccepts rows false y) :
    ∃ r∈rows, r.first<0 := by
  apply Classical.byContradiction
  intro none
  obtain ⟨w,accepted⟩ := good
  apply bad
  refine ⟨w,?_⟩
  intro r member
  have nonnegative : 0≤r.first := by
    apply Int.le_of_not_gt
    intro negative
    exact none ⟨r,member,negative⟩
  have original := accepted r member
  simp only [IntegerSums.bit,Bool.false_eq_true,ite_false,ite_true,Int.mul_zero,
    Int.mul_one,Int.zero_add] at original ⊢
  omega

theorem second_positive_of_flip {h : Nat} (rows : List (ProjectedRow h)) (x : Bool)
    (good : projectedAccepts rows x false) (bad : ¬projectedAccepts rows x true) :
    ∃ r∈rows, 0<r.second := by
  apply Classical.byContradiction
  intro none
  obtain ⟨w,accepted⟩ := good
  apply bad
  refine ⟨w,?_⟩
  intro r member
  have nonpositive : r.second≤0 := by
    apply Int.le_of_not_gt
    intro positive
    exact none ⟨r,member,positive⟩
  have original := accepted r member
  simp only [IntegerSums.bit,Bool.false_eq_true,ite_false,ite_true,Int.mul_zero,
    Int.mul_one,Int.add_zero] at original ⊢
  omega

theorem second_negative_of_flip {h : Nat} (rows : List (ProjectedRow h)) (x : Bool)
    (good : projectedAccepts rows x true) (bad : ¬projectedAccepts rows x false) :
    ∃ r∈rows, r.second<0 := by
  apply Classical.byContradiction
  intro none
  obtain ⟨w,accepted⟩ := good
  apply bad
  refine ⟨w,?_⟩
  intro r member
  have nonnegative : 0≤r.second := by
    apply Int.le_of_not_gt
    intro negative
    exact none ⟨r,member,negative⟩
  have original := accepted r member
  simp only [IntegerSums.bit,Bool.false_eq_true,ite_false,ite_true,Int.mul_zero,
    Int.mul_one,Int.add_zero] at original ⊢
  omega

theorem xor_signs {h : Nat} (rows : List (ProjectedRow h))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y) :
    (∃ r∈rows, 0<r.first) ∧ (∃ r∈rows, r.first<0) ∧
    (∃ r∈rows, 0<r.second) ∧ (∃ r∈rows, r.second<0) := by
  have left := (correct false true).mpr (by decide)
  have right := (correct true false).mpr (by decide)
  have zero : ¬projectedAccepts rows false false := fun accepted => (correct false false).mp accepted rfl
  have top : ¬projectedAccepts rows true true := fun accepted => (correct true true).mp accepted rfl
  exact ⟨first_positive_of_flip rows true left top,first_negative_of_flip rows false right zero,
    second_positive_of_flip rows true right top,second_negative_of_flip rows false left zero⟩

theorem zero_word_dot {h : Nat} (coefficient : Fin h → Int) :
    IntegerSums.dot (List.finRange h) coefficient (fun _ => false)=0 := by
  apply IntegerSums.total_zero
  intro i member
  simp [IntegerSums.bit]

theorem fiber_holds {h : Nat} (rows : List (ProjectedRow h)) (x y : Bool) (w : Fin h → Bool) :
    fiberTruth rows x y w=true ↔ ∀ r∈rows,
      r.first*IntegerSums.bit x+r.second*IntegerSums.bit y+
        IntegerSums.dot (List.finRange h) r.privateCoefficient w≤r.rhs := by
  simp [fiberTruth,List.all_eq_true,decide_eq_true_eq]

theorem full_zero_world {h : Nat} (rows : List (ProjectedRow h)) (x y : Bool)
    (full : fiberCount rows x y=2^h) : fiberTruth rows x y (fun _ => false)=true := by
  change ((CanonicalColumns.columns h).values.filter (fiberTruth rows x y)).length=2^h at full
  have same : ((CanonicalColumns.columns h).values.filter (fiberTruth rows x y)).length=
      (CanonicalColumns.columns h).values.length := full.trans (CanonicalColumns.columns_length h).symm
  exact List.length_filter_eq_length_iff.mp same _ ((CanonicalColumns.columns h).complete _)

theorem rhs_positive_from_zero {h : Nat} (rows : List (ProjectedRow h))
    (left : fiberTruth rows false true (fun _ => false)=true)
    (right : fiberTruth rows true false (fun _ => false)=true)
    (bad : ¬projectedAccepts rows true true) : ∃ r∈rows, 0<r.rhs := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨fun _ => false,?_⟩
  intro r member
  have a := (fiber_holds rows true false _).mp right r member
  have b := (fiber_holds rows false true _).mp left r member
  have nonpositive : r.rhs≤0 := by
    apply Int.le_of_not_gt
    intro positive
    exact none ⟨r,member,positive⟩
  simp only [zero_word_dot,IntegerSums.bit,Bool.false_eq_true,ite_false,ite_true,
    Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at a b ⊢
  omega

theorem counted_correct {h : Nat} (rows : List (ProjectedRow h)) (q : Nat) (positive : 0<q)
    (counts : ∀ x y, fiberCount rows x y=if x≠y then q else 0) :
    ∀ x y, projectedAccepts rows x y ↔ x≠y := by
  intro x y
  rw [← fiber_positive,counts]
  by_cases different : x≠y <;> simp [different,positive]

theorem strict_rhs_private_minimum {h : Nat} (rows : List (ProjectedRow h)) (q : Nat)
    (strict : 1<q) (counts : ∀ x y, fiberCount rows x y=if x≠y then q else 0)
    (nonpositive : ∀ r∈rows, r.rhs≤0) : 2≤h := by
  have positive : 0<q := by omega
  have correct := counted_correct rows q positive counts
  cases h with
  | zero =>
    have lower := strict_private_minimum rows q strict counts
    omega
  | succ h =>
    cases h with
    | zero =>
      have left : fiberCount rows false true=q := by simpa using counts false true
      have right : fiberCount rows true false=q := by simpa using counts true false
      have capacity := CountCubes.count_le (fiberTruth rows false true)
      change fiberCount rows false true≤2 at capacity
      have factor : q=2 := by omega
      have l := full_zero_world rows false true (left.trans factor)
      have r := full_zero_world rows true false (right.trans factor)
      obtain ⟨row,member,raised⟩ := rhs_positive_from_zero rows l r
        (fun accepted => (correct true true).mp accepted rfl)
      have bound := nonpositive row member
      omega
    | succ h => omega

theorem positive_signed_field (z : Int) (b : Nat) (positive : 0<z)
    (legal : 0<b) (fits : SignedWidths.fits z b) : 2≤b := by
  apply Nat.le_of_not_gt
  intro small
  have one : b=1 := by omega
  subst b
  simp only [SignedWidths.fits,Nat.sub_self,Nat.pow_zero,Int.ofNat_eq_natCast] at fits
  omega

theorem coefficient_field_minimum {h : Nat} (rows : List (ProjectedRow h)) (b : Nat)
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y) (legal : 0<b)
    (fits : ∀ r∈rows, SignedWidths.fits r.first b) : 2≤b := by
  obtain ⟨r,member,positive⟩ := (xor_signs rows correct).1
  exact positive_signed_field r.first b positive legal (fits r member)

theorem zero_helper_rhs_positive (rows : List (ProjectedRow 0))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y) : ∃ r∈rows, 0<r.rhs := by
  obtain ⟨left,leftValid⟩ := (correct false true).mpr (by decide)
  obtain ⟨right,rightValid⟩ := (correct true false).mpr (by decide)
  have unique (w : Fin 0 → Bool) : w=(fun _ => false) := by
    funext i;exact Fin.elim0 i
  have leftZero : fiberTruth rows false true (fun _ => false)=true := by
    apply (fiber_holds rows false true _).mpr
    simpa only [unique left] using leftValid
  have rightZero : fiberTruth rows true false (fun _ => false)=true := by
    apply (fiber_holds rows true false _).mpr
    simpa only [unique right] using rightValid
  exact rhs_positive_from_zero rows leftZero rightZero
    (fun accepted => (correct true true).mp accepted rfl)

theorem rhs_private_minimum {h : Nat} (rows : List (ProjectedRow h))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y)
    (nonpositive : ∀ r∈rows, r.rhs≤0) : 1≤h := by
  cases h with
  | zero =>
    obtain ⟨r,member,positive⟩ := zero_helper_rhs_positive rows correct
    have bounded := nonpositive r member
    omega
  | succ h => omega

theorem zero_coefficients_dot {h : Nat} (coefficient : Fin h → Int) (w : Fin h → Bool)
    (zero : ∀ i, coefficient i=0) : IntegerSums.dot (List.finRange h) coefficient w=0 := by
  apply IntegerSums.total_zero
  intro i member
  simp only [zero i,Int.zero_mul]

theorem rhs_private_support {h : Nat} (rows : List (ProjectedRow h))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y)
    (nonpositive : ∀ r∈rows, r.rhs≤0) : ∃ r∈rows, ∃ i, r.privateCoefficient i≠0 := by
  apply Classical.byContradiction
  intro none
  have zero (r : ProjectedRow h) (member : r∈rows) (i : Fin h) : r.privateCoefficient i=0 := by
    apply Classical.byContradiction
    intro nonzero
    exact none ⟨r,member,i,nonzero⟩
  have forceZero (x y : Bool) (good : projectedAccepts rows x y) :
      fiberTruth rows x y (fun _ => false)=true := by
    obtain ⟨w,accepted⟩ := good
    apply (fiber_holds rows x y _).mpr
    intro r member
    have original := accepted r member
    rw [zero_coefficients_dot r.privateCoefficient w (zero r member)] at original
    rw [zero_word_dot]
    exact original
  have left := forceZero false true ((correct false true).mpr (by decide))
  have right := forceZero true false ((correct true false).mpr (by decide))
  obtain ⟨r,member,positive⟩ := rhs_positive_from_zero rows left right
    (fun accepted => (correct true true).mp accepted rfl)
  have bounded := nonpositive r member
  omega

def columnNonzeros {A : Type} (rows : List A) (coefficient : A → Int) : Nat :=
  (rows.filter (fun r => decide (coefficient r≠0))).length

theorem signed_column_minimum {A : Type} (rows : List A) (coefficient : A → Int)
    (positive : ∃ r∈rows, 0<coefficient r) (negative : ∃ r∈rows, coefficient r<0) :
    2≤columnNonzeros rows coefficient := by
  obtain ⟨p,pMember,pSign⟩ := positive
  obtain ⟨n,nMember,nSign⟩ := negative
  let kept := rows.filter (fun r => decide (coefficient r≠0))
  have pKept : p∈kept := List.mem_filter.mpr ⟨pMember,by simp;omega⟩
  have nKept : n∈kept := List.mem_filter.mpr ⟨nMember,by simp;omega⟩
  change 2≤kept.length
  apply Nat.le_of_not_gt
  intro short
  have nonempty : kept.length≠0 := by
    intro zero
    have empty := List.length_eq_zero_iff.mp zero
    simp [empty] at pKept
  have one : kept.length=1 := by omega
  obtain ⟨r,singleton⟩ := List.length_eq_one_iff.mp one
  rw [singleton] at pKept nKept
  have equalP := List.mem_singleton.mp pKept
  have equalN := List.mem_singleton.mp nKept
  subst p;subst n
  omega

def privateNonzeros {h : Nat} (rows : List (ProjectedRow h)) : Nat :=
  (rows.flatMap (fun r => (List.finRange h).filter (fun i => decide (r.privateCoefficient i≠0)))).length

def nonzeros {h : Nat} (rows : List (ProjectedRow h)) : Nat :=
  columnNonzeros rows ProjectedRow.first+columnNonzeros rows ProjectedRow.second+privateNonzeros rows

theorem private_support_count {h : Nat} (rows : List (ProjectedRow h))
    (some : ∃ r∈rows, ∃ i, r.privateCoefficient i≠0) : 1≤privateNonzeros rows := by
  obtain ⟨r,member,i,nonzero⟩ := some
  have belongs : i∈rows.flatMap (fun r => (List.finRange h).filter (fun i => decide (r.privateCoefficient i≠0))) :=
    List.mem_flatMap.mpr ⟨r,member,List.mem_filter.mpr ⟨List.mem_finRange i,by simpa using nonzero⟩⟩
  exact List.length_pos_of_mem belongs

theorem nonzeros_minimum {h : Nat} (rows : List (ProjectedRow h))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y) : 4≤nonzeros rows := by
  have signs := xor_signs rows correct
  have first := signed_column_minimum rows ProjectedRow.first signs.1 signs.2.1
  have second := signed_column_minimum rows ProjectedRow.second signs.2.2.1 signs.2.2.2
  unfold nonzeros
  omega

theorem rhs_nonzeros_minimum {h : Nat} (rows : List (ProjectedRow h))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y)
    (nonpositive : ∀ r∈rows, r.rhs≤0) : 5≤nonzeros rows := by
  have signs := xor_signs rows correct
  have first := signed_column_minimum rows ProjectedRow.first signs.1 signs.2.1
  have second := signed_column_minimum rows ProjectedRow.second signs.2.2.1 signs.2.2.2
  have extra := private_support_count rows (rhs_private_support rows correct nonpositive)
  unfold nonzeros
  omega

theorem row_nonzeros {h : Nat} (r : ProjectedRow h) :
    BinaryILP.rowNonzeros (realizeRow r)=
      ((List.finRange h).filter (fun i => decide (r.privateCoefficient i≠0))).length+
        (if r.first=0 then 0 else 1)+(if r.second=0 then 0 else 1) := by
  by_cases first : r.first=0 <;> by_cases second : r.second=0 <;>
    simp [BinaryILP.rowNonzeros,realizeRow,List.finRange_succ_last,List.filter_map,
      List.filter_append,List.filter_cons,List.filter_nil,List.map_map,Function.comp_def,first,second]

theorem realized_nonzeros {h : Nat} (rows : List (ProjectedRow h)) :
    BinaryILP.nonzeros (realize rows)=nonzeros rows := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    have current := row_nonzeros r
    change BinaryILP.rowNonzeros (realizeRow r)+BinaryILP.nonzeros (realize rest)=_
    rw [ih,current]
    by_cases first : r.first=0 <;> by_cases second : r.second=0 <;>
      simp [nonzeros,columnNonzeros,privateNonzeros,first,second] <;> omega

theorem realized_row_inverse {h : Nat} (r : Row (h+2)) : realizeRow (matrixRow r)=r := by
  cases r with
  | mk coefficient rhs =>
    have equal : (realizeRow (matrixRow (⟨coefficient,rhs⟩ : Row (h+2)))).coefficient=coefficient := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [realizeRow,matrixRow]
      · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [realizeRow,matrixRow]
    exact congrArg (fun a => (⟨a,rhs⟩ : Row (h+2))) equal

theorem matrix_nonzeros {h : Nat} (rows : List (Row (h+2))) :
    BinaryILP.nonzeros (pack (h+2) rows)=nonzeros (rows.map matrixRow) := by
  rw [← realized_nonzeros]
  have same : (rows.map matrixRow).map realizeRow=rows := by
    simp [List.map_map,Function.comp_def,realized_row_inverse]
  change BinaryILP.nonzeros (pack (h+2) rows)=
    BinaryILP.nonzeros (pack (h+2) ((rows.map matrixRow).map realizeRow))
  rw [same]

theorem one_bit_nonpositive (z : Int) (fits : SignedWidths.fits z 1) : z≤0 := by
  simp only [SignedWidths.fits,Nat.sub_self,Nat.pow_zero,Int.ofNat_eq_natCast] at fits
  omega

theorem payload_lower (n m a r N M A R : Nat) (vertices : N≤n) (rows : M≤m)
    (coefficients : A≤a) (rhs : R≤r) : M*(N*A+R)≤m*(n*a+r) :=
  Nat.mul_le_mul rows (Nat.add_le_add (Nat.mul_le_mul vertices coefficients) rhs)

theorem decision_frontier_lower {h : Nat} (rows : List (ProjectedRow h)) (a b : Nat)
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y) (aPositive : 0<a) (bPositive : 0<b)
    (aFits : ∀ r∈rows, SignedWidths.fits r.first a) (bFits : ∀ r∈rows, SignedWidths.fits r.rhs b) :
    if b=1 then
      3≤h+2 ∧ 2≤rows.length ∧ 5≤nonzeros rows ∧ 2≤a ∧ 1≤b ∧
        14≤rows.length*((h+2)*a+b)
    else
      2≤h+2 ∧ 2≤rows.length ∧ 4≤nonzeros rows ∧ 2≤a ∧ 2≤b ∧
        12≤rows.length*((h+2)*a+b) := by
  have rowLower := xor_rows_minimum rows correct
  have coefficientLower := coefficient_field_minimum rows a correct aPositive aFits
  by_cases unit : b=1
  · rw [ite_eq_left unit]
    have nonpositive (r : ProjectedRow h) (member : r∈rows) : r.rhs≤0 :=
      one_bit_nonpositive r.rhs (unit ▸ bFits r member)
    have privateLower := rhs_private_minimum rows correct nonpositive
    have slots : 3≤h+2 := by omega
    have field : 1≤b := by omega
    have payload := payload_lower (h+2) rows.length a b 3 2 2 1 slots rowLower coefficientLower field
    exact ⟨slots,rowLower,rhs_nonzeros_minimum rows correct nonpositive,coefficientLower,field,payload⟩
  · rw [ite_eq_right unit]
    have slots : 2≤h+2 := by omega
    have field : 2≤b := by omega
    have payload := payload_lower (h+2) rows.length a b 2 2 2 2 slots rowLower coefficientLower field
    exact ⟨slots,rowLower,nonzeros_minimum rows correct,coefficientLower,field,payload⟩

theorem strict_frontier_lower {h : Nat} (rows : List (ProjectedRow h)) (a b q : Nat)
    (strict : 1<q) (counts : ∀ x y, fiberCount rows x y=if x≠y then q else 0)
    (aPositive : 0<a) (bPositive : 0<b)
    (aFits : ∀ r∈rows, SignedWidths.fits r.first a) (bFits : ∀ r∈rows, SignedWidths.fits r.rhs b) :
    if b=1 then
      4≤h+2 ∧ 2≤rows.length ∧ 5≤nonzeros rows ∧ 2≤a ∧ 1≤b ∧
        18≤rows.length*((h+2)*a+b)
    else
      3≤h+2 ∧ 2≤rows.length ∧ 4≤nonzeros rows ∧ 2≤a ∧ 2≤b ∧
        16≤rows.length*((h+2)*a+b) := by
  have correct := counted_correct rows q (by omega) counts
  have rowLower := xor_rows_minimum rows correct
  have coefficientLower := coefficient_field_minimum rows a correct aPositive aFits
  by_cases unit : b=1
  · rw [ite_eq_left unit]
    have nonpositive (r : ProjectedRow h) (member : r∈rows) : r.rhs≤0 :=
      one_bit_nonpositive r.rhs (unit ▸ bFits r member)
    have privateLower := strict_rhs_private_minimum rows q strict counts nonpositive
    have slots : 4≤h+2 := by omega
    have field : 1≤b := by omega
    have payload := payload_lower (h+2) rows.length a b 4 2 2 1 slots rowLower coefficientLower field
    exact ⟨slots,rowLower,rhs_nonzeros_minimum rows correct nonpositive,coefficientLower,field,payload⟩
  · rw [ite_eq_right unit]
    have privateLower := strict_private_minimum rows q strict counts
    have slots : 3≤h+2 := by omega
    have field : 2≤b := by omega
    have payload := payload_lower (h+2) rows.length a b 3 2 2 2 slots rowLower coefficientLower field
    exact ⟨slots,rowLower,nonzeros_minimum rows correct,coefficientLower,field,payload⟩

end NPFormal.ProjectedILPFields
