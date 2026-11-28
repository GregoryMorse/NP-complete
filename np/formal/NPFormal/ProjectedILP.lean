import NPFormal.LinearPairs
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ProjectedILP
open GadgetSubstitution BinaryILP LinearPairs

/-- Free private coordinates have a common minimizing assignment for a single row. -/
def helperMinimum {A : Type} (coefficient : A → Int) : A → Bool :=
  fun i => decide (coefficient i<0)

theorem bit_minimum (a : Int) (b : Bool) :
    a*IntegerSums.bit (decide (a<0))≤a*IntegerSums.bit b := by
  by_cases negative : a<0 <;> cases b <;> simp [IntegerSums.bit,negative] <;> omega

theorem dot_minimum {A : Type} (xs : List A) (coefficient : A → Int) (w : A → Bool) :
    IntegerSums.dot xs coefficient (helperMinimum coefficient)≤IntegerSums.dot xs coefficient w := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons i rest ih =>
    have head := bit_minimum (coefficient i) (w i)
    change coefficient i*IntegerSums.bit (decide (coefficient i<0))+
      IntegerSums.dot rest coefficient (helperMinimum coefficient)≤
      coefficient i*IntegerSums.bit (w i)+IntegerSums.dot rest coefficient w
    omega

theorem xor_not_one_row {A : Type} (xs : List A) (a b rhs : Int) (coefficient : A → Int)
    (correct : ∀ x y : Bool,
      (∃ w : A → Bool, a*IntegerSums.bit x+b*IntegerSums.bit y+
        IntegerSums.dot xs coefficient w≤rhs) ↔ x≠y) : False := by
  obtain ⟨left,leftOK⟩ := (correct false true).mpr (by decide)
  obtain ⟨right,rightOK⟩ := (correct true false).mpr (by decide)
  have leftMin := dot_minimum xs coefficient left
  have rightMin := dot_minimum xs coefficient right
  have zeroBad : ¬(a*IntegerSums.bit false+b*IntegerSums.bit false+
      IntegerSums.dot xs coefficient (helperMinimum coefficient)≤rhs) := by
    intro accepted
    exact (correct false false).mp ⟨helperMinimum coefficient,accepted⟩ rfl
  have oneBad : ¬(a*IntegerSums.bit true+b*IntegerSums.bit true+
      IntegerSums.dot xs coefficient (helperMinimum coefficient)≤rhs) := by
    intro accepted
    exact (correct true true).mp ⟨helperMinimum coefficient,accepted⟩ rfl
  simp only [IntegerSums.bit,Bool.false_eq_true,ite_false,ite_true,Int.mul_zero,
    Int.mul_one,Int.zero_add,Int.add_zero] at leftOK rightOK zeroBad oneBad
  omega

/-- Coordinate-retaining rows; every private Boolean coordinate is unrestricted. -/
structure ProjectedRow (h : Nat) where
  first : Int
  second : Int
  privateCoefficient : Fin h → Int
  rhs : Int

def projectedAccepts {h : Nat} (rows : List (ProjectedRow h)) (x y : Bool) : Prop :=
  ∃ w : Fin h → Bool, ∀ r∈rows,
    r.first*IntegerSums.bit x+r.second*IntegerSums.bit y+
      IntegerSums.dot (List.finRange h) r.privateCoefficient w≤r.rhs

theorem dot_last {n : Nat} (coefficient : Fin (n+1) → Int) (w : Fin n → Bool) (tag : Bool) :
    IntegerSums.dot (List.finRange (n+1)) coefficient (Fin.lastCases tag w)=
      IntegerSums.dot (List.finRange n) (fun i => coefficient i.castSucc) w+
        coefficient (Fin.last n)*IntegerSums.bit tag := by
  simp [IntegerSums.dot,IntegerSums.total,List.finRange_succ_last,List.map_map,Function.comp_def]

def matrixRow {h : Nat} (r : Row (h+2)) : ProjectedRow h where
  first := r.coefficient (Fin.last h).castSucc
  second := r.coefficient (Fin.last (h+1))
  privateCoefficient := fun i => r.coefficient i.castSucc.castSucc
  rhs := r.rhs

theorem matrixRow_lhs {h : Nat} (r : Row (h+2)) (w : Fin h → Bool) (x y : Bool) :
    r.lhs (Fin.lastCases y (Fin.lastCases x w))=
      (matrixRow r).first*IntegerSums.bit x+(matrixRow r).second*IntegerSums.bit y+
        IntegerSums.dot (List.finRange h) (matrixRow r).privateCoefficient w := by
  unfold Row.lhs
  rw [dot_last,dot_last]
  simp only [matrixRow]
  omega

theorem matrix_projection {h : Nat} (rows : List (Row (h+2))) (x y : Bool) :
    (∃ w : Fin h → Bool, accepts (pack (h+2) rows) (Fin.lastCases y (Fin.lastCases x w))) ↔
      projectedAccepts (rows.map matrixRow) x y := by
  simp only [projectedAccepts,accepts_iff,pack,List.mem_map]
  constructor
  · rintro ⟨w,accepted⟩
    refine ⟨w,?_⟩
    intro r member
    obtain ⟨original,member,same⟩ := member
    subst r
    exact (matrixRow_lhs original w x y) ▸ accepted original member
  · rintro ⟨w,accepted⟩
    refine ⟨w,?_⟩
    intro r member
    have row := accepted (matrixRow r) ⟨r,member,rfl⟩
    exact (matrixRow_lhs r w x y).symm ▸ row

/-- An all-helper row lower bound, not an unrestricted reduction lower bound. -/
theorem xor_rows_minimum {h : Nat} (rows : List (ProjectedRow h))
    (correct : ∀ x y, projectedAccepts rows x y ↔ x≠y) : 2≤rows.length := by
  cases rows with
  | nil =>
    have accepted : projectedAccepts ([] : List (ProjectedRow h)) false false :=
      ⟨fun _ => false,by simp⟩
    exact False.elim ((correct false false).mp accepted rfl)
  | cons r rest =>
    cases rest with
    | nil =>
      apply False.elim
      apply xor_not_one_row (List.finRange h) r.first r.second r.rhs r.privateCoefficient
      intro x y
      simpa only [projectedAccepts,List.mem_singleton,forall_eq] using correct x y
    | cons next tail => simp

theorem signed_matrix_rows_minimum {h : Nat} (rows : List (Row (h+2)))
    (correct : ∀ x y,
      (∃ w : Fin h → Bool, accepts (pack (h+2) rows) (Fin.lastCases y (Fin.lastCases x w))) ↔ x≠y) :
    2≤rows.length := by
  have lower := xor_rows_minimum (rows.map matrixRow)
    (fun x y => (matrix_projection rows x y).symm.trans (correct x y))
  simpa only [List.length_map] using lower

theorem two_item_attainment :
    (subsetSum (fun _ : Fin 2 => 1) 1).rows.length=2 ∧
    ∀ w : Fin 2 → Bool, accepts (subsetSum (fun _ : Fin 2 => 1) 1) w ↔ w 0≠w 1 := by
  constructor
  · rfl
  · intro w
    rw [subsetSum_semantics]
    change (if w 0 then 1 else 0)+(if w 1 then 1 else 0)+0=1 ↔ _
    cases w 0 <;> cases w 1 <;> decide

def fiberTruth {h : Nat} (rows : List (ProjectedRow h)) (x y : Bool)
    (w : Fin h → Bool) : Bool :=
  rows.all (fun r => decide (r.first*IntegerSums.bit x+r.second*IntegerSums.bit y+
    IntegerSums.dot (List.finRange h) r.privateCoefficient w≤r.rhs))

def fiberCount {h : Nat} (rows : List (ProjectedRow h)) (x y : Bool) : Nat :=
  CountCubes.count (fiberTruth rows x y)

theorem count_positive_iff {h : Nat} (predicate : (Fin h → Bool) → Bool) :
    0<CountCubes.count predicate ↔ ∃ w, predicate w=true := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro none
    have empty : predicate=(fun _ => false) := by
      funext w
      cases flag : predicate w
      · rfl
      · exact False.elim (none ⟨w,flag⟩)
    rw [empty,CountCubes.count_false] at positive
    omega
  · rintro ⟨w,accepted⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨(CanonicalColumns.columns h).complete w,accepted⟩)

theorem fiber_positive {h : Nat} (rows : List (ProjectedRow h)) (x y : Bool) :
    0<fiberCount rows x y ↔ projectedAccepts rows x y := by
  rw [fiberCount,count_positive_iff]
  simp [fiberTruth,projectedAccepts,List.all_eq_true,decide_eq_true_eq]

theorem positive_uniform_rows_minimum {h : Nat} (rows : List (ProjectedRow h))
    (q : Nat) (positive : 0<q)
    (counts : ∀ x y, fiberCount rows x y=if x≠y then q else 0) : 2≤rows.length := by
  apply xor_rows_minimum rows
  intro x y
  rw [← fiber_positive,counts]
  by_cases different : x≠y <;> simp [different,positive]

theorem strict_private_minimum {h : Nat} (rows : List (ProjectedRow h)) (q : Nat)
    (strict : 1<q) (counts : ∀ x y, fiberCount rows x y=if x≠y then q else 0) : 1≤h := by
  cases h with
  | zero =>
    have capacity := CountCubes.count_le (fiberTruth rows false true)
    have models := counts false true
    change fiberCount rows false true≤1 at capacity
    have equal : fiberCount rows false true=q := by simpa using models
    omega
  | succ h => omega

def xorRows (h : Nat) : List (ProjectedRow h) :=
  [⟨1,1,fun _ => 0,1⟩,⟨-1,-1,fun _ => 0,-1⟩]

def realizeRow {h : Nat} (r : ProjectedRow h) : Row (h+2) :=
  ⟨Fin.lastCases r.second (Fin.lastCases r.first r.privateCoefficient),r.rhs⟩

abbrev realize {h : Nat} (rows : List (ProjectedRow h)) : Instance :=
  pack (h+2) (rows.map realizeRow)

theorem matrixRow_realize {h : Nat} (r : ProjectedRow h) : matrixRow (realizeRow r)=r := by
  cases r
  simp [matrixRow,realizeRow]

theorem xor_accepts (h : Nat) (w : Fin h → Bool) (x y : Bool) :
    accepts (realize (xorRows h)) (Fin.lastCases y (Fin.lastCases x w)) ↔ x≠y := by
  cases x <;> cases y <;>
    simp [realize,pack,accepts,xorRows,realizeRow,Row.lhs,dot_last,
      IntegerSums.dot_constant,IntegerSums.bit]

theorem restore {h : Nat} (w : Fin (h+2) → Bool) :
    Fin.lastCases (w (Fin.last (h+1)))
      (Fin.lastCases (w (Fin.last h).castSucc) (fun i : Fin h => w i.castSucc.castSucc))=w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

def endpointCodec (h : Nat) : WitnessEquiv ((Bool × Bool) × (Fin h → Bool)) (Fin (h+2) → Bool) where
  encode source := Fin.lastCases (n:=h+1) (motive:=fun _ => Bool) source.1.2
    (Fin.lastCases (n:=h) (motive:=fun _ => Bool) source.1.1 source.2)
  decode target := ((target (Fin.last h).castSucc,target (Fin.last (h+1))),
    fun i => target i.castSucc.castSucc)
  decode_encode source := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · funext i;simp
  encode_decode target := restore target

def xorWitnesses (h : Nat) :
    WitnessEquiv {source : (Bool × Bool) × (Fin h → Bool) // source.1.1≠source.1.2}
      (Solutions problem (realize (xorRows h))) :=
  (endpointCodec h).restrict _ _ (fun source =>
    (xor_accepts h source.2 source.1.1 source.1.2).symm)

def xorBoolWitnesses (h : Nat) :
    WitnessEquiv {source : (Bool × Bool) × (Fin h → Bool) // decide (source.1.1≠source.1.2)=true}
      (Solutions problem (realize (xorRows h))) :=
  ((WitnessEquiv.refl ((Bool × Bool) × (Fin h → Bool))).restrict _ _
    (fun source => by simp only [decide_eq_true_eq,WitnessEquiv.refl,id_eq])).trans (xorWitnesses h)

def xorEnumeration (h : Nat) :
    Enumeration {source : (Bool × Bool) × (Fin h → Bool) // decide (source.1.1≠source.1.2)=true} :=
  FiniteModels.filterEnumeration
    ((BooleanGadgets.boolEnumeration.product BooleanGadgets.boolEnumeration).product (CanonicalColumns.columns h))
    (fun source => decide (source.1.1≠source.1.2))

theorem xor_enumeration_length (h : Nat) : (xorEnumeration h).values.length=2*2^h := by
  rw [xorEnumeration,FiniteModels.filterEnumeration_length]
  simp [Enumeration.product,BooleanGadgets.boolEnumeration,List.filter_map,
    Function.comp_def,CanonicalColumns.columns_length,Nat.two_mul]
  have empty := CountCubes.count_false h
  have full : ((CanonicalColumns.columns h).values.filter (fun _ => true)).length=2^h := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    exact CanonicalColumns.columns_length h
  change ((CanonicalColumns.columns h).values.filter (fun _ => false)).length+
    (((CanonicalColumns.columns h).values.filter (fun _ => true)).length+
      (((CanonicalColumns.columns h).values.filter (fun _ => true)).length+
        ((CanonicalColumns.columns h).values.filter (fun _ => false)).length))=2^h+2^h
  change ((CanonicalColumns.columns h).values.filter (fun _ => false)).length=0 at empty
  rw [empty,full]
  omega

theorem xor_model_count (h : Nat) : ILPCountBounds.models (realize (xorRows h))=2*2^h := by
  classical
  letI : BEq (Solutions problem (realize (xorRows h))) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions problem (realize (xorRows h))) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have counted := witness_count_eq (xorBoolWitnesses h) (xorEnumeration h)
    (ILPCountBounds.modelEnumeration (realize (xorRows h)))
  rw [xor_enumeration_length,ILPCountBounds.modelEnumeration_length] at counted
  exact counted.symm

theorem xor_fibers (h : Nat) (x y : Bool) :
    fiberCount (xorRows h) x y=if x≠y then 2^h else 0 := by
  have relation : fiberTruth (xorRows h) x y=(fun _ => decide (x≠y)) := by
    funext w
    cases x <;> cases y <;>
      simp [fiberTruth,xorRows,IntegerSums.dot_constant,IntegerSums.bit]
  rw [fiberCount,relation]
  by_cases different : x≠y
  · simp only [ite_eq_left different,decide_eq_true different]
    change ((CanonicalColumns.columns h).values.filter (fun _ => true)).length=2^h
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    exact CanonicalColumns.columns_length h
  · simp [different]

theorem exact_row_attainment :
    (xorRows 0).length=2 ∧ ∀ x y, fiberCount (xorRows 0) x y=if x≠y then 1 else 0 := by
  exact ⟨rfl,fun x y => xor_fibers 0 x y⟩

theorem division_row_attainment :
    (xorRows 1).length=2 ∧ ∀ x y, fiberCount (xorRows 1) x y=if x≠y then 2 else 0 := by
  exact ⟨rfl,fun x y => xor_fibers 1 x y⟩

end NPFormal.ProjectedILP
