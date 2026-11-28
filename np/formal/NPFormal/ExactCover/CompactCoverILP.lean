import NPFormal.ExactCover.IndexedExactCover
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactCoverILP
open IndexedExactCover

def support (p : Instance) (e : Fin p.elements) : List (Fin p.rows) :=
  (List.finRange p.rows).filter (p.has · e)

def frequency (p : Instance) (e : Fin p.elements) : Nat := (support p e).length

def missing (p : Instance) : Prop := ∃ e,frequency p e=0

instance (p : Instance) : Decidable (missing p) := by unfold missing; infer_instance

def group (p : Instance) (e : Fin p.elements) : List (BinaryILP.Row p.rows) :=
  if 1<frequency p e then [signedRow p e 1,signedRow p e (-1)] else [signedRow p e (-1)]

def rows (p : Instance) : List (BinaryILP.Row p.rows) :=
  (List.finRange p.elements).flatMap (group p)

def live (p : Instance) : BinaryILP.Instance := BinaryILP.pack p.rows (rows p)

def output (p : Instance) : BinaryILP.Instance := if missing p then BinaryILP.falseInstance else live p

theorem hits_le (p : Instance) (w : Fin p.rows → Bool) (e : Fin p.elements) :
    hits p w e≤frequency p e := by
  have filtered := List.length_filter_le w (support p e)
  have test : (fun r => w r && p.has r e)=column p w e :=
    funext (fun r => Bool.and_comm (w r) (p.has r e))
  rw [support,List.filter_filter,test] at filtered
  exact filtered

theorem missing_empty (p : Instance) (absent : missing p) (w : Solutions IndexedExactCover.problem p) : False := by
  obtain ⟨e,gap⟩ := absent
  have low := hits_le p w.val e
  have good : hits p w.val e=1 := w.property e
  omega

theorem group_member (p : Instance) (e : Fin p.elements) (r : BinaryILP.Row p.rows) :
    r∈group p e ↔ r=signedRow p e (-1) ∨ (1<frequency p e ∧ r=signedRow p e 1) := by
  by_cases wide : 1<frequency p e <;> simp [group,wide,or_comm]

theorem row_member (p : Instance) (r : BinaryILP.Row p.rows) :
    r∈rows p ↔ ∃ e,r=signedRow p e (-1) ∨ (1<frequency p e ∧ r=signedRow p e 1) := by
  simp [rows,List.mem_flatMap,group_member]

theorem accepts_live (p : Instance) (w : Fin p.rows → Bool) :
    IndexedExactCover.valid p w ↔ BinaryILP.accepts (live p) w := by
  apply Iff.trans ?_ (BinaryILP.accepts_iff (live p) w).symm
  change IndexedExactCover.valid p w ↔ ∀ r∈rows p,r.lhs w≤r.rhs
  constructor
  · intro good r rIn
    obtain ⟨e,lhs⟩ := (row_member p r).mp rIn
    rcases lhs with rfl | ⟨_,rfl⟩ <;> rw [signed_sum,good e] <;> simp [signedRow]
  · intro accepted e
    have low := accepted (signedRow p e (-1)) ((row_member p _).mpr ⟨e,Or.inl rfl⟩)
    rw [signed_sum] at low
    change (-1 : Int)*(hits p w e : Int)≤-1 at low
    by_cases wide : 1<frequency p e
    · have high := accepted (signedRow p e 1) ((row_member p _).mpr ⟨e,Or.inr ⟨wide,rfl⟩⟩)
      rw [signed_sum] at high
      change (1 : Int)*(hits p w e : Int)≤1 at high
      omega
    · have high := hits_le p w e
      omega

def witnesses (p : Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem p) (Solutions BinaryILP.problem (output p)) := by
  by_cases absent : missing p
  · rw [output,ite_eq_left absent]
    exact ⟨fun w => (missing_empty p absent w).elim,
      fun w => (BinaryILP.false_empty w).elim,
      fun w => (missing_empty p absent w).elim,
      fun w => (BinaryILP.false_empty w).elim⟩
  · rw [output,ite_eq_right absent]
    exact (WitnessEquiv.refl _).restrict _ _ (accepts_live p)

def reduction : ParsimoniousReduction IndexedExactCover.problem BinaryILP.problem := ⟨output,witnesses⟩

def rowCount (p : Instance) : Nat :=
  ((List.finRange p.elements).map fun e => if 1<frequency p e then 2 else 1).sum

def nonzeroCount (p : Instance) : Nat :=
  ((List.finRange p.elements).map fun e => if 1<frequency p e then 2*frequency p e else frequency p e).sum

def bits (p : Instance) : Nat := if ∃ e,1<frequency p e then 2 else 1

theorem row_count (p : Instance) : (live p).rows.length=rowCount p := by
  change (rows p).length=rowCount p
  unfold rows rowCount
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases h : 1<frequency p e <;> simp [group,h]

theorem nonzero_count (p : Instance) : BinaryILP.nonzeros (live p)=nonzeroCount p := by
  have localCount (e : Fin p.elements) :
      ((group p e).map BinaryILP.rowNonzeros).sum=(if 1<frequency p e then 2*frequency p e else frequency p e) := by
    have up := row_nonzeros p e 1 (by decide)
    have low := row_nonzeros p e (-1) (by decide)
    change BinaryILP.rowNonzeros (signedRow p e 1)=frequency p e at up
    change BinaryILP.rowNonzeros (signedRow p e (-1))=frequency p e at low
    by_cases h : 1<frequency p e <;> simp [group,h,up,low,Nat.two_mul]
  have add (es : List (Fin p.elements)) :
      ((es.flatMap (group p)).map BinaryILP.rowNonzeros).sum =
        (es.map fun e => if 1<frequency p e then 2*frequency p e else frequency p e).sum := by
    induction es with
    | nil => rfl
    | cons e rest ih => simp [localCount,ih]
  exact add (List.finRange p.elements)

theorem positive_support (p : Instance) (e : Fin p.elements) (positive : 0<frequency p e) :
    ∃ r,p.has r e=true := by
  have nonempty : support p e≠[] := by
    intro nil
    simp [frequency,nil] at positive
  obtain ⟨head,tail,eq⟩ := List.exists_cons_of_ne_nil nonempty
  have atHead : head∈support p e := by simp [eq]
  exact ⟨head,(List.mem_filter.mp atHead).2⟩

theorem coefficient_bits (p : Instance) : (live p).coefficientBits=bits p := by
  let values := BinaryILP.coefficientData p.rows (rows p)
  have small (z : Int) (member : z∈values) : z=0 ∨ z=1 ∨ z=(-1) := by
    obtain ⟨r,present,v,rfl⟩ := (BinaryILP.coefficient_member (rows p) z).mp member
    obtain ⟨e,place⟩ := (row_member p r).mp present
    rcases place with rfl | ⟨_,rfl⟩ <;> cases h : p.has v e <;> simp [signedRow,IntegerSums.bit,h]
  have one : (1 : Int)∈values ↔ ∃ e,1<frequency p e := by
    rw [show values=BinaryILP.coefficientData p.rows (rows p) from rfl,BinaryILP.coefficient_member]
    constructor
    · rintro ⟨r,present,v,value⟩
      obtain ⟨e,place⟩ := (row_member p r).mp present
      rcases place with rfl | ⟨wide,_⟩
      · cases h : p.has v e <;> simp [signedRow,IntegerSums.bit,h] at value
      · exact ⟨e,wide⟩
    · rintro ⟨e,wide⟩
      obtain ⟨v,present⟩ := positive_support p e (by omega)
      refine ⟨signedRow p e 1,(row_member p _).mpr ⟨e,Or.inr ⟨wide,rfl⟩⟩,v,?_⟩
      simp [signedRow,IntegerSums.bit,present]
  change SignedWidths.fieldWidth values=bits p
  rw [signed_unit_field _ small]
  by_cases wide : ∃ e,1<frequency p e
  · rw [ite_eq_left (one.mpr wide),bits,ite_eq_left wide]
  · rw [ite_eq_right (fun h => wide (one.mp h)),bits,ite_eq_right wide]

theorem rhs_bits (p : Instance) : (live p).rhsBits=bits p := by
  let values := BinaryILP.rhsData (rows p)
  have small (z : Int) (member : z∈values) : z=0 ∨ z=1 ∨ z=(-1) := by
    obtain ⟨r,present,rfl⟩ := (BinaryILP.rhs_member (rows p) z).mp member
    obtain ⟨e,place⟩ := (row_member p r).mp present
    rcases place with rfl | ⟨_,rfl⟩ <;> simp [signedRow]
  have one : (1 : Int)∈values ↔ ∃ e,1<frequency p e := by
    rw [show values=BinaryILP.rhsData (rows p) from rfl,BinaryILP.rhs_member]
    constructor
    · rintro ⟨r,present,one⟩
      obtain ⟨e,place⟩ := (row_member p r).mp present
      rcases place with rfl | ⟨wide,_⟩
      · contradiction
      · exact ⟨e,wide⟩
    · rintro ⟨e,wide⟩
      exact ⟨signedRow p e 1,(row_member p _).mpr ⟨e,Or.inr ⟨wide,rfl⟩⟩,rfl⟩
  change SignedWidths.fieldWidth values=bits p
  rw [signed_unit_field _ small]
  by_cases wide : ∃ e,1<frequency p e
  · rw [ite_eq_left (one.mpr wide),bits,ite_eq_left wide]
  · rw [ite_eq_right (fun h => wide (one.mp h)),bits,ite_eq_right wide]

theorem emitted_live (p : Instance) :
    let q := live p
    q.n=p.rows ∧ q.rows.length=rowCount p ∧ BinaryILP.nonzeros q=nonzeroCount p ∧
      q.coefficientBits=bits p ∧ q.rhsBits=bits p ∧
      BinaryILP.payload q=p.rows*rowCount p*bits p+rowCount p*bits p := by
  exact ⟨rfl,row_count p,nonzero_count p,coefficient_bits p,rhs_bits p,by
    rw [BinaryILP.payload,row_count,coefficient_bits,rhs_bits] <;> rfl⟩

theorem dominates_reference (p : Instance) :
    let q := output p
    let prior := IndexedExactCover.ilp p
    q.n≤prior.n ∧ q.rows.length≤prior.rows.length ∧ BinaryILP.nonzeros q≤BinaryILP.nonzeros prior ∧
      q.coefficientBits≤prior.coefficientBits ∧ q.rhsBits≤prior.rhsBits ∧ BinaryILP.payload q≤BinaryILP.payload prior := by
  dsimp only
  by_cases absent : missing p
  · have selected : output p=BinaryILP.falseInstance := ite_eq_left absent
    rw [selected]
    exact BinaryILP.false_format_minimum (ilp p) (fun w yes =>
      missing_empty p absent ⟨w,(IndexedExactCover.semantics p w).mpr yes⟩)
  · have selected : output p=live p := ite_eq_right absent
    rw [selected]
    have n : (live p).n≤(ilp p).n := Nat.le_refl _
    have m : (live p).rows.length≤(ilp p).rows.length := by
      rw [row_count,IndexedExactCover.row_count]
      have bound : rowCount p≤FiniteRegions.mass (List.finRange p.elements) (fun _ => 2) := by
        apply FiniteRegions.mass_le
        intro e _
        change (if 1<frequency p e then 2 else 1)≤2
        split <;> omega
      simpa only [FiniteRegions.mass_const,List.length_finRange] using bound
    have z : BinaryILP.nonzeros (live p)≤BinaryILP.nonzeros (ilp p) := by
      rw [nonzero_count,nonzero_total]
      change FiniteRegions.mass (List.finRange p.elements)
        (fun e => if 1<frequency p e then 2*frequency p e else frequency p e)≤
        2*FiniteRegions.mass (List.finRange p.elements) (frequency p)
      rw [← FiniteRegions.mass_mul]
      apply FiniteRegions.mass_le
      intro e _
      split <;> omega
    have a : (live p).coefficientBits≤(ilp p).coefficientBits := by
      rw [coefficient_bits,coefficient_width,bits]
      by_cases wide : ∃ e,1<frequency p e
      · obtain ⟨e,cap⟩ := wide
        obtain ⟨v,seen⟩ := positive_support p e (by omega)
        simp [show ∃ e,1<frequency p e from ⟨e,cap⟩,show ∃ a b,p.has b a=true from ⟨e,v,seen⟩]
      · rw [ite_eq_right wide]
        split <;> decide
    have b : (live p).rhsBits≤(ilp p).rhsBits := by
      rw [rhs_bits,right_width,bits]
      by_cases wide : ∃ e,1<frequency p e
      · obtain ⟨e,cap⟩ := wide
        have positive := e.isLt
        simp [show ∃ e,1<frequency p e from ⟨e,cap⟩,show p.elements≠0 by omega]
      · rw [ite_eq_right wide]
        split <;> decide
    exact ⟨n,m,z,a,b,Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul n m) a) (Nat.mul_le_mul m b)⟩

end NPFormal.CompactCoverILP
