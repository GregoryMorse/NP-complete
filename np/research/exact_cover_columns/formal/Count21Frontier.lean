import Count21Payload
import NarrowRowCounts
import ILPColumnCompression
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.Count21Frontier
open ILPCountBounds RowCountSpectrum Count21Payload NarrowRowCounts

theorem unit_count (n : Nat) (enough : 5≤n) (cutoff : Int)
    (count : cumulative (List.replicate n 1) cutoff=21) : n=20 ∧ cutoff=1 := by
  have bounds := cutoff_range (List.replicate n (1 : Int)) cutoff (by simpa using enough)
    (by intro z member; simp_all) count
  have top : cutoff<(n : Int) := by simpa using bounds.2
  have six : 6≤n := by
    by_cases h : 6≤n
    · exact h
    · exact (small_unit_count n enough (by omega) cutoff bounds.1 top count).elim
  have ceiling : cutoff<2 := by
    apply Int.lt_of_not_ge
    intro high
    have base : cumulative (List.replicate 6 1) 2=22 := by decide
    have more := units_mono six 2
    have later := limit_mono (List.replicate n (1 : Int)) high
    omega
  by_cases zero : cutoff=0
  · rw [zero,units_zero] at count
    contradiction
  · have one : cutoff=1 := by omega
    rw [one,units_one] at count
    exact ⟨by omega,one⟩

theorem unit_one_row (p : BinaryILP.Instance) (count : models p=21)
    (one : p.rows.length=1) (units : p.coefficientBits=1) : p.n=20 ∧ 6≤p.rhsBits := by
  obtain ⟨row,only⟩ := List.length_eq_one_iff.mp one
  have rowIn : row∈p.rows := by simp [only]
  have coefficient : ∀ i,row.coefficient i= -1 := by
    intro i
    have fit := p.coefficientsFit row rowIn i
    rw [units] at fit
    change (-1 : Int)≤row.coefficient i ∧ row.coefficient i<1 at fit
    have nonzero := no_zero p row only count i
    omega
  have data : coefficients row=List.replicate p.n (-1) := by
    unfold coefficients
    calc
      _ = (List.finRange p.n).map (fun _ => (-1 : Int)) :=
        List.map_congr_left (fun i _ => coefficient i)
      _ = _ := by simp [List.map_const']
  have magnitudesEqual : magnitudes (coefficients row)=List.replicate p.n 1 := by
    rw [data]
    simp [magnitudes,RowNormalization.weight]
  have shift : negativeShift (coefficients row)=p.n := by
    rw [data]
    simp [negativeShift,RowNormalization.negative,List.sum_replicate_int]
  have normalizedCount : cumulative (List.replicate p.n 1) (row.rhs+(p.n : Int))=21 := by
    rw [← magnitudesEqual,← shift,← normalized,← single_row p row only,count]
  obtain ⟨size,cutoff⟩ := unit_count p.n (exact_variables p count) _ normalizedCount
  have rhs : row.rhs= -19 := by omega
  have lower : 6≤p.rhsBits := by
    apply Nat.le_of_not_gt
    intro narrow
    have fits := p.rhsFit row rowIn
    rw [rhs] at fits
    exact (show ¬SignedWidths.fits (-19) 5 by decide)
      (SignedWidths.fits_mono (-19) _ 5 (by omega) fits)
  exact ⟨size,lower⟩

theorem two_bit_one_row (p : BinaryILP.Instance) (count : models p=21) (one : p.rows.length=1)
    (two : p.coefficientBits=2) (small : p.n<20) : 10≤p.n ∧ 4≤p.rhsBits := by
  have enough : 8≤p.n := by
    by_cases h : 8≤p.n
    · exact h
    · exact (two_excluded p count one two (by omega)).elim
  obtain ⟨r,only⟩ := List.length_eq_one_iff.mp one
  have member : r∈p.rows := by simp [only]
  have ranges : ∀ z∈coefficients r,-2≤z ∧ z<2 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    have fit := p.coefficientsFit r member i
    rw [two] at fit
    exact fit
  have narrow : ∀ z∈magnitudes (coefficients r),z=1 ∨ z=2 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have limits := ranges a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have nonzero := no_zero p r only count i
    unfold RowNormalization.weight
    split <;> omega
  obtain ⟨ones,twos,perm⟩ := binary_blocks (magnitudes (coefficients r)) narrow
  let xs := List.replicate ones (1 : Int) ++ List.replicate twos 2
  let limit := r.rhs+negativeShift (coefficients r)
  have size : p.n=ones+twos := by simpa [coefficients,magnitudes] using perm.length_eq
  have twosFit : twos≤p.n := by omega
  have count' : cumulative xs limit=21 := by
    rw [← perm_count perm limit,← normalized,← single_row p r only,count]
  have allowed := block_weights ones twos
  have nonneg : ∀ z∈xs,0≤z := by
    intro z hz
    rcases allowed z hz with rfl | rfl <;> decide
  have greatest : ∀ z∈xs,z≤2 := by
    intro z hz
    rcases allowed z hz with rfl | rfl <;> decide
  have cutLow := (cutoff_range xs limit (by simp [xs,← size]; omega) nonneg count').1
  have cutHigh := small_cutoff xs greatest (by simp [xs,← size]; omega) limit count'
  let cut : Fin 4 := ⟨limit.toNat,by omega⟩
  have cast : (cut.val : Int)=limit := Int.toNat_of_nonneg cutLow
  have known := lookup_correct xs allowed cut
  rw [cast,count'] at known
  have onesEq : p.n-twos=ones := by omega
  have evaluated := two_bit_frontier_census ⟨p.n,small⟩ ⟨twos,by omega⟩ cut enough twosFit
    (by simpa only [onesEq] using known)
  have twosCount : (magnitudes (coefficients r)).count 2=twos := by
    simpa [List.count_replicate] using perm.count_eq (2 : Int)
  have shift := sum_negative_twos (coefficients r) ranges
  rw [twosCount] at shift
  have largest := evaluated.2
  change (cut.val : Int)-2*(twos : Int)≤ -5 at largest
  rw [cast] at largest
  have rhsBound : r.rhs≤ -5 := by dsimp [limit] at largest; omega
  have lower : 4≤p.rhsBits := by
    apply Nat.le_of_not_gt
    intro short
    have fits := SignedWidths.fits_mono r.rhs p.rhsBits 3 (by omega) (p.rhsFit r member)
    change (-4 : Int)≤r.rhs ∧ r.rhs<4 at fits
    omega
  exact ⟨evaluated.1,lower⟩

theorem one_row_nonzeros (p : BinaryILP.Instance) (count : models p=21)
    (one : p.rows.length=1) : BinaryILP.nonzeros p=p.n := by
  obtain ⟨r,only⟩ := List.length_eq_one_iff.mp one
  have active : ((List.finRange p.n).filter (fun i => decide (r.coefficient i≠0)))=List.finRange p.n :=
    List.filter_eq_self.mpr (fun i _ => decide_eq_true (no_zero p r only count i))
  simp only [BinaryILP.nonzeros,only,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,BinaryILP.rowNonzeros,active,List.length_finRange]

/-- Every exact one-row target is bounded by one of the four attained format
    vectors. The remaining size coordinates follow from nonzeros and payload. -/
theorem exact_one_row_frontier (p : BinaryILP.Instance) (count : models p=21)
    (one : p.rows.length=1) : BinaryILP.nonzeros p=p.n ∧
    ((5≤p.n ∧ 3≤p.coefficientBits) ∨
     (10≤p.n ∧ 2≤p.coefficientBits ∧ 4≤p.rhsBits) ∨
     (20≤p.n ∧ 2≤p.coefficientBits) ∨
     (20≤p.n ∧ 6≤p.rhsBits)) := by
  refine ⟨one_row_nonzeros p count one,?_⟩
  have positive := p.coefficientPositive
  by_cases large : 3≤p.coefficientBits
  · exact Or.inl ⟨exact_variables p count,large⟩
  by_cases unit : p.coefficientBits=1
  · obtain ⟨size,field⟩ := unit_one_row p count one unit
    exact Or.inr (Or.inr (Or.inr ⟨by omega,field⟩))
  have two : p.coefficientBits=2 := by omega
  by_cases many : 20≤p.n
  · exact Or.inr (Or.inr (Or.inl ⟨many,by omega⟩))
  · obtain ⟨size,field⟩ := two_bit_one_row p count one two (by omega)
    exact Or.inr (Or.inl ⟨size,by omega,field⟩)

theorem exact_multiple_rows (p : BinaryILP.Instance) (count : models p=21)
    (multi : 2≤p.rows.length) : 5≤p.n ∧ 2≤p.rows.length ∧ 5≤BinaryILP.nonzeros p ∧ 12≤BinaryILP.payload p := by
  have enough := exact_variables p count
  have odd : models p%2=1 := by omega
  have active := ILPActiveColumns.odd_use_all p odd
  exact ⟨enough,multi,Nat.le_trans enough active,exact_lower p count⟩

theorem strict_sparse_support (p : BinaryILP.Instance) (q : Nat) (strict : 1<q)
    (count : models p=21*q) (sparse : BinaryILP.nonzeros p≤5) :
    CountCubes.count (ILPActiveColumns.projected (truth p) (ILPActiveColumns.live p))=21 := by
  let active := ILPActiveColumns.live p
  let remaining := CountCubes.count (ILPActiveColumns.projected (truth p) active)
  have used : SupportCompression.size active≤5 := Nat.le_trans (ILPActiveColumns.active_le_nonzeros p) sparse
  have power : 2^(SupportCompression.size active)≤(2 : Nat)^5 := Nat.pow_le_pow_right (by decide) used
  have small : remaining≤32 := Nat.le_trans (CountCubes.count_le _) power
  have factor : models p=remaining*2^(ILPActiveColumns.freeSize active) := ILPActiveColumns.supported_models p
  have divisible : 21 ∣ remaining*2^(ILPActiveColumns.freeSize active) := factor ▸ ⟨q,count⟩
  have coprime : Nat.Coprime 21 2 := by decide
  obtain ⟨other,other_eq⟩ := (coprime.pow_right _).dvd_of_dvd_mul_right divisible
  have positive : 0<remaining := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul,count] at factor
    omega
  change remaining=21
  omega

/-- A strict encoding that uses at most five nonzero entries always admits a
    smaller exact target by deleting columns of zero coefficients. -/
theorem strict_sparse_compression (p : BinaryILP.Instance) (q : Nat) (strict : 1<q)
    (count : models p=21*q) (sparse : BinaryILP.nonzeros p≤5) :
    models (ILPColumnCompression.emit p)=21 ∧
    BinaryILP.payload (ILPColumnCompression.emit p)<BinaryILP.payload p := by
  have projected := strict_sparse_support p q strict count sparse
  rw [ILPColumnCompression.projected_eq p] at projected
  have variables := strict_variables p q strict count
  have active := ILPActiveColumns.active_le_nonzeros p
  have dimension := ILPActiveColumns.dimension (ILPActiveColumns.live p)
  have omits : 0<ILPActiveColumns.freeSize (ILPActiveColumns.live p) := by omega
  have rows := rows_required p q count
  exact ⟨projected,ILPColumnCompression.payload_strict p (by omega) omits⟩

def rowOf (weights : List Int) (rhs : Int) : BinaryILP.Row weights.length :=
  ⟨fun i => weights[i.val]'i.isLt,rhs⟩

def rowTarget (weights : List Int) (rhs : Int) : BinaryILP.Instance :=
  BinaryILP.pack weights.length [rowOf weights rhs]

theorem row_of_coefficients (weights : List Int) (rhs : Int) : coefficients (rowOf weights rhs)=weights := by
  unfold coefficients rowOf List.finRange
  rw [List.map_ofFn]
  exact List.ofFn_getElem

theorem row_target_count (weights : List Int) (rhs : Int) :
    models (rowTarget weights rhs)=cumulative weights rhs := by
  have formula := single_row (rowTarget weights rhs) (rowOf weights rhs) rfl
  change models (rowTarget weights rhs)=cumulative (coefficients (rowOf weights rhs)) rhs at formula
  rw [row_of_coefficients] at formula
  exact formula

theorem row_target_sizes (weights : List Int) (rhs : Int) :
    let p := rowTarget weights rhs
    p.n=weights.length ∧ p.rows.length=1 ∧ BinaryILP.nonzeros p=(weights.filter (fun z => decide (z≠0))).length ∧
      p.coefficientBits=SignedWidths.fieldWidth weights ∧ p.rhsBits=SignedWidths.width rhs ∧
      BinaryILP.payload p=weights.length*SignedWidths.fieldWidth weights+SignedWidths.width rhs := by
  dsimp only
  have coefficientData : BinaryILP.coefficientData weights.length [rowOf weights rhs]=weights := by
    change coefficients (rowOf weights rhs) ++ []=weights
    rw [List.append_nil,row_of_coefficients]
  have support := congrArg (fun values => (values.filter (fun z => decide (z≠0))).length)
    (row_of_coefficients weights rhs)
  have nonzeros : BinaryILP.nonzeros (rowTarget weights rhs)=(weights.filter (fun z => decide (z≠0))).length := by
    change ((List.finRange weights.length).filter (fun i => decide ((rowOf weights rhs).coefficient i≠0))).length=
      (weights.filter (fun z => decide (z≠0))).length
    simpa only [coefficients,List.filter_map,List.length_map,Function.comp_def] using support
  have computeA : (rowTarget weights rhs).coefficientBits=SignedWidths.fieldWidth weights :=
    congrArg SignedWidths.fieldWidth coefficientData
  have computeB : (rowTarget weights rhs).rhsBits=SignedWidths.width rhs := SignedWidths.field_singleton rhs
  refine ⟨rfl,rfl,nonzeros,computeA,computeB,?_⟩
  change weights.length*1*(rowTarget weights rhs).coefficientBits+1*(rowTarget weights rhs).rhsBits=_
  simp [computeA,computeB]

def tenWeights : List Int := List.replicate 5 (-2) ++ List.replicate 5 1

def mixedTwentyWeights : List Int := -1 :: List.replicate 19 1

def unitTwentyWeights : List Int := List.replicate 20 (-1)

theorem ten_attained_count : models (rowTarget tenWeights (-8))=21 := by
  rw [row_target_count,normalized]
  have weights : magnitudes tenWeights=List.replicate 5 2 ++ List.replicate 5 1 := rfl
  have shifted : -8+negativeShift tenWeights=2 := by decide
  rw [weights,shifted]
  let list : List Int := List.replicate 5 2 ++ List.replicate 5 1
  have allowed : ∀ z∈list,z=1 ∨ z=2 := by
    intro z member
    rcases List.mem_append.mp member with h | h
    · exact Or.inr (List.eq_of_mem_replicate h)
    · exact Or.inl (List.eq_of_mem_replicate h)
  exact (lookup_correct list allowed (2 : Fin 4)).symm.trans (by decide)

theorem mixed_twenty_attained_count : models (rowTarget mixedTwentyWeights 0)=21 := by
  rw [row_target_count,normalized]
  have weights : magnitudes mixedTwentyWeights=List.replicate 20 1 := rfl
  have shifted : (0 : Int)+negativeShift mixedTwentyWeights=1 := by decide
  rw [weights,shifted,units_one]

theorem unit_twenty_attained_count : models (rowTarget unitTwentyWeights (-19))=21 := by
  rw [row_target_count,normalized]
  have weights : magnitudes unitTwentyWeights=List.replicate 20 1 := rfl
  have shifted : -19+negativeShift unitTwentyWeights=1 := by decide
  rw [weights,shifted,units_one]

theorem width_at_boundary (z : Int) (bits : Nat) (positive : 0<bits)
    (fits : SignedWidths.fits z bits) (tight : ¬SignedWidths.fits z (bits-1)) :
    SignedWidths.width z=bits := by
  apply SignedWidths.unique z bits positive fits
  intro smaller _ smallFits
  apply Nat.le_of_not_gt
  intro short
  exact tight (SignedWidths.fits_mono z _ _ (by omega) smallFits)

theorem ten_fields : SignedWidths.fieldWidth tenWeights=2 ∧ SignedWidths.width (-8)=4 := by
  have minusTwo : SignedWidths.width (-2)=2 := width_at_boundary (-2) 2 (by decide) (by decide) (by decide)
  refine ⟨?_,width_at_boundary (-8) 4 (by decide) (by decide) (by decide)⟩
  rw [tenWeights,SignedWidths.field_append,SignedWidths.field_replicate,SignedWidths.field_replicate]
  simp only [show (5 : Nat)≠0 by decide,ite_false,minusTwo,SignedWidths.one_width]
  decide

theorem mixed_twenty_fields : SignedWidths.fieldWidth mixedTwentyWeights=2 ∧ SignedWidths.width 0=1 := by
  refine ⟨?_,SignedWidths.zero_width⟩
  change max (SignedWidths.width (-1)) (SignedWidths.fieldWidth (List.replicate 19 1))=2
  rw [SignedWidths.field_replicate,SignedWidths.minus_one_width,SignedWidths.one_width]
  decide

theorem unit_twenty_fields : SignedWidths.fieldWidth unitTwentyWeights=1 ∧ SignedWidths.width (-19)=6 := by
  refine ⟨?_,width_at_boundary (-19) 6 (by decide) (by decide) (by decide)⟩
  rw [unitTwentyWeights,SignedWidths.field_replicate,SignedWidths.minus_one_width]
  decide

end NPFormal.Count21Frontier
