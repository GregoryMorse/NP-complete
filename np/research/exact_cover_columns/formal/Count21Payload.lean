import NPFormal.ILPCountBounds
import RowCountSpectrum
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000
set_option linter.unusedSimpArgs false

namespace NPFormal.Count21Payload
open ILPCountBounds RowCountSpectrum

theorem rows_required (p : BinaryILP.Instance) (q : Nat) (count : models p=21*q) :
    1≤p.rows.length := by
  apply row_required p 2 (7*q) (by decide)
  rw [count]
  omega

theorem exact_variables (p : BinaryILP.Instance) (count : models p=21) : 5≤p.n := by
  by_cases enough : 5≤p.n
  · exact enough
  have capacity := CountCubes.count_le (truth p)
  rw [← models,count] at capacity
  have small : 2^p.n≤(2 : Nat)^4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem strict_variables (p : BinaryILP.Instance) (q : Nat) (strict : 1<q)
    (count : models p=21*q) : 6≤p.n := by
  by_cases enough : 6≤p.n
  · exact enough
  have capacity := CountCubes.count_le (truth p)
  rw [← models,count] at capacity
  have small : 2^p.n≤(2 : Nat)^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem strict_lower (p : BinaryILP.Instance) (q : Nat) (strict : 1<q)
    (count : models p=21*q) : 7≤BinaryILP.payload p := by
  have n := strict_variables p q strict count
  have m := rows_required p q count
  have a : 1≤p.coefficientBits := p.coefficientPositive
  have b : 1≤p.rhsBits := p.rhsPositive
  have matrix := Nat.mul_le_mul (Nat.mul_le_mul n m) a
  have rhs := Nat.mul_le_mul m b
  change 6≤p.n*p.rows.length*p.coefficientBits at matrix
  change 1≤p.rows.length*p.rhsBits at rhs
  exact Nat.add_le_add matrix rhs

theorem strict_attained : models (negativeOR 6)=21*3 ∧ BinaryILP.payload (negativeOR 6)=7 := by
  exact ⟨negative_count 6,(negative_parameters 6).2.2.2.2.2⟩

theorem unit_five_census : ∀ cutoff : Fin 5,
    cumulative (List.replicate 5 1) cutoff.val≠21 := by decide

theorem small_unit_count (n : Nat) (minVars : 5≤n) (maxVars : n≤14) (limit : Int)
    (low : 0≤limit) (high : limit<(n : Int)) : cumulative (List.replicate n 1) limit≠21 := by
  by_cases base : n=5
  · subst n
    let cutoff : Fin 5 := ⟨limit.toNat,by omega⟩
    have cast : (cutoff.val : Int)=limit := Int.toNat_of_nonneg low
    simpa only [cast] using unit_five_census cutoff
  intro count
  by_cases tiny : limit≤1
  · have bound := limit_mono (List.replicate n (1 : Int)) tiny
    rw [count,units_one] at bound
    omega
  · have starting : cumulative (List.replicate 6 1) 2=22 := by decide
    have middle := units_mono (show 6≤n by omega) 2
    have last := limit_mono (List.replicate n (1 : Int)) (show 2≤limit by omega)
    rw [starting] at middle
    rw [count] at last
    omega

theorem two_bit_census : ∀ (n : Fin 8) (twos : Fin 8) (cutoff : Fin 15),
    5≤n.val → twos.val≤n.val →
      cumulative (List.replicate (n.val-twos.val) 1 ++ List.replicate twos.val 2) cutoff.val≠21 := by decide

theorem cutoff_range (weights : List Int) (limit : Int) (width : 5≤weights.length)
    (normalized : ∀ z∈weights,0≤z) (count : cumulative weights limit=21) :
    0≤limit ∧ limit<weights.sum := by
  constructor
  · by_cases good : 0≤limit
    · exact good
    · have empty := below_zero weights limit normalized (by omega)
      omega
  · by_cases good : limit<weights.sum
    · exact good
    · have full := above_sum weights limit normalized (by omega)
      have enough : (2 : Nat)^5≤2^weights.length := Nat.pow_le_pow_right (by decide) width
      omega

theorem no_zero (p : BinaryILP.Instance) (r : BinaryILP.Row p.n) (only : p.rows=[r])
    (count : models p=21) (i : Fin p.n) : r.coefficient i≠0 := by
  intro zero
  have member : 0∈coefficients r := List.mem_map.mpr ⟨i,List.mem_finRange _,zero⟩
  have even := zero_even (coefficients r) r.rhs member
  rw [← single_row p r only,count] at even
  contradiction

theorem unit_excluded (p : BinaryILP.Instance) (count : models p=21) (one : p.rows.length=1)
    (field : p.coefficientBits=1) (few : p.n≤14) : False := by
  obtain ⟨row,only⟩ := List.length_eq_one_iff.mp one
  have rowIn : row∈p.rows := by simp [only]
  have becomesOne : ∀ i,RowNormalization.weight (row.coefficient i)=1 := by
    intro i
    have fit := p.coefficientsFit row rowIn i
    rw [field] at fit
    change (-1 : Int)≤row.coefficient i ∧ row.coefficient i<1 at fit
    have nz := no_zero p row only count i
    have value : row.coefficient i= -1 := by omega
    rw [value]
    decide
  let limit := row.rhs+negativeShift (coefficients row)
  have same : magnitudes (coefficients row)=List.replicate p.n 1 := by
    simp [magnitudes,coefficients,List.map_map,Function.comp_def,becomesOne,List.map_const']
  have counted : cumulative (List.replicate p.n 1) limit=21 := by
    rw [← same,← normalized,← single_row p row only,count]
  have bounds := cutoff_range (List.replicate p.n (1 : Int)) limit
    (by simpa using exact_variables p count) (by intro z mem; simp_all) counted
  have top : limit<(p.n : Int) := by simpa using bounds.2
  exact small_unit_count p.n (exact_variables p count) few limit bounds.1 top counted

theorem two_excluded (p : BinaryILP.Instance) (count : models p=21) (one : p.rows.length=1)
    (field : p.coefficientBits=2) (few : p.n≤7) : False := by
  obtain ⟨row,only⟩ := List.length_eq_one_iff.mp one
  have rowIn : row∈p.rows := by simp [only]
  have small : ∀ z∈magnitudes (coefficients row),z=1 ∨ z=2 := by
    intro z member
    obtain ⟨weight,seen,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    have fitted := p.coefficientsFit row rowIn i
    rw [field] at fitted
    change (-2 : Int)≤row.coefficient i ∧ row.coefficient i<2 at fitted
    have nz := no_zero p row only count i
    unfold RowNormalization.weight
    split <;> omega
  obtain ⟨ones,twos,ordered⟩ := binary_blocks (magnitudes (coefficients row)) small
  have size : p.n=ones+twos := by
    simpa [magnitudes,coefficients] using ordered.length_eq
  let entries := List.replicate ones (1 : Int) ++ List.replicate twos (2 : Int)
  let limit := row.rhs+negativeShift (coefficients row)
  have counted : cumulative entries limit=21 := by
    rw [← perm_count ordered limit,← normalized,← single_row p row only,count]
  have nonnegative : ∀ z∈entries,0≤z := by
    intro z member
    have there := ordered.mem_iff.mpr member
    rcases small z there with rfl | rfl <;> decide
  have many := exact_variables p count
  have bounds := cutoff_range entries limit (by simpa [entries,← size] using many) nonnegative counted
  have total : entries.sum=(ones : Int)+2*twos := by simp [entries,Int.mul_comm]
  have below : limit<15 := by rw [total] at bounds; omega
  let c : Fin 15 := ⟨limit.toNat,by omega⟩
  have cast : (c.val : Int)=limit := Int.toNat_of_nonneg bounds.1
  have fits : twos≤p.n := by omega
  have excluded := two_bit_census ⟨p.n,by omega⟩ ⟨twos,by omega⟩ c many fits
  have part : p.n-twos=ones := by omega
  exact excluded (by simpa only [part,cast] using counted)

/-- Once the count spectrum excludes the two narrow row formats, the
    dense-format arithmetic bounds every one-row exact encoding. -/
theorem one_row_floor (p : BinaryILP.Instance) (count : models p=21) (one : p.rows.length=1)
    (unit : p.coefficientBits=1 → p.n≤14 → False)
    (two : p.coefficientBits=2 → p.n≤7 → False) :
    16≤BinaryILP.payload p := by
  have variables := exact_variables p count
  have positive := p.coefficientPositive
  have rhs := p.rhsPositive
  unfold BinaryILP.payload
  rw [one,Nat.mul_one,Nat.one_mul]
  by_cases a : p.coefficientBits≤2
  · have small : p.coefficientBits=1 ∨ p.coefficientBits=2 := by omega
    rcases small with h | h
    · rw [h,Nat.mul_one]
      have many : 15≤p.n := by
        by_cases few : p.n≤14
        · exact (unit h few).elim
        · omega
      omega
    · rw [h]
      have many : 8≤p.n := by
        by_cases few : p.n≤7
        · exact (two h few).elim
        · omega
      omega
  · have matrix : 5*3≤p.n*p.coefficientBits := Nat.mul_le_mul variables (by omega)
    omega

theorem exact_one_row_lower (p : BinaryILP.Instance) (count : models p=21) (one : p.rows.length=1) :
    16≤BinaryILP.payload p :=
  one_row_floor p count one (unit_excluded p count one) (two_excluded p count one)

theorem exact_lower (p : BinaryILP.Instance) (count : models p=21) : 12≤BinaryILP.payload p := by
  by_cases one : p.rows.length=1
  · have larger := exact_one_row_lower p count one
    omega
  · have atLeastOne := rows_required p 1 (by simpa using count)
    have n := exact_variables p count
    have m : 2≤p.rows.length := by omega
    have a : 1≤p.coefficientBits := p.coefficientPositive
    have b : 1≤p.rhsBits := p.rhsPositive
    have matrix : 10≤p.n*p.rows.length*p.coefficientBits := Nat.mul_le_mul (Nat.mul_le_mul n m) a
    have rhs : 2≤p.rows.length*p.rhsBits := Nat.mul_le_mul m b
    exact Nat.add_le_add matrix rhs

def exactProduct : BinaryILP.Instance := BinaryILP.pack 5
  [⟨fun i => if i.val<2 then -1 else 0,-1⟩,⟨fun i => if 2≤i.val then -1 else 0,-1⟩]

def exactOneRow : BinaryILP.Instance := BinaryILP.pack 5
  [⟨fun i => match i.val with | 0 | 1 => -4 | 2 => 1 | 3 => 2 | _ => 3,0⟩]

theorem exact_attained : models exactProduct=21 ∧ BinaryILP.payload exactProduct=12 := by decide

theorem exact_one_row_attained : models exactOneRow=21 ∧ exactOneRow.rows.length=1 ∧
    BinaryILP.payload exactOneRow=16 := by
  refine ⟨by decide,rfl,?_⟩
  have coefficients : BinaryILP.coefficientData exactOneRow.n exactOneRow.rows=[-4,-4,1,2,3] := rfl
  have rhs : BinaryILP.rhsData exactOneRow.rows=[0] := rfl
  change 5*1*SignedWidths.fieldWidth (BinaryILP.coefficientData exactOneRow.n exactOneRow.rows)+
    1*SignedWidths.fieldWidth (BinaryILP.rhsData exactOneRow.rows)=16
  rw [coefficients,rhs,SignedWidths.field_singleton,SignedWidths.zero_width]
  let entries : List Int := [-4,-4,1,2,3]
  have upper : SignedWidths.fieldWidth entries≤3 := by
    apply SignedWidths.field_minimum _ _ (by decide)
    intro z member
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  have lower : 3≤SignedWidths.fieldWidth entries := by
    apply Nat.le_of_not_gt
    intro narrow
    have fitted := SignedWidths.field_fits entries (-4) (by simp [entries])
    have impossible := SignedWidths.fits_mono (-4) _ 2 (by omega) fitted
    exact (show ¬SignedWidths.fits (-4) 2 by decide) impossible
  have field : SignedWidths.fieldWidth ([-4,-4,1,2,3] : List Int)=3 := Nat.le_antisymm upper lower
  simp [field]

end NPFormal.Count21Payload
