import NPFormal.SubsetPolaritySelection
import NPFormal.ORFamily
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.ILPCountBounds

theorem source_nonempty (n : Nat) (positive : 0<n) : ∃ w : Fin n → Bool, ORFamily.source n w=true := by
  refine ⟨fun _ => true,?_⟩
  apply (FiniteRegions.any_positive (List.finRange n) (fun _ => true)).mpr
  change 0<VertexSubsets.card (fun _ : Fin n => true)
  rw [FiniteSelections.all_card]
  exact positive

theorem decision_equivalent (n : Nat) (positive : 0<n) :
    (∃ w : Fin n → Bool, ORFamily.source n w=true) ↔
      (∃ w : Fin 0 → Bool, BinaryILP.accepts BinaryILP.trueInstance w) := by
  constructor
  · intro _
    exact ⟨BinaryILP.emptyWord,BinaryILP.true_accepts _⟩
  · intro _
    exact source_nonempty n positive

theorem odd_factor_power (b q N : Nat) (odd : b%2=1) (models : b*q=2^N) : b=1 := by
  induction N generalizing q with
  | zero =>
    simp only [Nat.pow_zero] at models
    exact Nat.eq_one_of_mul_eq_one_right models
  | succ N ih =>
    have parity : q%2=0 := by
      have equal := congrArg (fun z : Nat => z%2) models
      simpa only [Nat.mul_mod,odd,Nat.one_mul,Nat.pow_succ,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,Nat.mod_mod] using equal
    have split : q=q/2*2 := by omega
    have reduced : b*(q/2)=2^N := by
      rw [split,← Nat.mul_assoc,Nat.pow_succ] at models
      omega
    exact ih (q/2) reduced

theorem mersenne_odd (k : Nat) (positive : 0<k) : (2^k-1)%2=1 := by
  have even : 2^k%2=0 := by
    cases k with
    | zero => omega
    | succ j => simp [Nat.pow_succ,Nat.mul_mod]
  have power := Nat.two_pow_pos k
  omega

theorem mersenne_not_power (k q N : Nat) (large : 2≤k) : (2^k-1)*q≠2^N := by
  intro models
  have odd := mersenne_odd k (by omega)
  have one := odd_factor_power (2^k-1) q N odd models
  have power : 4≤2^k := Nat.pow_le_pow_right (by decide : 1≤2) large
  omega

theorem positive_capacity (k N q : Nat) (large : 2≤k) (positive : 0<q)
    (capacity : (2^k-1)*q≤2^N) : k≤N := by
  apply Nat.le_of_not_gt
  intro small
  have cap : 2^N≤2^(k-1) := Nat.pow_le_pow_right (by decide : 1≤2) (by omega)
  have enough : 2≤2^(k-1) := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 1≤k-1)
  have doubled : 2^k=2^(k-1)*2 := by
    have exponent : k=k-1+1 := by omega
    exact (congrArg (fun j : Nat => 2^j) exponent).trans (Nat.pow_succ 2 (k-1))
  have lower := Nat.mul_le_mul_left (2^k-1) (show 1≤q by omega)
  omega

theorem strict_capacity (k N q : Nat) (large : 2≤k) (strict : 1<q)
    (capacity : (2^k-1)*q≤2^N) : k+1≤N := by
  apply Nat.le_of_not_gt
  intro small
  have cap : 2^N≤2^k := Nat.pow_le_pow_right (by decide : 1≤2) (by omega)
  have enough : 4≤2^k := Nat.pow_le_pow_right (by decide : 1≤2) large
  have lower := Nat.mul_le_mul_left (2^k-1) (show 2≤q by omega)
  omega

def truth (p : BinaryILP.Instance) (w : Fin p.n → Bool) : Bool :=
  p.rows.all (fun r => decide (r.lhs w≤r.rhs))
def models (p : BinaryILP.Instance) : Nat := CountCubes.count (truth p)

def modelEnumeration (p : BinaryILP.Instance) : Enumeration (Solutions BinaryILP.problem p) :=
  FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (truth p)

theorem modelEnumeration_length (p : BinaryILP.Instance) : (modelEnumeration p).values.length=models p :=
  FiniteModels.filterEnumeration_length _ _

theorem row_required (p : BinaryILP.Instance) (k q : Nat) (large : 2≤k)
    (count : models p=(2^k-1)*q) : 1≤p.rows.length := by
  apply Nat.le_of_not_gt
  intro empty
  have none : p.rows=[] := List.length_eq_zero_iff.mp (by omega)
  have alltruth : truth p=(fun _ => true) := by
    funext w
    simp only [truth,none,List.all_nil]
  have full : models p=2^p.n := by
    rw [models,alltruth]
    change ((CanonicalColumns.columns p.n).values.filter (fun _ => true)).length=2^p.n
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    exact CanonicalColumns.columns_length p.n
  exact mersenne_not_power k q p.n large (count.symm.trans full)

theorem vector_lower (p : BinaryILP.Instance) (k q : Nat) (large : 2≤k) (positive : 0<q)
    (count : models p=(2^k-1)*q) :
    k≤p.n ∧ 1≤p.rows.length ∧ 1≤p.coefficientBits ∧ 1≤p.rhsBits ∧ k+1≤BinaryILP.payload p := by
  have capacity := CountCubes.count_le (truth p)
  rw [← models] at capacity
  rw [count] at capacity
  have N := positive_capacity k p.n q large positive capacity
  have M := row_required p k q large count
  have A := p.coefficientPositive
  have R := p.rhsPositive
  have rowsLower := Nat.mul_le_mul (show k≤p.n from N) M
  have matrixLower := Nat.mul_le_mul rowsLower (show 1≤p.coefficientBits by omega)
  have rhsLower := Nat.mul_le_mul M (show 1≤p.rhsBits by omega)
  simp only [Nat.mul_one,Nat.one_mul] at matrixLower rhsLower
  exact ⟨N,M,by omega,by omega,by unfold BinaryILP.payload;omega⟩


def negativeOR (n : Nat) : BinaryILP.Instance where
  n := n
  rows := [⟨fun _ => -1,-1⟩]
  coefficientBits := 1
  rhsBits := 1
  coefficientPositive := by decide
  rhsPositive := by decide
  coefficientsFit r member _ := by
    have equal : r=⟨fun _ => -1,-1⟩ := List.mem_singleton.mp member
    subst r
    change SignedWidths.fits (-1) 1
    decide
  rhsFit r member := by
    have equal : r=⟨fun _ => -1,-1⟩ := List.mem_singleton.mp member
    subst r
    change SignedWidths.fits (-1) 1
    decide

theorem negative_truth (n : Nat) (w : Fin n → Bool) :
    truth (negativeOR n) w=ORFamily.source n w := by
  change (decide (IntegerSums.dot (List.finRange n) (fun _ => -1) w≤ -1) && true)=ORFamily.source n w
  rw [Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have lhs := IntegerSums.dot_constant (List.finRange n) (-1) w
  rw [lhs]
  change (-1)*(((List.finRange n).filter w).length : Int)≤ -1 ↔ (List.finRange n).any w=true
  rw [FiniteRegions.any_positive]
  unfold FiniteRegions.card
  omega

theorem negative_count (n : Nat) : models (negativeOR n)=2^n-1 := by
  have equal : truth (negativeOR n)=ORFamily.source n := funext (negative_truth n)
  rw [models,equal]
  exact ORFamily.source_count n

theorem negative_parameters (n : Nat) : (negativeOR n).n=n ∧
    (negativeOR n).rows.length=1 ∧ BinaryILP.nonzeros (negativeOR n)=n ∧
    (negativeOR n).coefficientBits=1 ∧ (negativeOR n).rhsBits=1 ∧ BinaryILP.payload (negativeOR n)=n+1 := by
  simp [negativeOR,BinaryILP.nonzeros,BinaryILP.rowNonzeros,BinaryILP.payload]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]

theorem dense_optimal (k : Nat) (large : 2≤k) (p : BinaryILP.Instance) (q : Nat) (positive : 0<q)
    (count : models p=(2^k-1)*q) :
    (negativeOR k).n≤p.n ∧ (negativeOR k).rows.length≤p.rows.length ∧
    (negativeOR k).coefficientBits≤p.coefficientBits ∧ (negativeOR k).rhsBits≤p.rhsBits ∧
    BinaryILP.payload (negativeOR k)≤BinaryILP.payload p := by
  have lower := vector_lower p k q large positive count
  change k≤p.n ∧ 1≤p.rows.length ∧ 1≤p.coefficientBits ∧ 1≤p.rhsBits ∧
    BinaryILP.payload (negativeOR k)≤BinaryILP.payload p
  rw [(negative_parameters k).2.2.2.2.2]
  exact lower

theorem strict_vector_lower (p : BinaryILP.Instance) (k q : Nat) (large : 2≤k) (strict : 1<q)
    (count : models p=(2^k-1)*q) :
    k+1≤p.n ∧ 1≤p.rows.length ∧ 1≤p.coefficientBits ∧ 1≤p.rhsBits ∧ k+2≤BinaryILP.payload p := by
  have capacity := CountCubes.count_le (truth p)
  rw [← models,count] at capacity
  have N := strict_capacity k p.n q large strict capacity
  have M := row_required p k q large count
  have A := p.coefficientPositive
  have R := p.rhsPositive
  have rowsLower := Nat.mul_le_mul N M
  have matrixLower := Nat.mul_le_mul rowsLower (show 1≤p.coefficientBits by omega)
  have rhsLower := Nat.mul_le_mul M (show 1≤p.rhsBits by omega)
  simp only [Nat.mul_one,Nat.one_mul] at matrixLower rhsLower
  exact ⟨N,M,by omega,by omega,by unfold BinaryILP.payload;omega⟩


def strictOR (n : Nat) : BinaryILP.Instance where
  n := n+1
  rows := [⟨Fin.lastCases 0 (fun _ => -1),-1⟩]
  coefficientBits := 1
  rhsBits := 1
  coefficientPositive := by decide
  rhsPositive := by decide
  coefficientsFit r member i := by
    have equal : r=⟨Fin.lastCases 0 (fun _ => -1),-1⟩ := List.mem_singleton.mp member
    subst r
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change SignedWidths.fits (Fin.lastCases (0 : Int) (fun _ : Fin n => -1) (Fin.last n)) 1
      simpa only [Fin.lastCases_last] using (show SignedWidths.fits (0 : Int) 1 by decide)
    · change SignedWidths.fits (Fin.lastCases (0 : Int) (fun _ : Fin n => -1) j.castSucc) 1
      simpa only [Fin.lastCases_castSucc] using (show SignedWidths.fits (-1 : Int) 1 by decide)
  rhsFit r member := by
    have equal : r=⟨Fin.lastCases 0 (fun _ => -1),-1⟩ := List.mem_singleton.mp member
    subst r
    change SignedWidths.fits (-1) 1
    decide

theorem strict_truth (n : Nat) (b : Bool) (w : Fin n → Bool) :
    truth (strictOR n) (Fin.lastCases b w)=truth (negativeOR n) w := by
  change (decide (IntegerSums.dot (List.finRange (n+1))
    (Fin.lastCases 0 (fun _ => -1)) (Fin.lastCases b w)≤ -1) && true)=
      (decide (IntegerSums.dot (List.finRange n) (fun _ => -1) w≤ -1) && true)
  have lhs : IntegerSums.dot (List.finRange (n+1))
      (Fin.lastCases 0 (fun _ => -1)) (Fin.lastCases b w)=
      IntegerSums.dot (List.finRange n) (fun _ => -1) w := by
    simp [IntegerSums.dot,IntegerSums.total,List.finRange_succ_last,List.map_append,List.map_map,Function.comp_def]
  rw [lhs]

theorem strict_count (n : Nat) : models (strictOR n)=(2^n-1)*2 := by
  apply (CountCubes.count_split (n:=n) (truth (strictOR n))).trans
  have first : (fun w : Fin n → Bool => truth (strictOR n) (Fin.lastCases false w))=
      truth (negativeOR n) := funext (strict_truth n false)
  have last : (fun w : Fin n → Bool => truth (strictOR n) (Fin.lastCases true w))=
      truth (negativeOR n) := funext (strict_truth n true)
  rw [first,last]
  change models (negativeOR n)+models (negativeOR n)=_
  rw [negative_count]
  omega

theorem strict_parameters (n : Nat) : (strictOR n).n=n+1 ∧
    (strictOR n).rows.length=1 ∧ BinaryILP.nonzeros (strictOR n)=n ∧
    (strictOR n).coefficientBits=1 ∧ (strictOR n).rhsBits=1 ∧ BinaryILP.payload (strictOR n)=n+2 := by
  simp [strictOR,BinaryILP.nonzeros,BinaryILP.rowNonzeros,BinaryILP.payload,
    List.finRange_succ_last,List.filter_map,Function.comp_def]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]

theorem strict_dense_optimal (k : Nat) (large : 2≤k) (p : BinaryILP.Instance) (q : Nat) (strict : 1<q)
    (count : models p=(2^k-1)*q) :
    (strictOR k).n≤p.n ∧ (strictOR k).rows.length≤p.rows.length ∧
    (strictOR k).coefficientBits≤p.coefficientBits ∧ (strictOR k).rhsBits≤p.rhsBits ∧
    BinaryILP.payload (strictOR k)≤BinaryILP.payload p := by
  have lower := strict_vector_lower p k q large strict count
  change k+1≤p.n ∧ 1≤p.rows.length ∧ 1≤p.coefficientBits ∧ 1≤p.rhsBits ∧
    BinaryILP.payload (strictOR k)≤BinaryILP.payload p
  rw [(strict_parameters k).2.2.2.2.2]
  exact lower


def exactWitnesses (n : Nat) : WitnessEquiv {w // ORFamily.source n w=true}
    (Solutions BinaryILP.problem (negativeOR n)) where
  encode w := ⟨w.val,(negative_truth n w.val).trans w.property⟩
  decode w := ⟨w.val,(negative_truth n w.val).symm.trans w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem rebuild (n : Nat) (w : Fin (n+1) → Bool) :
    Fin.lastCases (w (Fin.last n)) (fun i : Fin n => w i.castSucc)=w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def strictWitnesses (n : Nat) : WitnessEquiv
    (Solutions BinaryILP.problem (negativeOR n) × Bool)
    (Solutions BinaryILP.problem (strictOR n)) where
  encode p := ⟨(Fin.lastCases (n:=n) (motive:=fun _ => Bool) p.2 p.1.val : Fin (n+1) → Bool),by
    change truth (strictOR n) (Fin.lastCases (n:=n) (motive:=fun _ => Bool) p.2 p.1.val)=true
    exact (strict_truth n p.2 p.1.val).trans p.1.property⟩
  decode w := (⟨fun i : Fin n => w.val i.castSucc,by
    change truth (negativeOR n) (fun i : Fin n => w.val i.castSucc)=true
    exact (strict_truth n (w.val (Fin.last n)) (fun i : Fin n => w.val i.castSucc)).symm.trans
      ((congrArg (truth (strictOR n)) (rebuild n w.val)).trans w.property)⟩,
    w.val (Fin.last n))
  decode_encode p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Fin.lastCases_castSucc (n:=n) (motive:=fun _ => Bool) (last:=p.2) (cast:=p.1.val) i
    · exact Fin.lastCases_last (n:=n) (motive:=fun _ => Bool) (last:=p.2) (cast:=p.1.val)
  encode_decode w := by
    apply Subtype.ext
    change Fin.lastCases (n:=n) (motive:=fun _ => Bool) (w.val (Fin.last n))
      (fun i : Fin n => w.val i.castSucc)=w.val
    exact rebuild n w.val


end NPFormal.ILPCountBounds
