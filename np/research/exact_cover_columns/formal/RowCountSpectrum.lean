import NPFormal.ILPCountBounds
import NPFormal.Numeric.BooleanBranches
import NPFormal.RowNormalization
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RowCountSpectrum
open IntegerSums

/-- The cumulative subset-sum count for a single list of signed weights. -/
def cumulative : List Int → Int → Nat
  | [],limit => if 0≤limit then 1 else 0
  | weight::rest,limit => cumulative rest limit+cumulative rest (limit-weight)

def coefficients {n : Nat} (row : BinaryILP.Row n) : List Int :=
  (List.finRange n).map row.coefficient

theorem dot_head {n : Nat} (a : Fin (n+1) → Int) (b : Bool) (w : Fin n → Bool) :
    dot (List.finRange (n+1)) a (Fin.cases b w)=a 0*bit b+
      dot (List.finRange n) (fun i => a i.succ) w := by
  simp [dot,total,List.finRange_succ,List.map_map,Function.comp_def]

theorem cube_count {n : Nat} (a : Fin n → Int) (limit : Int) :
    CountCubes.count (fun w => decide (dot (List.finRange n) a w≤limit))=
      cumulative ((List.finRange n).map a) limit := by
  induction n generalizing limit with
  | zero =>
    by_cases nonneg : 0≤limit <;>
      simp [CountCubes.count,CanonicalColumns.columns,dot,total,cumulative,nonneg]
  | succ n ih =>
    rw [BooleanBranches.count_head]
    have off : (fun w : Fin n → Bool => decide (dot (List.finRange (n+1)) a (Fin.cases false w)≤limit))=
        (fun w => decide (dot (List.finRange n) (fun i => a i.succ) w≤limit)) := by
      funext w
      rw [dot_head]
      simp [bit]
    have on : (fun w : Fin n → Bool => decide (dot (List.finRange (n+1)) a (Fin.cases true w)≤limit))=
        (fun w => decide (dot (List.finRange n) (fun i => a i.succ) w≤limit-a 0)) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,dot_head,bit,ite_true,Int.mul_one]
      omega
    rw [off,on,ih _ limit,ih _ (limit-a 0)]
    simp only [List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,cumulative]

theorem single_row (p : BinaryILP.Instance) (row : BinaryILP.Row p.n) (single : p.rows=[row]) :
    ILPCountBounds.models p=cumulative (coefficients row) row.rhs := by
  have truth : ILPCountBounds.truth p=
      (fun w => decide (dot (List.finRange p.n) row.coefficient w≤row.rhs)) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [ILPCountBounds.truth,single,List.all_cons,List.all_nil,Bool.and_true,
      decide_eq_true_eq,BinaryILP.Row.lhs]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  rw [ILPCountBounds.models,truth]
  exact cube_count row.coefficient row.rhs

theorem perm_count {a b : List Int} (p : a.Perm b) (limit : Int) :
    cumulative a limit=cumulative b limit := by
  induction p generalizing limit with
  | nil => rfl
  | cons x p ih => simp only [cumulative,ih]
  | swap x y rest =>
    simp only [cumulative]
    rw [show limit-y-x=limit-x-y by omega]
    omega
  | trans p q hp hq => exact (hp limit).trans (hq limit)

theorem zero_even (xs : List Int) (limit : Int) (zero : 0∈xs) : cumulative xs limit%2=0 := by
  induction xs generalizing limit with
  | nil => simp at zero
  | cons a rest ih =>
    rcases List.mem_cons.mp zero with atHead | inRest
    · subst a
      simp only [cumulative,Int.sub_zero]
      omega
    · have first := ih limit inRest
      have second := ih (limit-a) inRest
      rw [cumulative,Nat.add_mod,first,second]

def magnitudes (xs : List Int) : List Int := xs.map RowNormalization.weight

def negativeShift (xs : List Int) : Int := (xs.map RowNormalization.negative).sum

theorem normalized (xs : List Int) (limit : Int) :
    cumulative xs limit=cumulative (magnitudes xs) (limit+negativeShift xs) := by
  induction xs generalizing limit with
  | nil => simp [magnitudes,negativeShift]
  | cons a rest ih =>
    rw [cumulative,ih limit,ih (limit-a)]
    have weights : magnitudes (a::rest)=RowNormalization.weight a :: magnitudes rest := rfl
    have bias : negativeShift (a::rest)=RowNormalization.negative a+negativeShift rest := rfl
    rw [weights,bias,cumulative]
    by_cases h : a<0
    · simp only [RowNormalization.weight,RowNormalization.negative,ite_eq_left h]
      rw [show limit+(-a+negativeShift rest)=limit-a+negativeShift rest by omega,
        show limit-a+negativeShift rest-(-a)=limit+negativeShift rest by omega]
      exact Nat.add_comm _ _
    · simp only [RowNormalization.weight,RowNormalization.negative,ite_eq_right h,Int.zero_add]
      rw [show limit+negativeShift rest-a=limit-a+negativeShift rest by omega]

theorem below_zero (xs : List Int) (limit : Int) (weights : ∀ z∈xs,0≤z) (low : limit<0) :
    cumulative xs limit=0 := by
  induction xs generalizing limit with
  | nil => simp [cumulative,Int.not_le.mpr low]
  | cons a rest ih =>
    have nonnegative := weights a (by simp)
    have each : ∀ z∈rest,0≤z := fun z member => weights z (by simp [member])
    rw [cumulative,ih limit each low,ih (limit-a) each (by omega)]

theorem above_sum (xs : List Int) (limit : Int) (weights : ∀ z∈xs,0≤z) (high : xs.sum≤limit) :
    cumulative xs limit=2^xs.length := by
  induction xs generalizing limit with
  | nil =>
    have nonnegative : 0≤limit := high
    simp [cumulative,nonnegative]
  | cons a rest ih =>
    have nonnegative := weights a (by simp)
    have each : ∀ z∈rest,0≤z := fun z member => weights z (by simp [member])
    rw [List.sum_cons] at high
    rw [cumulative,ih limit each (by omega),ih (limit-a) each (by omega)]
    simp [Nat.pow_succ,Nat.mul_two]

theorem limit_mono (xs : List Int) {lo hi : Int} (h : lo≤hi) :
    cumulative xs lo≤cumulative xs hi := by
  induction xs generalizing lo hi with
  | nil =>
    by_cases nonnegative : 0≤lo
    · simp [cumulative,nonnegative,show 0≤hi by omega]
    · simp [cumulative,nonnegative]
  | cons a rest ih =>
    exact Nat.add_le_add (ih h) (ih (by omega : lo-a≤hi-a))

theorem units_mono {m n : Nat} (h : m≤n) (limit : Int) :
    cumulative (List.replicate m 1) limit≤cumulative (List.replicate n 1) limit := by
  induction n with
  | zero =>
    have empty : m=0 := by omega
    exact empty ▸ Nat.le_refl _
  | succ n ih =>
    by_cases equal : m=n+1
    · exact equal ▸ Nat.le_refl _
    · calc
        _ ≤ cumulative (List.replicate n 1) limit := ih (by omega)
        _ ≤ _ := by
          rw [List.replicate_succ,cumulative]
          exact Nat.le_add_right _ _

theorem units_zero (n : Nat) : cumulative (List.replicate n 1) 0=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have no := below_zero (List.replicate n (1 : Int)) (-1)
      (by intro z member; simp_all) (by decide)
    rw [List.replicate_succ,cumulative,ih,show (0 : Int)-1= -1 by decide,no]

theorem units_one (n : Nat) : cumulative (List.replicate n 1) 1=n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ,cumulative,ih,show (1 : Int)-1=0 by decide,units_zero]

theorem binary_blocks (xs : List Int) (weights : ∀ z∈xs,z=1 ∨ z=2) :
    ∃ ones twos : Nat, xs.Perm (List.replicate ones 1 ++ List.replicate twos 2) := by
  induction xs with
  | nil => exact ⟨0,0,List.Perm.nil⟩
  | cons a rest ih =>
    obtain ⟨ones,twos,perm⟩ := ih (fun z member => weights z (by simp [member]))
    rcases weights a (by simp) with rfl | rfl
    · exact ⟨ones+1,twos,by simpa [List.replicate_succ] using List.Perm.cons 1 perm⟩
    · have move : ((2 : Int) :: (List.replicate ones 1 ++ List.replicate twos 2)).Perm
          (List.replicate ones 1 ++ List.replicate (twos+1) 2) := by
        rw [List.replicate_succ]
        exact List.perm_middle.symm
      exact ⟨ones,twos+1,(List.Perm.cons 2 perm).trans move⟩

end NPFormal.RowCountSpectrum
