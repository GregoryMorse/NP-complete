import Init.Omega
import Init.Data.Nat.Sqrt.Lemmas

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AnchorCapacity

def triangular : Nat → Nat
  | 0 => 0
  | d+1 => triangular d+(d+1)

theorem triangular_mono {a b : Nat} (h : a≤b) : triangular a≤triangular b := by
  induction b with
  | zero =>
    have equality : a=0 := by omega
    simp [equality]
  | succ b ih =>
    by_cases lower : a≤b
    · have prior := ih lower
      simp only [triangular]
      omega
    · have equality : a=b+1 := by omega
      simp [equality]

theorem doubled_triangle (d : Nat) : 2*triangular d=d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [triangular,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at ih ⊢
    omega

theorem self_lower (d : Nat) : d≤triangular d := by
  cases d with
  | zero => exact Nat.le_refl 0
  | succ d => simp only [triangular]; omega

def firstAtLeast (target : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if target≤triangular d then firstAtLeast target d else d+1

theorem firstAtLeast_spec (target cap : Nat) (enough : target≤triangular cap) :
    target≤triangular (firstAtLeast target cap) ∧
      ∀ lower<firstAtLeast target cap, triangular lower<target := by
  induction cap with
  | zero =>
    simpa [firstAtLeast] using enough
  | succ cap ih =>
    by_cases earlier : target≤triangular cap
    · simpa [firstAtLeast,earlier] using ih earlier
    · simp only [firstAtLeast,earlier,ite_false]
      exact ⟨enough,fun lower small =>
        Nat.lt_of_le_of_lt (triangular_mono (by omega)) (Nat.lt_of_not_ge earlier)⟩

def inverseTriangle (target : Nat) : Nat := firstAtLeast target target

theorem inverseTriangle_spec (target : Nat) :
    target≤triangular (inverseTriangle target) ∧
      ∀ lower<inverseTriangle target, triangular lower<target :=
  firstAtLeast_spec target target (self_lower target)

theorem inverseTriangle_le (target cap : Nat) : inverseTriangle target≤cap ↔ target≤triangular cap := by
  obtain ⟨enough,minimal⟩ := inverseTriangle_spec target
  exact ⟨fun h => Nat.le_trans enough (triangular_mono h),
    fun h => Nat.le_of_not_gt (fun lower => (Nat.not_lt_of_ge h) (minimal cap lower))⟩

theorem triangular_strict {a b : Nat} (h : a<b) : triangular a<triangular b := by
  cases b with
  | zero => omega
  | succ b =>
    have earlier := triangular_mono (show a≤b by omega)
    simp only [triangular]
    omega

theorem odd_square (d : Nat) : (2*d+1)*(2*d+1)=8*triangular d+1 := by
  have shift (x : Nat) : (x+2)*(x+2)=x*x+4*x+4 := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm x 2]
    omega
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 2*(d+1)+1=2*d+1+2 by omega,shift,ih]
    simp only [triangular]
    omega

def squareRootInverse (target : Nat) : Nat :=
  let floor := (Nat.sqrt (8*target+1)-1)/2
  if triangular floor<target then floor+1 else floor

theorem squareRootInverse_eq (target : Nat) : squareRootInverse target=inverseTriangle target := by
  let root := Nat.sqrt (8*target+1)
  let floor := (root-1)/2
  have lower : root*root≤8*target+1 := Nat.sqrt_le _
  have upper : 8*target+1<(root+1)*(root+1) := Nat.lt_succ_sqrt _
  have positive : 0<root := by
    by_cases h : root=0
    · rw [h] at upper
      omega
    · omega
  have below : (2*floor+1)*(2*floor+1)≤root*root :=
    Nat.mul_self_le_mul_self (by change 2*((root-1)/2)+1≤root; omega)
  have above : (root+1)*(root+1)≤(2*(floor+1)+1)*(2*(floor+1)+1) :=
    Nat.mul_self_le_mul_self (by change root+1≤2*((root-1)/2+1)+1; omega)
  rw [odd_square] at below above
  have lowerFloor : triangular floor≤target := by omega
  have upperFloor : target<triangular (floor+1) := by omega
  change (if triangular floor<target then floor+1 else floor)=inverseTriangle target
  by_cases h : triangular floor<target
  · rw [ite_eq_left h]
    have tooSmall : ¬inverseTriangle target≤floor :=
      fun before => Nat.not_lt_of_ge ((inverseTriangle_le _ _).mp before) h
    have enough := (inverseTriangle_le target (floor+1)).mpr (Nat.le_of_lt upperFloor)
    omega
  · rw [ite_eq_right h]
    have atFloor : target=triangular floor := by omega
    have enough := (inverseTriangle_le target floor).mpr (Nat.le_of_eq atFloor)
    apply Nat.le_antisymm ?_ enough
    apply Nat.le_of_not_gt
    intro before
    have smaller : triangular (inverseTriangle target)<triangular floor := triangular_strict before
    have fits := (inverseTriangle_spec target).1
    omega

def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | d+1 => ((List.range (d+1)).map fun i => (0,i+3)) ++ (pairs d).map (fun p => (p.1+1,p.2+1))

theorem pairs_length (d : Nat) : (pairs d).length=triangular d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pairs,triangular,ih,Nat.add_comm]

theorem later_pairs (d h : Nat) :
    ((pairs d).filter (fun pair => decide (h≤pair.1))).length=triangular (d-h) := by
  induction d generalizing h with
  | zero => simp [pairs,triangular]
  | succ d ih =>
    cases h with
    | zero =>
      have all : ((pairs (d+1)).filter (fun pair => decide (0≤pair.1)))=pairs (d+1) :=
        List.filter_eq_self.mpr (by simp)
      rw [all,Nat.sub_zero,pairs_length]
    | succ h =>
      have empty : ((List.range (d+1)).filter (fun _ => decide (h+1≤0)))=[] :=
        List.filter_eq_nil_iff.mpr (by simp)
      have shifted : (fun p : Nat × Nat => decide (h+1≤p.1+1)) =
          (fun p => decide (h≤p.1)) := by
        funext p
        simp
      simp only [pairs,List.filter_append,List.filter_map,Function.comp_def,
        empty,shifted,List.map_nil,List.nil_append,List.length_map,Nat.succ_sub_succ_eq_sub]
      exact ih h

/-- There are `d` possible starting indices. A cut at `h` reserves the
    later starts for tables. The two triangular capacities count pairs. -/
def Feasible (variables tables d : Nat) : Prop :=
  ∃ h, h≤d ∧ variables≤triangular d-triangular (d-h) ∧ tables≤triangular (d-h)

theorem feasible_iff (variables tables d : Nat) :
    Feasible variables tables d ↔ variables+triangular (inverseTriangle tables)≤triangular d := by
  constructor
  · rintro ⟨h,bounded,var,tab⟩
    have allocated := (inverseTriangle_le tables (d-h)).mpr tab
    have capacity := triangular_mono allocated
    have order := triangular_mono (Nat.sub_le d h)
    omega
  · intro enough
    let r := inverseTriangle tables
    change variables+triangular r≤triangular d at enough
    have table := (inverseTriangle_spec tables).1
    change tables≤triangular r at table
    have fits : r≤d := by
      apply (inverseTriangle_le tables d).mpr
      omega
    have cut : d-(d-r)=r := by omega
    refine ⟨d-r,Nat.sub_le d r,?_,?_⟩
    · rw [cut]
      omega
    · rw [cut]
      exact table

def minStarts (variables tables : Nat) : Nat :=
  inverseTriangle (variables+triangular (inverseTriangle tables))

theorem minimum (variables tables d : Nat) :
    Feasible variables tables d ↔ minStarts variables tables≤d :=
  (feasible_iff variables tables d).trans (inverseTriangle_le _ _).symm

theorem attained (variables tables : Nat) : Feasible variables tables (minStarts variables tables) :=
  (minimum variables tables _).mpr (Nat.le_refl _)


end NPFormal.AnchorCapacity
