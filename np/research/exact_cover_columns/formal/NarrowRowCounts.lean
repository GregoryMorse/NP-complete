import RowCountSpectrum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NarrowRowCounts
open RowCountSpectrum

/-- Counts at cutoffs zero through three. The semantic contract restricts
    each weight to one or two, so each update shifts by one or two slots. -/
def prefixFour : List Int → Nat × Nat × Nat × Nat
  | [] => (1,1,1,1)
  | x::xs =>
    let (a,b,c,d) := prefixFour xs
    if x=1 then (a,b+a,c+b,d+c) else (a,b,c+a,d+b)

theorem prefix_four_counts (xs : List Int) (allowed : ∀ z∈xs,z=1 ∨ z=2) :
    prefixFour xs=(cumulative xs 0,cumulative xs 1,cumulative xs 2,cumulative xs 3) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have tail : ∀ z∈xs,z=1 ∨ z=2 := fun z member => allowed z (by simp [member])
    have nonneg : ∀ z∈xs,0≤z := by
      intro z member
      rcases tail z member with rfl | rfl <;> decide
    have minusOne := below_zero xs (-1) nonneg (by decide)
    have minusTwo := below_zero xs (-2) nonneg (by decide)
    rcases allowed x (by simp) with rfl | rfl
    · simp only [prefixFour,ih tail,eq_self,ite_true,cumulative,
        show (0 : Int)-1= -1 by decide,show (1 : Int)-1=0 by decide,
        show (2 : Int)-1=1 by decide,show (3 : Int)-1=2 by decide,minusOne,Nat.add_zero]
    · simp only [prefixFour,ih tail,show ¬(2 : Int)=1 by decide,ite_false,cumulative,
        show (0 : Int)-2= -2 by decide,show (1 : Int)-2= -1 by decide,
        show (2 : Int)-2=0 by decide,show (3 : Int)-2=1 by decide,minusOne,minusTwo,Nat.add_zero]

def lookup (counts : Nat × Nat × Nat × Nat) (cutoff : Fin 4) : Nat :=
  match cutoff.val with
  | 0 => counts.1
  | 1 => counts.2.1
  | 2 => counts.2.2.1
  | _ => counts.2.2.2

theorem lookup_correct (xs : List Int) (allowed : ∀ z∈xs,z=1 ∨ z=2) (cutoff : Fin 4) :
    lookup (prefixFour xs) cutoff=cumulative xs cutoff.val := by
  rw [prefix_four_counts xs allowed]
  have h := cutoff.isLt
  have cases : cutoff.val=0 ∨ cutoff.val=1 ∨ cutoff.val=2 ∨ cutoff.val=3 := by omega
  rcases cases with h | h | h | h <;> simp [lookup,h]

theorem copies_mono (weight : Int) {m n : Nat} (h : m≤n) (limit : Int) :
    cumulative (List.replicate m weight) limit≤cumulative (List.replicate n weight) limit := by
  induction n with
  | zero =>
    have empty : m=0 := by omega
    exact empty ▸ Nat.le_refl _
  | succ n ih =>
    by_cases equal : m=n+1
    · exact equal ▸ Nat.le_refl _
    · calc
        _ ≤ cumulative (List.replicate n weight) limit := ih (by omega)
        _ ≤ _ := by
          rw [List.replicate_succ,cumulative]
          exact Nat.le_add_right _ _

theorem replace_with_twos (xs : List Int) (greatest : ∀ z∈xs,z≤2) (limit : Int) :
    cumulative (List.replicate xs.length 2) limit≤cumulative xs limit := by
  induction xs generalizing limit with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have first := greatest x (by simp)
    have rest : ∀ z∈xs,z≤2 := fun z member => greatest z (by simp [member])
    have lower : limit-2≤limit-x := by omega
    simp only [List.length_cons,List.replicate_succ,cumulative]
    exact Nat.add_le_add (ih rest limit) (Nat.le_trans (ih rest (limit-2)) (limit_mono xs lower))

theorem small_cutoff (xs : List Int) (greatest : ∀ z∈xs,z≤2) (enough : 6≤xs.length)
    (cutoff : Int) (count : cumulative xs cutoff=21) : cutoff<4 := by
  apply Int.lt_of_not_ge
  intro high
  have six : cumulative (List.replicate 6 2) 4=22 := by decide
  have lower := Nat.le_trans (copies_mono 2 enough 4) (replace_with_twos xs greatest 4)
  have upper := limit_mono xs high
  omega

theorem block_weights (ones twos : Nat) :
    ∀ z∈List.replicate ones (1 : Int) ++ List.replicate twos 2,z=1 ∨ z=2 := by
  intro z member
  rcases List.mem_append.mp member with one | two
  · exact Or.inl (List.eq_of_mem_replicate one)
  · exact Or.inr (List.eq_of_mem_replicate two)

theorem sum_negative_twos (xs : List Int) (fits : ∀ z∈xs,-2≤z ∧ z<2) :
    2*((magnitudes xs).count 2 : Int)≤negativeShift xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have head := fits x (by simp)
    have tail := ih (fun z member => fits z (by simp [member]))
    have shift : negativeShift (x::xs)=RowNormalization.negative x+negativeShift xs := rfl
    have weights : magnitudes (x::xs)=RowNormalization.weight x::magnitudes xs := rfl
    rw [shift,weights]
    by_cases hx : x= -2
    · subst x
      rw [show RowNormalization.weight (-2)=2 by decide,List.count_cons_self,
        show RowNormalization.negative (-2)=2 by decide]
      omega
    · have w : RowNormalization.weight x≠2 := by
        unfold RowNormalization.weight
        split <;> omega
      have lower : 0≤RowNormalization.negative x := by
        unfold RowNormalization.negative
        split <;> omega
      rw [List.count_cons_of_ne w]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
/-- The narrow signed case needs only variables, the number of magnitude-two
    terms and four normalized cutoffs. Nonnegative ones maximize the RHS. -/
theorem two_bit_frontier_census : ∀ (n twos : Fin 20) (cutoff : Fin 4),
    8≤n.val → twos.val≤n.val →
    lookup (prefixFour (List.replicate (n.val-twos.val) 1 ++ List.replicate twos.val 2)) cutoff=21 →
    10≤n.val ∧ (cutoff.val : Int)-2*(twos.val : Int)≤ -5 := by decide

end NPFormal.NarrowRowCounts
