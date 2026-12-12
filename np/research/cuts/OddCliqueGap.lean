import Std
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OddCliqueGap

private theorem score (r t : Int) :
    t*(2*r+1-t) = r*(r+1)-(t-r)*(t-r-1) := by
  have twice : t*(2*r) = 2*(t*r) := by
    rw [← Int.mul_assoc,Int.mul_comm t 2,Int.mul_assoc]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_one,twice,Int.mul_comm r t]
  omega

private theorem gap (u : Int) (zero : u≠0) (one : u≠1) : 2≤u*(u-1) := by
  by_cases over : 2≤u
  · have lower : (2:Int)*1≤u*(u-1) :=
      Int.mul_le_mul_of_le_of_le_of_nonneg_of_nonneg over (by omega) (by decide) (by omega)
    exact lower
  · have lower : (1:Int)*2≤(-u)*(-(u-1)) :=
      Int.mul_le_mul_of_le_of_le_of_nonneg_of_nonneg (by omega) (by omega) (by decide) (by omega)
    rw [Int.neg_mul_neg] at lower
    exact lower

/-- In a clique of order 2r+1, the score t(2r+1-t) reaches one below
    the balanced maximum only at the two balanced side sizes. -/
theorem threshold (r t : Int) :
    r*(r+1)-1≤t*(2*r+1-t) ↔ t=r ∨ t=r+1 := by
  rw [score]
  constructor
  · intro h
    by_cases zero : t-r=0
    · exact Or.inl (by omega)
    · by_cases one : t-r=1
      · exact Or.inr (by omega)
      · have tooLarge := gap (t-r) zero one
        omega
  · intro h
    rcases h with h | h
    · rw [h,Int.sub_self,Int.zero_mul,Int.sub_zero]
      omega
    · rw [h,show r+1-r=1 by omega,Int.sub_self,Int.mul_zero,Int.sub_zero]
      omega

theorem accepted_score (r t : Int) (h : r*(r+1)-1≤t*(2*r+1-t)) :
    t*(2*r+1-t) = r*(r+1) := by
  rw [score]
  rcases (threshold r t).mp h with h | h
  · rw [h,Int.sub_self,Int.zero_mul,Int.sub_zero]
  · rw [h,show r+1-r=1 by omega,Int.sub_self,Int.mul_zero,Int.sub_zero]

end NPFormal.OddCliqueGap

#print axioms NPFormal.OddCliqueGap.threshold
#print axioms NPFormal.OddCliqueGap.accepted_score
