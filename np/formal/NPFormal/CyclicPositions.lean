import NPFormal.HamiltonianMatrix
set_option linter.unusedSimpArgs false

namespace NPFormal.CyclicPositions

def zero (n : Nat) (positive : 0<n) : Fin n := ⟨0,positive⟩

theorem add_comm {n : Nat} (a b : Fin n) : a+b=b+a := Fin.ext (by simp only [Fin.val_add,Nat.add_comm])

theorem add_assoc {n : Nat} (a b c : Fin n) : (a+b)+c=a+(b+c) := by
  apply Fin.ext
  simp only [Fin.val_add]
  simp only [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem add_zero {n : Nat} (positive : 0<n) (a : Fin n) : a+zero n positive=a := by
  apply Fin.ext
  simp only [Fin.val_add,zero,Nat.add_zero,Nat.mod_eq_of_lt a.isLt]

theorem zero_add {n : Nat} (positive : 0<n) (a : Fin n) : zero n positive+a=a := by
  rw [add_comm,add_zero]

theorem neg_zero {n : Nat} (positive : 0<n) : -(zero n positive)=zero n positive := by
  apply Fin.ext
  simp only [Fin.val_neg',zero,Nat.sub_zero,Nat.mod_self]

theorem neg_value {n : Nat} (a : Fin n) (nonzero : a.val≠0) : (-a).val=n-a.val := by
  rw [Fin.val_neg',Nat.mod_eq_of_lt]
  omega

theorem neg_neg {n : Nat} (a : Fin n) : -(-a)=a := by
  by_cases isZero : a.val=0
  · have eq : a=zero n (Nat.zero_lt_of_lt a.isLt) := Fin.ext isZero
    rw [eq,neg_zero,neg_zero]
  · have value := neg_value a isZero
    have other : (-a).val≠0 := by have := a.isLt; omega
    apply Fin.ext
    rw [neg_value (-a) other,value]
    have := a.isLt
    omega

theorem add_neg {n : Nat} (a : Fin n) : a+(-a)=zero n (Nat.zero_lt_of_lt a.isLt) := by
  by_cases isZero : a.val=0
  · have eq : a=zero n (Nat.zero_lt_of_lt a.isLt) := Fin.ext isZero
    rw [eq,neg_zero,add_zero]
  · apply Fin.ext
    rw [Fin.val_add,neg_value a isZero]
    change (a.val+(n-a.val))%n=0
    have := a.isLt
    have total : a.val+(n-a.val)=n := by omega
    rw [total,Nat.mod_self]

theorem neg_add {n : Nat} (a : Fin n) : (-a)+a=zero n (Nat.zero_lt_of_lt a.isLt) := by
  rw [add_comm,add_neg]

theorem add_right_cancel {n : Nat} (a b c : Fin n) (same : a+c=b+c) : a=b := by
  have result := congrArg (fun x => x+(-c)) same
  simpa only [add_assoc,add_neg,add_zero] using result

theorem add_left_cancel {n : Nat} (a b c : Fin n) (same : c+a=c+b) : a=b := by
  rw [add_comm c a,add_comm c b] at same
  exact add_right_cancel a b c same

def shift {n : Nat} (offset : Fin n) : WitnessEquiv (Fin n) (Fin n) where
  encode p := p+offset
  decode p := p+(-offset)
  decode_encode p := by rw [add_assoc,add_neg,add_zero]
  encode_decode p := by rw [add_assoc,neg_add,add_zero]

def opposite (n : Nat) : WitnessEquiv (Fin n) (Fin n) where
  encode p := -p
  decode p := -p
  decode_encode := neg_neg
  encode_decode := neg_neg

theorem next_add {n : Nat} (large : 2≤n) (p : Fin n) :
    HamiltonianMatrix.next p=p+HamiltonianMatrix.first n large := rfl

theorem next_shift {n : Nat} (large : 2≤n) (p offset : Fin n) :
    HamiltonianMatrix.next (p+offset)=HamiltonianMatrix.next p+offset := by
  rw [next_add large,next_add large,add_assoc,add_comm offset,← add_assoc]

theorem next_opposite_next {n : Nat} (large : 2≤n) (p : Fin n) :
    HamiltonianMatrix.next (-(HamiltonianMatrix.next p))= -p := by
  rw [next_add large,next_add large]
  apply add_right_cancel _ _ p
  calc
    (- (p+HamiltonianMatrix.first n large)+HamiltonianMatrix.first n large)+p =
        -(p+HamiltonianMatrix.first n large)+(p+HamiltonianMatrix.first n large) := by
      rw [add_assoc,add_comm (HamiltonianMatrix.first n large) p]
    _ = zero n (by omega) := neg_add _
    _ = -p+p := (neg_add p).symm

theorem opposite_first {n : Nat} (large : 2≤n) :
    -(HamiltonianMatrix.first n large)=HamiltonianMatrix.last n large := by
  apply Fin.ext
  rw [neg_value _ (by change (1 : Nat)≠0; decide)]
  rfl

theorem opposite_last {n : Nat} (large : 2≤n) :
    -(HamiltonianMatrix.last n large)=HamiltonianMatrix.first n large := by
  rw [← opposite_first large,neg_neg]

end NPFormal.CyclicPositions
