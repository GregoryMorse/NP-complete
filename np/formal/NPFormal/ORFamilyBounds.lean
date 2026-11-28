import NPFormal.CNFDensity
namespace NPFormal.CNFDensity
open GadgetSubstitution CountCubes

/-- Unrestricted variable lower bound for every isolated OR-k, k at least four. -/
theorem mersenne_variables (k n : Nat) (large : 4 ≤ k) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows) = 2^k-1) : k+1 ≤ n := by
  apply Nat.le_of_not_gt
  intro no
  by_cases smaller : n < k
  · have bound := count_le (evaluate .cnf rows)
    have cap : 2^n ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide : 1 <= 2) (by omega)
    have two : 2 ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide : 1 <= 2) (show 1 ≤ k-1 by omega)
    have exponent : k-1+1=k := by omega
    have doubled : 2^k = 2^(k-1)*2 := by
      calc
        2^k=2^(k-1+1) := congrArg (fun j : Nat => 2^j) exponent.symm
        _=2^(k-1)*2 := Nat.pow_succ 2 (k-1)
    omega
  · have eq : n=k := by omega
    subst n
    have density := gap k 3 rows width
    have power : 0 < 2^k := Nat.two_pow_pos k
    have reject : 2 ≤ 2^(k-3) := Nat.pow_le_pow_right (by decide : 1 <= 2) (show 1 ≤ k-3 by omega)
    rw [models] at density
    omega

/-- Every strict positive integer factor requires another variable, for all k. -/
theorem strict_mersenne_variables (k n q : Nat) (large : 4 ≤ k) (strict : 1<q)
    (rows : Formula (Fin n)) (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows) = (2^k-1)*q) : k+2 ≤ n := by
  apply Nat.le_of_not_gt
  intro no
  have lower := Nat.mul_le_mul_left (2^k-1) (show 2 ≤ q by omega)
  have positive : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 1 <= 2) large
  have bound := count_le (evaluate .cnf rows)
  by_cases smaller : n ≤ k
  · have cap : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide : 1 <= 2) smaller
    omega
  · have eq : n=k+1 := by omega
    subst n
    have doubled : 2^(k+1)=2^k*2 := Nat.pow_succ 2 k
    rw [doubled,models] at bound
    have qtwo : q=2 := by
      by_cases low : q<3
      · omega
      · have three := Nat.mul_le_mul_left (2^k-1) (show 3 ≤ q by omega)
        omega
    have density := gap (k+1) 3 rows width
    have reject : 4 ≤ 2^(k+1-3) := Nat.pow_le_pow_right (by decide : 1 <= 2) (show 2 ≤ k+1-3 by omega)
    rw [models,qtwo,doubled] at density
    omega

theorem positive_mersenne_variables (k n q : Nat) (large : 4≤ k) (positive : 0<q)
    (rows : Formula (Fin n)) (width : ∀ row ∈ rows, row.length≤ 3)
    (models : count (evaluate .cnf rows)=(2^k-1)*q) : k+1≤ n := by
  by_cases one : q=1
  · subst q; simp only [Nat.mul_one] at models
    exact mersenne_variables k n large rows width models
  · have strict : 1<q := by omega
    have bound:=strict_mersenne_variables k n q large strict rows width models
    omega

end NPFormal.CNFDensity
