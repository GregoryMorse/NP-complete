import NPFormal.Numeric.ZeroSum
import NPFormal.Numeric.AnchorPartition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroBounds
open PartitionCore NumericILP ZeroSum

def exponent (p : SumInstance) : Nat := p.n+p.itemBits+p.targetBits

theorem base_bound (p : SumInstance) : base p≤2^(exponent p) := by
  have source := Nat.lt_of_lt_of_le (SumFields.mass_bound p)
    (Nat.pow_le_pow_right (by decide : 1≤2) (by unfold exponent;omega : p.n+p.itemBits≤exponent p))
  have target := Nat.lt_of_lt_of_le p.targetFits
    (Nat.pow_le_pow_right (by decide : 1≤2) (by unfold exponent;omega : p.targetBits≤exponent p))
  unfold base radius
  omega

theorem mass_twice_base (p : SumInstance) : mass p.items<2*base p := by
  unfold base radius
  omega

theorem capacity (p : SumInstance) : base p*2^(zeroCount p)≤2^(exponent p+zeroCount p) := by
  have bound := Nat.mul_le_mul_right (2^(zeroCount p)) (base_bound p)
  rw [← Nat.pow_add] at bound
  exact bound

theorem tag_balance (p : SumInstance) : tagMass p+base p=base p*2^(zeroCount p) := by
  have balance := ZeroLayout.geometric_balance (description p).pattern
    (ZeroSound.base (description p).pattern p.target)
  rw [tag_mass_formula,base_formula] at balance
  exact balance

theorem target_bound (p : SumInstance) : (output p).target<2^(exponent p+zeroCount p) := by
  have tight := ZeroSound.goal_bound (description p).pattern p.target
  rw [base_formula] at tight
  exact Nat.lt_of_lt_of_le tight (capacity p)

theorem mass_bound (p : SumInstance) : mass (output p).items<2^(exponent p+zeroCount p+1) := by
  have source := mass_twice_base p
  have balance := tag_balance p
  have bound := capacity p
  rw [mass_formula,Nat.pow_succ]
  omega

theorem fields_bound (p : SumInstance) :
    (output p).itemBits≤exponent p+zeroCount p+1 ∧
    (output p).targetBits≤exponent p+zeroCount p := by
  have positive := p.targetBitsPositive
  apply fields_minimum p _ _ (by omega) (by unfold exponent;omega) _ (target_bound p)
  intro i
  have member : (output p).items i≤mass (output p).items :=
    AnchorPartition.member_le_sum _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  exact Nat.lt_of_le_of_lt member (mass_bound p)

theorem payload_bound (p : SumInstance) :
    SumFields.payload (output p)≤
      (p.n+zeroCount p)*(exponent p+zeroCount p+1)+(exponent p+zeroCount p) := by
  unfold SumFields.payload
  rw [(parameters p).1]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (fields_bound p).1) (fields_bound p).2

theorem polynomial_payload (p : SumInstance) :
    SumFields.payload (output p)≤
      (2*p.n)*(2*p.n+p.itemBits+p.targetBits+1)+(2*p.n+p.itemBits+p.targetBits) := by
  have zeros := zeros_le p
  have dimensions : p.n+zeroCount p≤2*p.n := by omega
  have items : exponent p+zeroCount p+1≤2*p.n+p.itemBits+p.targetBits+1 := by unfold exponent;omega
  have target : exponent p+zeroCount p≤2*p.n+p.itemBits+p.targetBits := by unfold exponent;omega
  exact Nat.le_trans (payload_bound p) (Nat.add_le_add (Nat.mul_le_mul dimensions items) target)

end NPFormal.ZeroBounds
