import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.NumericRouteBounds
open ReductionRoute NumericRoutes SatDigitWitnesses
open SatSubsetSum (m q)

theorem sat_partition_payload_budget (p : CNF) :
    let a := p.n*2+m p*q p
    let b := SatSubsetSum.bitBudget p
    PartitionForward.payload (evaluate satPartition p) ≤ (2*a+2)*(4*a+2*b+2) := by
  rw [sat_partition_map]
  apply Nat.le_trans (PartitionPolicy.polynomial_payload (SatSubsetSum.output p))
  unfold ForwardCosts.budget
  rw [(SatSubsetSum.parameters p).1]
  have fields := SatSubsetSum.field_bounds p
  exact Nat.mul_le_mul (Nat.le_refl _) (by omega)

theorem sat_partition_polynomial_payload (p : CNF) :
    let s := p.n+m p+width p+2
    PartitionForward.payload (evaluate satPartition p)≤32*s^4 := by
  let s := p.n+m p+width p+2
  let a := p.n*2+m p*q p
  let b := SatSubsetSum.bitBudget p
  have enough : width p≤2^width p :=
    Nat.le_trans (Nat.le_succ _) (PartitionSum.cardinal_power _)
  have slack : q p≤width p := PositionalDigits.slackBits_minimum _ _ enough
  have factor : (p.n+m p)*(width p+2)≤s^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by dsimp [s]; omega) (by dsimp [s]; omega)
  have itemBound : a≤s^2 := by
    apply Nat.le_trans _ factor
    change p.n*2+m p*q p≤_
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have squarePositive : 1≤s^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by dsimp [s]; omega : 1≤s) (by dsimp [s]; omega : 1≤s)
  have fieldBound : b≤s^2 := by
    apply Nat.max_le.mpr
    refine ⟨squarePositive,Nat.le_trans ?_ factor⟩
    rw [Nat.mul_comm (p.n+m p),Nat.add_comm p.n (m p)]
    exact Nat.mul_le_mul_right _ (by omega)
  have product : (2*a+2)*(4*a+2*b+2)≤(4*s^2)*(8*s^2) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    PartitionForward.payload (evaluate satPartition p) ≤ (2*a+2)*(4*a+2*b+2) :=
      sat_partition_payload_budget p
    _ ≤ (4*s^2)*(8*s^2) := product
    _ = 32*s^4 := by
      rw [show 32=4*8 by decide,show 4=2+2 by decide,Nat.pow_add]
      ac_rfl

theorem sat_raw_partition_polynomial_payload (p : CNF) :
    PartitionForward.payload (evaluate satRawPartition p)≤32*(p.n+m p+width p+2)^4 := by
  rw [sat_raw_partition_map]
  exact sat_partition_polynomial_payload p

end NPFormal.NumericRouteBounds
