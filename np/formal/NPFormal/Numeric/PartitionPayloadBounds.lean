import NPFormal.Numeric.PartitionPayloadSpectrum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionPayload
open PartitionCore

def rawModels (p : PartitionSum.Instance) : Nat := CountCubes.count (raw p.items)
def normalizedModels (p : PartitionSum.Instance) : Nat := CountCubes.count (truth p.items)
def payload (p : PartitionSum.Instance) : Nat := p.n * p.itemBits

theorem raw_items_minimum (p : PartitionSum.Instance) (many : 8 ≤ rawModels p) : 5 ≤ p.n := by
  apply SpernerFour.item_count_minimum (SumFields.pack p.items (mass p.items / 2)) p.itemsPositive
  apply Nat.le_trans many
  apply CountCubes.count_mono
  intro w accepted
  have balanced : 2 * weight p.items w = mass p.items := of_decide_eq_true accepted
  apply decide_eq_true
  change weight p.items w = mass p.items / 2
  omega

theorem normalized_items_minimum (p : PartitionSum.Instance) (many : 8 ≤ normalizedModels p) :
    6 ≤ p.n := by
  rcases p with ⟨n, items, bits, bitsPositive, fit, positive⟩
  change 8 ≤ CountCubes.count (truth items) at many
  change 6 ≤ n
  cases n with
  | zero => rw [(empty_counts items).2] at many; omega
  | succ n =>
    have even : mass items % 2 = 0 := by
      by_cases even : mass items % 2 = 0
      · exact even
      · have odd : mass items % 2 = 1 := by omega
        have zero := (BooleanBranches.count_zero_iff _).mpr (odd_rejects items odd)
        omega
    have counted := tail_count items even
    let tail := SumFields.pack (fun i => items i.succ) (mass items / 2)
    have five : 5 ≤ tail.n := SpernerFour.item_count_minimum tail (fun i => positive i.succ)
      (by change 8 ≤ CountCubes.count (tailTruth items); omega)
    change 5 ≤ n at five
    omega

theorem raw_factor (p : PartitionSum.Instance) (nonempty : 0 < p.n) :
    rawModels p = 2 * normalizedModels p := by
  rcases p with ⟨n, items, bits, bitsPositive, fit, positive⟩
  cases n with
  | zero => change 0 < 0 at nonempty; omega
  | succ n => exact (raw_count items).trans (Nat.mul_comm _ _)

theorem unit_weights (p : PartitionSum.Instance) (one : p.itemBits = 1) :
    p.items = fun _ => 1 := by
  funext i
  have fit := p.itemsFit i
  rw [one] at fit
  change p.items i < 2 at fit
  have positive := p.itemsPositive i
  omega

theorem two_bit_weights (p : PartitionSum.Instance) (two : p.itemBits = 2) :
    ∀ i, 0 < p.items i ∧ p.items i < 4 := by
  intro i
  refine ⟨p.itemsPositive i, ?_⟩
  have fit := p.itemsFit i
  rwa [two] at fit

theorem normalized_unit (p : PartitionSum.Instance) (one : p.itemBits = 1) :
    normalizedModels p = unitNormalized p.n := by
  unfold normalizedModels
  rw [unit_weights p one, unit_normalized_eq]

theorem raw_unit (p : PartitionSum.Instance) (one : p.itemBits = 1) :
    rawModels p = unitRaw p.n := by
  unfold rawModels
  rw [unit_weights p one, unit_raw_eq]

private theorem six_count (p : PartitionSum.Instance) (dimension : p.n = 6) (two : p.itemBits = 2) :
    normalizedModels p ≤ 10 ∧ (normalizedModels p < 8 ∨ normalizedModels p % 4 ≠ 0) := by
  have fit := two_bit_weights p two
  rcases p with ⟨n, items, bits, bitsPositive, bounds, positive⟩
  change n = 6 at dimension
  subst n
  exact six_spectrum_bound items fit

private theorem seven_count (p : PartitionSum.Instance) (dimension : p.n = 7) (two : p.itemBits = 2) :
    normalizedModels p < 16 := by
  have fit := two_bit_weights p two
  rcases p with ⟨n, items, bits, bitsPositive, bounds, positive⟩
  change n = 7 at dimension
  subst n
  exact seven_bound items fit

private theorem under_sixteen (p : PartitionSum.Instance) (dimension : 6 ≤ p.n)
    (small : payload p < 16) : p.n < 16 ∧ (p.itemBits=1 ∨ p.itemBits=2 ∧ p.n≤7) := by
  have one : p.n ≤ payload p := by
    simpa [payload] using Nat.mul_le_mul_left p.n p.itemBitsPositive
  refine ⟨by omega, ?_⟩
  by_cases bitsOne : p.itemBits = 1
  · exact Or.inl bitsOne
  · have cannotThree : ¬3 ≤ p.itemBits := by
      intro three
      have bound := Nat.mul_le_mul dimension three
      change 18 ≤ payload p at bound
      omega
    have bitsTwo : p.itemBits = 2 := by have := p.itemBitsPositive; omega
    unfold payload at small
    rw [bitsTwo] at small
    exact Or.inr ⟨bitsTwo, by omega⟩

theorem normalized_mod_four_minimum (p : PartitionSum.Instance) (many : 8 ≤ normalizedModels p)
    (multiple : normalizedModels p % 4 = 0) : 14 ≤ payload p := by
  apply Nat.le_of_not_gt
  intro small
  have dimension := normalized_items_minimum p many
  rcases (under_sixteen p dimension (by omega)).2 with one | ⟨two, _⟩
  · have length : p.n < 14 := by simpa [payload, one] using small
    have excluded := small_unit_normalized ⟨p.n,length⟩ dimension
    change unitNormalized p.n < 8 ∨ unitNormalized p.n % 4 ≠ 0 at excluded
    rw [normalized_unit p one] at many multiple
    rcases excluded with below | odd <;> exact (by omega : False)
  · have dim : p.n = 6 := by
      unfold payload at small
      rw [two] at small
      omega
    rcases (six_count p dim two).2 with below | odd <;> omega

theorem normalized_uniform_minimum (p : PartitionSum.Instance) (q : Nat) (positive : 0 < q)
    (counted : normalizedModels p = 8*q) : 14 ≤ payload p :=
  normalized_mod_four_minimum p (by omega) (by omega)

theorem raw_exact_minimum (p : PartitionSum.Instance) (counted : rawModels p=8) :
    10 ≤ payload p := by
  apply Nat.le_of_not_gt
  intro small
  have dimension := raw_items_minimum p (by omega)
  have bitsOne : p.itemBits = 1 := by
    by_cases two : 2 ≤ p.itemBits
    · have bound := Nat.mul_le_mul dimension two
      change 10 ≤ payload p at bound
      omega
    · have := p.itemBitsPositive
      omega
  have length : p.n < 10 := by simpa [payload, bitsOne] using small
  exact small_unit_raw ⟨p.n,length⟩ dimension ((raw_unit p bitsOne).symm.trans counted)

theorem raw_strict_minimum (p : PartitionSum.Instance) (q : Nat) (strict : 2 ≤ q)
    (counted : rawModels p=8*q) : 14 ≤ payload p := by
  have dimension := raw_items_minimum p (by omega)
  have phases := raw_factor p (by omega)
  exact normalized_mod_four_minimum p (by omega) (by omega)

theorem raw_uniform_minimum (p : PartitionSum.Instance) (q : Nat) (positive : 0 < q)
    (counted : rawModels p=8*q) : 10 ≤ payload p := by
  by_cases exactCount : q=1
  · apply raw_exact_minimum p
    simpa [exactCount] using counted
  · exact Nat.le_trans (by decide) (raw_strict_minimum p q (by omega) counted)

theorem normalized_strict_minimum (p : PartitionSum.Instance) (q : Nat) (strict : 2 ≤ q)
    (counted : normalizedModels p=8*q) : 16 ≤ payload p := by
  apply Nat.le_of_not_gt
  intro small
  have many : 16 ≤ normalizedModels p := by omega
  have dimension := normalized_items_minimum p (by omega)
  rcases under_sixteen p dimension small with ⟨length, one | ⟨two, bound⟩⟩
  · have excluded := small_unit_strict ⟨p.n,length⟩ dimension
    change unitNormalized p.n < 16 ∨ unitNormalized p.n % 8 ≠ 0 at excluded
    have multiple : normalizedModels p % 8 = 0 := by omega
    rw [normalized_unit p one] at many multiple
    rcases excluded with below | odd <;> exact (by omega : False)
  · have cases : p.n=6 ∨ p.n=7 := by omega
    rcases cases with six | seven
    · have := (six_count p six two).1
      omega
    · have := seven_count p seven two
      omega

end NPFormal.PartitionPayload
