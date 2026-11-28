import NPFormal.PartitionSum
import NPFormal.SumNormalize
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SumFields
open PartitionCore NumericILP

def pack {n : Nat} (items : Fin n → Nat) (target : Nat) : SumInstance where
  n := n
  items := items
  target := target
  itemBits := UnsignedFields.field ((List.finRange n).map items)
  targetBits := BinaryWidths.width target
  itemBitsPositive := UnsignedFields.positive _
  targetBitsPositive := BinaryWidths.positive _
  itemsFit i := UnsignedFields.fits _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  targetFits := BinaryWidths.fits _

def witnesses {n : Nat} (items : Fin n → Nat) (target : Nat) :
    WitnessEquiv {w : Fin n → Bool // weight items w=target}
      (Solutions sumProblem (pack items target)) :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun _ => by
    change _ ↔ decide _=true
    exact ⟨decide_eq_true,of_decide_eq_true⟩)

theorem parameters {n : Nat} (items : Fin n → Nat) (target : Nat) :
    (pack items target).n=n ∧ (pack items target).items=items ∧
    (pack items target).target=target ∧
    (pack items target).itemBits=BinaryWidths.width (UnsignedFields.maximum ((List.finRange n).map items)) ∧
    (pack items target).targetBits=BinaryWidths.width target :=
  ⟨rfl,rfl,rfl,UnsignedFields.field_eq_width_maximum _,rfl⟩

theorem fields_minimum {n : Nat} (items : Fin n → Nat) (target bA bT : Nat)
    (positiveA : 0<bA) (positiveT : 0<bT)
    (fitA : ∀ i,items i<2^bA) (fitT : target<2^bT) :
    (pack items target).itemBits≤bA ∧ (pack items target).targetBits≤bT := by
  refine ⟨UnsignedFields.minimum _ bA positiveA ?_,
    BinaryWidths.minimum target bT positiveT fitT⟩
  intro value member
  obtain ⟨i,_,same⟩ := List.mem_map.mp member
  subst value
  exact fitA i

theorem mass_bound (p : SumInstance) : mass p.items<2^(p.n+p.itemBits) := by
  have source := PartitionSum.bounded_sum (List.finRange p.n) p.items (2^p.itemBits)
    (fun i _ => Nat.le_of_lt (p.itemsFit i))
  simp only [List.length_finRange] at source
  have positive : 0<2^p.itemBits := Nat.two_pow_pos _
  have strict : mass p.items<(p.n+1)*2^p.itemBits := by
    change ((List.finRange p.n).map p.items).sum<_
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have scale := Nat.mul_le_mul_right (2^p.itemBits) (PartitionSum.cardinal_power p.n)
  rw [← Nat.pow_add] at scale
  exact Nat.lt_of_lt_of_le strict scale

def payload (p : SumInstance) : Nat := p.n*p.itemBits+p.targetBits

theorem payload_minimum {n : Nat} (items : Fin n → Nat) (target bA bT : Nat)
    (positiveA : 0<bA) (positiveT : 0<bT)
    (fitA : ∀ i,items i<2^bA) (fitT : target<2^bT) :
    payload (pack items target)≤n*bA+bT :=
  Nat.add_le_add (Nat.mul_le_mul_left n (fields_minimum items target bA bT positiveA positiveT fitA fitT).1)
    (fields_minimum items target bA bT positiveA positiveT fitA fitT).2

end NPFormal.SumFields
