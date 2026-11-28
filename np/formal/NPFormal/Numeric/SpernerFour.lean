import NPFormal.Numeric.PositiveSubsetOrder
import NPFormal.Numeric.SumFields
import NPFormal.Numeric.MaskColumns
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SpernerFour
open PartitionCore NumericILP

def chainIds : List Nat := [0,0,1,0,2,2,1,0,3,3,4,3,5,2,1,0]

def chain (u : Fin 16) : Fin 6 := ⟨chainIds.getD u.val 0,by
  have audited : ∀ u : Fin 16,chainIds.getD u.val 0<6 := by decide
  exact audited u⟩

def below (u v : Fin 16) : Bool := (List.finRange 4).all (fun i =>
  !((BitCodes.equivalence 4).decode u i) || (BitCodes.equivalence 4).decode v i)

theorem below_spec (u v : Fin 16) : below u v=true ↔
    ∀ i,(BitCodes.equivalence 4).decode u i=true → (BitCodes.equivalence 4).decode v i=true := by
  constructor
  · intro good i selected
    have flag := (List.all_eq_true.mp good) i (List.mem_finRange i)
    simpa [selected] using flag
  · intro subset
    apply List.all_eq_true.mpr
    intro i _
    have head := subset i
    cases first : (BitCodes.equivalence 4).decode u i <;>
      cases last : (BitCodes.equivalence 4).decode v i <;> simp_all

theorem comparable (u v : Fin 16) (same : chain u=chain v) :
    u=v ∨ below u v=true ∨ below v u=true := by
  have audited : ∀ u v : Fin 16,chain u=chain v → u=v ∨ below u v=true ∨ below v u=true := by decide
  exact audited u v same

def color {a : Fin 4 → Nat} {target : Nat} (w : {v : Fin 4 → Bool // weight a v=target}) : Fin 6 :=
  chain ((BitCodes.equivalence 4).encode w.val)

theorem color_injective (a : Fin 4 → Nat) (positive : ∀ i,0<a i) (target : Nat)
    (u v : {w : Fin 4 → Bool // weight a w=target}) (same : color u=color v) : u=v := by
  by_cases equal : u.val=v.val
  · exact Subtype.ext equal
  · change chain ((BitCodes.equivalence 4).encode u.val)=chain ((BitCodes.equivalence 4).encode v.val) at same
    rcases comparable _ _ same with codes | forward | backward
    · exact Subtype.ext ((BitCodes.equivalence 4).encode_injective codes)
    · have subset := (below_spec _ _).mp forward
      rw [(BitCodes.equivalence 4).decode_encode,(BitCodes.equivalence 4).decode_encode] at subset
      have strict := PositiveSubsetOrder.weight_lt a positive u.val v.val subset equal
      have first := u.property
      have last := v.property
      omega
    · have subset := (below_spec _ _).mp backward
      rw [(BitCodes.equivalence 4).decode_encode,(BitCodes.equivalence 4).decode_encode] at subset
      have strict := PositiveSubsetOrder.weight_lt a positive v.val u.val subset (Ne.symm equal)
      have first := u.property
      have last := v.property
      omega

theorem count_le_six (a : Fin 4 → Nat) (positive : ∀ i,0<a i) (target : Nat) :
    CountCubes.count (fun w => decide (weight a w=target))≤6 := by
  let predicate := fun w : Fin 4 → Bool => decide (weight a w=target)
  let e : WitnessEquiv {w : Fin 4 → Bool // predicate w=true}
      {w : Fin 4 → Bool // weight a w=target} :=
    (WitnessEquiv.refl (Fin 4 → Bool)).restrict _ _ (fun w => by
      change decide (weight a w=target)=true ↔ weight a w=target
      exact ⟨of_decide_eq_true,decide_eq_true⟩)
  let inputs := (FiniteModels.filterEnumeration (MaskColumns.columns 4) predicate).map e
  have unique : (inputs.values.map color).Nodup := by
    apply List.pairwise_map.mpr
    apply inputs.nodup.imp
    intro u v different same
    exact different (color_injective a positive target u v same)
  have bound := unique.length_le_of_subset (l₂:=List.finRange 6) (by
    intro i _
    exact List.mem_finRange i)
  have length := PartitionCore.count_of_equiv predicate e.symm inputs
  have size : inputs.values.length≤6 := by
    simpa only [List.length_map,List.length_finRange] using bound
  rw [← length] at size
  exact size

theorem item_count_minimum (p : SumInstance) (positive : ∀ i,0<p.items i)
    (many : 8≤CountCubes.count (sumTruth p)) : 5≤p.n := by
  rcases p with ⟨n,a,target,bA,bT,posA,posT,fitA,fitT⟩
  change (∀ i,0<a i) at positive
  change 8≤CountCubes.count (fun w : Fin n → Bool => decide (weight a w=target)) at many
  change 5≤n
  by_cases large : 5≤n
  · exact large
  · have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases cases with zero | one | two | three | four
    · subst n
      have bound := CountCubes.count_le (fun w : Fin 0 → Bool => decide (weight a w=target))
      change _≤1 at bound
      omega
    · subst n
      have bound := CountCubes.count_le (fun w : Fin 1 → Bool => decide (weight a w=target))
      change _≤2 at bound
      omega
    · subst n
      have bound := CountCubes.count_le (fun w : Fin 2 → Bool => decide (weight a w=target))
      change _≤4 at bound
      omega
    · subst n
      have bound := PositiveSubsetOrder.count_not_full a positive (by decide) target
      change _<8 at bound
      omega
    · subst n
      have bound := count_le_six a positive target
      omega

theorem uniform_item_minimum (p : SumInstance) (positive : ∀ i,0<p.items i) (q : Nat) (qPositive : 0<q)
    (counted : CountCubes.count (sumTruth p)=8*q) : 5≤p.n := by
  apply item_count_minimum p positive
  rw [counted]
  have bound := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt qPositive)
  simpa only [Nat.mul_one] using bound

end NPFormal.SpernerFour
