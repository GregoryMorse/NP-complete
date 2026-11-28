import NPFormal.PartitionCore
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.NumericTable

/-- Table lookup representation; CachedNumeric materializes its instance data. -/
def cache {n : Nat} (a : Fin n → Nat) : Fin n → Nat :=
  let table := ((List.finRange n).map a).toArray
  fun i => table[i.val]'(by simpa only [table,List.size_toArray,List.length_map,List.length_finRange] using i.isLt)

theorem cache_eq {n : Nat} (a : Fin n → Nat) : cache a=a := by
  funext i
  simp [cache,List.getElem_toArray,List.getElem_map,List.getElem_finRange]

theorem weight_eq {n : Nat} (a : Fin n → Nat) (w : Fin n → Bool) :
    PartitionCore.weight (cache a) w=PartitionCore.weight a w := by rw [cache_eq]

theorem partition_eq {n : Nat} (a : Fin n → Nat) :
    PartitionCore.truth (cache a)=PartitionCore.truth a ∧ PartitionCore.raw (cache a)=PartitionCore.raw a := by
  rw [cache_eq]
  exact ⟨rfl,rfl⟩

end NPFormal.NumericTable
