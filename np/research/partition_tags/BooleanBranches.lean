import NPFormal.PartitionCore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BooleanBranches

def prepend (n : Nat) : WitnessEquiv (Bool × (Fin n → Bool)) (Fin (n+1) → Bool) where
  encode w := Fin.cases w.1 w.2
  decode w := (w 0,fun i => w i.succ)
  decode_encode w := by apply Prod.ext <;> simp
  encode_decode w := by funext i;exact Fin.cases rfl (fun _ => rfl) i

theorem count_head {n : Nat} (p : (Fin (n+1) → Bool) → Bool) :
    CountCubes.count p=CountCubes.count (fun w => p (Fin.cases false w))+
      CountCubes.count (fun w => p (Fin.cases true w)) := by
  let e := (prepend n).restrict (fun w => p ((prepend n).encode w)=true) (fun w => p w=true)
    (fun _ => Iff.rfl)
  have counted := PartitionCore.count_of_equiv p e
    (FiniteModels.filterEnumeration (BooleanGadgets.boolEnumeration.product (CanonicalColumns.columns n))
      (fun w => p ((prepend n).encode w)))
  simpa [FiniteModels.filterEnumeration_length,Enumeration.product,BooleanGadgets.boolEnumeration,
    prepend,List.filter_append,List.filter_map,List.length_map,Function.comp_def,CountCubes.count]
    using counted

theorem count_zero_iff {n : Nat} (p : (Fin n → Bool) → Bool) :
    CountCubes.count p=0 ↔ ∀ w,p w≠true := by
  constructor
  · intro zero w good
    have member := List.mem_filter.mpr ⟨(CanonicalColumns.columns n).complete w,good⟩
    have positive := List.length_pos_of_mem member
    change ((CanonicalColumns.columns n).values.filter p).length=0 at zero
    omega
  · intro rejects
    have same : p=fun _ => false := by
      funext w
      cases value : p w
      · rfl
      · exact False.elim (rejects w value)
    rw [same,CountCubes.count_false]

end NPFormal.BooleanBranches
