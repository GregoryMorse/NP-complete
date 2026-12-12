import RankedProductILP

/- A small ordered table certified by a model count and a check of its listed words. -/
namespace NPFormal.RankedILPWitnessTable

open BinaryILP LaminarRadix

def validMask (p : Instance) (mask : Nat) : Bool :=
  if within : mask < 2^p.n then
    ILPCountBounds.truth p ((packedFreeCode p.n).decode ⟨mask, within⟩)
  else false

private theorem validWithin {p : Instance} {mask : Nat} (valid : validMask p mask = true) :
    mask < 2^p.n := by
  by_cases within : mask < 2^p.n
  · exact within
  · simp [validMask, within] at valid

def model (p : Instance) (mask : Nat) (valid : validMask p mask = true) : Solutions problem p :=
  let within := validWithin valid
  ⟨(packedFreeCode p.n).decode ⟨mask, within⟩, by
    change ILPCountBounds.truth p ((packedFreeCode p.n).decode ⟨mask, within⟩) = true
    simpa [validMask, within] using valid⟩

theorem model_mask (p : Instance) (mask : Nat) (valid : validMask p mask = true) :
    ((packedFreeCode p.n).encode (model p mask valid).val).val = mask :=
  congrArg Fin.val ((packedFreeCode p.n).encode_decode ⟨mask, validWithin valid⟩)

def enumeration (p : Instance) (masks : List Nat) (valid : masks.all (validMask p) = true)
    (unique : masks.Nodup) (count : ILPCountBounds.models p = masks.length) :
    Enumeration (Solutions problem p) := by
  let lift := fun mask : {x // x ∈ masks} => model p mask.val (List.all_eq_true.mp valid _ mask.property)
  let values := masks.attach.map lift
  have length : values.length = masks.length := by simp [values]
  have injective : Function.Injective lift := by
    intro a b same
    have eq := congrArg (fun w : Solutions problem p => ((packedFreeCode p.n).encode w.val).val) same
    exact Subtype.ext (by simpa only [lift, model_mask] using eq)
  have noRepeats : values.Nodup := by
    have mapped : (masks.attach.map Subtype.val).Nodup := by
      simpa only [List.attach_map_subtype_val] using unique
    have attached : masks.attach.Nodup :=
      (List.pairwise_map.mp mapped).imp (fun ne eq => ne (congrArg Subtype.val eq))
    apply List.pairwise_map.mpr
    exact attached.imp (fun ne eq => ne (injective eq))
  refine ⟨values, noRepeats, ?_⟩
  intro missing
  apply Classical.byContradiction
  intro absent
  let full := ILPCountBounds.modelEnumeration p
  have enlarged : (missing :: values).Nodup := List.nodup_cons.mpr ⟨absent, noRepeats⟩
  have subset : missing :: values ⊆ full.values := fun w _ => full.complete w
  have bound := enlarged.length_le_of_subset subset
  have fullLength : full.values.length = masks.length :=
    (ILPCountBounds.modelEnumeration_length p).trans count
  rw [List.length_cons, length, fullLength] at bound
  omega

def code (p : Instance) (masks : List Nat) (valid : masks.all (validMask p) = true)
    (unique : masks.Nodup) (count : ILPCountBounds.models p = masks.length) :
    WitnessEquiv (Fin masks.length) (Solutions problem p) := by
  letI : BEq (Solutions problem p) := ⟨fun a b =>
    (packedFreeCode p.n).encode a.val == (packedFreeCode p.n).encode b.val⟩
  letI : LawfulBEq (Solutions problem p) := {
    eq_of_beq := by
      intro a b same
      change ((packedFreeCode p.n).encode a.val == (packedFreeCode p.n).encode b.val) = true at same
      exact Subtype.ext ((packedFreeCode p.n).encode_injective (eq_of_beq same))
    rfl := by
      intro a
      change ((packedFreeCode p.n).encode a.val == (packedFreeCode p.n).encode a.val) = true
      simp
  }
  let table := enumeration p masks valid unique count
  have length : masks.length = table.values.length := by simp [table, enumeration]
  exact (WitnessEquiv.finCast length).trans table.index.symm

end NPFormal.RankedILPWitnessTable
