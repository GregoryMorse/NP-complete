import NPFormal.FiniteModels
import NPFormal.Composition
namespace NPFormal

/-- Executable rank/unrank for any complete duplicate-free finite enumeration. -/
def Enumeration.index {A : Type} [BEq A] [LawfulBEq A] (ea : Enumeration A) :
    WitnessEquiv A (Fin ea.values.length) where
  encode a := ⟨ea.values.idxOf a,List.idxOf_lt_length_of_mem (ea.complete a)⟩
  decode i := ea.values.get i
  decode_encode a := List.getElem_idxOf (List.idxOf_lt_length_of_mem (ea.complete a))
  encode_decode i := by apply Fin.ext; exact ea.nodup.idxOf_getElem i.val i.isLt

namespace CountedProjection

abbrev Models {A H : Type} (keep : A → Prop) (block : A → H → Prop) :=
  {w : A × H // keep w.1 ∧ block w.1 w.2}

abbrev Projected {A : Type} (keep projection : A → Prop) := {a // keep a ∧ projection a}

/-- Raw models retain all completion tags, even when the multiplicity varies. -/
def glue {A H : Type} (keep projection : A → Prop) (block : A → H → Prop) (weight : A → Nat)
    (sound : ∀ a h, keep a → block a h → projection a)
    (fiberEquiv : ∀ a, keep a → projection a → WitnessEquiv {h // block a h} (Fin (weight a))) :
    WitnessEquiv (Models keep block) (Σ a : Projected keep projection, Fin (weight a.val)) where
  encode w := ⟨⟨w.val.1,w.property.1,sound _ _ w.property.1 w.property.2⟩,
    (fiberEquiv _ w.property.1 (sound _ _ w.property.1 w.property.2)).encode ⟨w.val.2,w.property.2⟩⟩
  decode w := ⟨(w.1.val,((fiberEquiv _ w.1.property.1 w.1.property.2).decode w.2).val),
    w.1.property.1,((fiberEquiv _ w.1.property.1 w.1.property.2).decode w.2).property⟩
  decode_encode w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((fiberEquiv _ w.property.1 (sound _ _ w.property.1 w.property.2)).decode_encode ⟨w.val.2,w.property.2⟩)
  encode_decode w := by
    rcases w with ⟨⟨a,ha⟩,tag⟩
    apply Sigma.ext
    · exact Subtype.ext rfl
    · exact heq_of_eq ((fiberEquiv a ha.1 ha.2).encode_decode tag)

def constantTags {A : Type} (weight : A → Nat) (q : Nat) (same : ∀ a, weight a=q) :
    WitnessEquiv (Σ a, Fin (weight a)) (A × Fin q) where
  encode w := (w.1,⟨w.2.val,by rw [← same w.1]; exact w.2.isLt⟩)
  decode w := ⟨w.1,⟨w.2.val,by rw [same w.1]; exact w.2.isLt⟩⟩
  decode_encode w := by rcases w with ⟨a,tag⟩; apply Sigma.ext rfl; exact heq_of_eq (Fin.ext rfl)
  encode_decode w := by apply Prod.ext; rfl; exact Fin.ext rfl

def uniform {A H : Type} (keep projection : A → Prop) (block : A → H → Prop)
    (weight : A → Nat) (q : Nat)
    (sound : ∀ a h, keep a → block a h → projection a)
    (fiberEquiv : ∀ a, keep a → projection a → WitnessEquiv {h // block a h} (Fin (weight a)))
    (same : ∀ a : Projected keep projection, weight a.val=q) :
    WitnessEquiv (Models keep block) (Projected keep projection × Fin q) :=
  (glue keep projection block weight sound fiberEquiv).trans (constantTags _ q same)

def exact {A H : Type} (keep projection : A → Prop) (block : A → H → Prop)
    (sound : ∀ a h, keep a → block a h → projection a)
    (fiberEquiv : ∀ a, keep a → projection a → WitnessEquiv {h // block a h} (Fin 1)) :
    WitnessEquiv (Models keep block) (Projected keep projection) :=
  removeUnitFactor (uniform keep projection block (fun _ => 1) 1 sound fiberEquiv (fun _ => rfl))

/-- Decision preservation needs positive fibers, not an accidental total ratio. -/
theorem decision {A H : Type} (keep projection : A → Prop) (block : A → H → Prop)
    (weight : A → Nat) (sound : ∀ a h, keep a → block a h → projection a)
    (fiberEquiv : ∀ a, keep a → projection a → WitnessEquiv {h // block a h} (Fin (weight a)))
    (positive : ∀ a : Projected keep projection, 0<weight a.val) :
    Nonempty (Models keep block) ↔ Nonempty (Projected keep projection) := by
  let e:=glue keep projection block weight sound fiberEquiv
  constructor
  · rintro ⟨w⟩; exact ⟨(e.encode w).1⟩
  · rintro ⟨a⟩; exact ⟨e.decode ⟨a,⟨0,positive a⟩⟩⟩

/-- Enumerate dependent completion tags without identifying unequal fibers. -/
def enumeration {A : Type} (ea : Enumeration A) (q : A → Nat) : Enumeration (Σ a,Fin (q a)) where
  values := ea.values.flatMap (fun a => (List.finRange (q a)).map (fun tag => Sigma.mk a tag))
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact (List.nodup_finRange (q a)).map _ (fun _ _ ne he => ne (by cases he; rfl))
    · apply ea.nodup.imp
      intro a b hab x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact hab (congrArg Sigma.fst he)
  complete w := List.mem_flatMap.mpr ⟨w.1,ea.complete _,List.mem_map.mpr ⟨w.2,List.mem_finRange _,rfl⟩⟩

theorem enumeration_length {A : Type} (ea : Enumeration A) (q : A → Nat) :
    (enumeration ea q).values.length=(ea.values.map q).sum := by
  change (ea.values.flatMap (fun a => (List.finRange (q a)).map (fun tag => Sigma.mk a tag))).length = _
  induction ea.values with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

theorem weighted_count {A B : Type} (q : A → Nat)
    [BEq (Σ a,Fin (q a))] [LawfulBEq (Σ a,Fin (q a))]
    (e : WitnessEquiv B (Σ a,Fin (q a))) (ea : Enumeration A) (eb : Enumeration B) :
    eb.values.length=(ea.values.map q).sum :=
  (witness_count_eq e eb (enumeration ea q)).trans (enumeration_length ea q)

def weight {A H : Type} (eh : Enumeration H) (block : A → H → Bool) (a : A) : Nat :=
  (FiniteModels.filterEnumeration eh (block a)).values.length

/-- A finite truth table supplies the fiber proof, not an aggregate ratio. -/
def table {A H : Type} [BEq H] [LawfulBEq H] (eh : Enumeration H) (block : A → H → Bool)
    (keep : A → Prop) : WitnessEquiv (Models keep (fun a h => block a h=true))
      (Σ a : Projected keep (fun a => 0<weight eh block a), Fin (weight eh block a.val)) :=
  glue keep (fun a => 0<weight eh block a) (fun a h => block a h=true) (weight eh block)
    (by
      intro a h _ valid
      apply Nat.pos_of_ne_zero
      intro zero
      have empty := List.length_eq_zero_iff.mp zero
      have member := (FiniteModels.filterEnumeration eh (block a)).complete ⟨h,valid⟩
      rw [empty] at member
      simp at member)
    (fun a _ _ => (FiniteModels.filterEnumeration eh (block a)).index)

end CountedProjection
end NPFormal
