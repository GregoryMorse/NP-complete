import NPFormal.VertexSubsets
import NPFormal.CountContracts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BlockTransversals

def unique {n s : Nat} (owner : Fin n → Fin s) (w : Fin n → Bool) : Prop :=
  ∀ a b,w a=true → w b=true → owner a=owner b → a=b

def Section {n s : Nat} (owner : Fin n → Fin s) :=
  {pick : Fin s → Fin n // ∀ i, owner (pick i)=i}

def selections {n s : Nat} (owner : Fin n → Fin s) :=
  {w : Fin n → Bool // s≤VertexSubsets.card w ∧ unique owner w}

def chosen {n : Nat} (w : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter w

theorem chosen_membership {n : Nat} (w : Fin n → Bool) (u : Fin n) :
    u∈chosen w ↔ w u=true := by simp [chosen]

theorem chosen_count {n : Nat} (w : Fin n → Bool) :
    (chosen w).length=VertexSubsets.card w := rfl

theorem image_nodup {n s : Nat} (owner : Fin n → Fin s) (w : Fin n → Bool) (ok : unique owner w) :
    ((chosen w).map owner).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem
    (l:=chosen w) ?_ ((List.nodup_finRange n).filter w)
  intro a b seenA seenB different same
  exact different (ok a b ((chosen_membership w a).mp seenA) ((chosen_membership w b).mp seenB) same)

theorem filled {n s : Nat} (owner : Fin n → Fin s) (w : selections owner) (i : Fin s) :
    ∃ a,w.val a=true ∧ owner a=i := by
  let entries := (chosen w.val).map owner
  have noDup : entries.Nodup := image_nodup owner w.val w.property.2
  have count : s≤entries.length := by
    simpa only [entries,List.length_map,chosen_count] using w.property.1
  by_cases has : i∈entries
  · obtain ⟨a,present,id⟩ := List.mem_map.mp has
    exact ⟨a,(chosen_membership w.val a).mp present,id⟩
  · have larger : (i::entries).length≤(List.finRange s).length :=
      (List.nodup_cons.mpr ⟨has,noDup⟩).length_le_of_subset (fun i _ => List.mem_finRange i)
    simp only [List.length_cons,List.length_finRange] at larger
    omega

theorem exact_card {n s : Nat} (owner : Fin n → Fin s) (w : selections owner) :
    VertexSubsets.card w.val=s := by
  have over := (image_nodup owner w.val w.property.2).length_le_of_subset
    (l₂:=List.finRange s) (fun i _ => List.mem_finRange i)
  simp only [List.length_map,List.length_finRange,chosen_count] at over
  exact Nat.le_antisymm over w.property.1

def mark {n s : Nat} (owner : Fin n → Fin s) (pick : Section owner) (v : Fin n) : Bool :=
  v == pick.val (owner v)

theorem mark_selected {n s : Nat} (owner : Fin n → Fin s) (pick : Section owner) (i : Fin s) :
    mark owner pick (pick.val i)=true := by simp [mark,pick.property i]

def encode {n s : Nat} (owner : Fin n → Fin s) (pick : Section owner) : selections owner := by
  refine ⟨mark owner pick,?_,?_⟩
  · have selected : ((List.finRange s).map pick.val).Nodup :=
      (List.nodup_finRange s).map pick.val (fun i j neq eq =>
        neq ((pick.property i).symm.trans ((congrArg owner eq).trans (pick.property j))))
    have many := selected.length_le_of_subset (l₂:=chosen (mark owner pick)) (by
      intro v seen
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
      exact (chosen_membership _ _).mpr (mark_selected owner pick i))
    simpa only [List.length_map,List.length_finRange,chosen_count] using many
  · intro a b left right same
    have first := eq_of_beq left
    have second := eq_of_beq right
    exact first.trans ((congrArg pick.val same).trans second.symm)

def select {n s : Nat} (owner : Fin n → Fin s) (w : selections owner) (i : Fin s) :
    {v : Fin n // (w.val v && (owner v==i))=true} :=
  PermutationMatrix.select (finEnumeration n) (fun v => w.val v && (owner v==i)) (by
    obtain ⟨v,present,same⟩ := filled owner w i
    exact ⟨v,by simp [present,same]⟩)

def decode {n s : Nat} (owner : Fin n → Fin s) (w : selections owner) : Section owner :=
  ⟨fun i => (select owner w i).val,fun i => eq_of_beq ((Bool.and_eq_true _ _).mp (select owner w i).property).2⟩

theorem decode_selected {n s : Nat} (owner : Fin n → Fin s) (w : selections owner) (i : Fin s) :
    w.val ((decode owner w).val i)=true :=
  ((Bool.and_eq_true _ _).mp (select owner w i).property).1

def codec {n s : Nat} (owner : Fin n → Fin s) : WitnessEquiv (Section owner) (selections owner) where
  encode := encode owner
  decode := decode owner
  decode_encode pick := by
    apply Subtype.ext
    funext i
    exact (encode owner pick).property.2 _ _
      (decode_selected owner (encode owner pick) i) (mark_selected owner pick i)
      (((decode owner (encode owner pick)).property i).trans (pick.property i).symm)
  encode_decode w := by
    apply Subtype.ext
    funext v
    apply Bool.eq_iff_iff.mpr
    change mark owner (decode owner w) v=true ↔ w.val v=true
    constructor
    · intro found
      have same := eq_of_beq found
      rw [same]
      exact decode_selected owner w (owner v)
    · intro chosen
      have matchOwner := (decode owner w).property (owner v)
      exact beq_iff_eq.mpr (w.property.2 v _ chosen (decode_selected owner w (owner v)) matchOwner.symm)

end NPFormal.BlockTransversals
