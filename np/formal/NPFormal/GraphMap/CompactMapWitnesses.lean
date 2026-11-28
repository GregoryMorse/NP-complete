import NPFormal.GraphMap.TypedIncidence
import NPFormal.PermutationMatrix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactMapWitnesses
open TypedSpine TypedIncidence PermutationMatrix

def Compatible {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (a b : Σ i, V i) : Prop :=
  (a.1.val<b.1.val ∧ (req a.1 b.1 → links a.1 b.1 a.2 b.2)) ∨
  (b.1.val<a.1.val ∧ (req b.1 a.1 → links b.1 a.1 b.2 a.2))

def Clique {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (f : Fin s → (Σ i,V i)) : Prop :=
  ∀ i j,i≠j → Compatible req links (f i) (f j)

theorem endomap_surjective (n : Nat) (f : Fin n → Fin n)
    (inj : ∀ a b,f a=f b → a=b) : ∀ b,∃ a,f a=b := by
  intro b
  by_cases present : b∈(List.finRange n).map f
  · obtain ⟨a,_,same⟩ := List.mem_map.mp present
    exact ⟨a,same⟩
  · have distinct : ((List.finRange n).map f).Nodup :=
      (List.nodup_finRange n).map f (fun a c no eq => no (inj a c eq))
    have more := (List.nodup_cons.mpr ⟨present,distinct⟩).length_le_of_subset
      (l₂:=List.finRange n) (fun c _ => List.mem_finRange c)
    simp only [List.length_cons,List.length_map,List.length_finRange] at more
    omega

def blockPermutation {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Fin s → (Σ i,V i) // Clique req links f}) : Permutation s := by
  let owner := fun i => (f.val i).1
  have injective : ∀ i j,owner i=owner j → i=j := by
    intro i j same
    by_cases equal : i=j
    · exact equal
    · have edge := f.property i j equal
      have blocks := congrArg Fin.val same
      rcases edge with h | h
      · exact False.elim (Nat.ne_of_lt h.1 blocks)
      · exact False.elim (Nat.ne_of_lt h.1 blocks.symm)
  exact ⟨owner,injective,endomap_surjective s owner injective⟩

def indexOf {s : Nat} (p : Permutation s) (u : Fin s) : {i // (p.val i==u)=true} :=
  select (vertices s) (fun i => p.val i==u) (by
    obtain ⟨i,eq⟩ := p.property.2 u
    exact ⟨i,beq_iff_eq.mpr eq⟩)

def find {s : Nat} (p : Permutation s) (u : Fin s) : Fin s := (indexOf p u).val

theorem find_right {s : Nat} (p : Permutation s) (u : Fin s) : p.val (find p u)=u :=
  beq_iff_eq.mp (indexOf p u).property

theorem find_left {s : Nat} (p : Permutation s) (i : Fin s) : find p (p.val i)=i :=
  p.property.1 _ _ (find_right p (p.val i))

def encode {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (data : {v : (i : Fin s) → V i // Agrees req links v} × Permutation s) :
    {f : Fin s → (Σ i,V i) // Clique req links f} := by
  refine ⟨fun i => ⟨data.2.val i,data.1.val (data.2.val i)⟩,?_⟩
  intro i j different
  have sep : data.2.val i≠data.2.val j := fun same => different (data.2.property.1 i j same)
  rcases Nat.lt_or_gt_of_ne (fun equal => sep (Fin.ext equal)) with a | b
  · exact Or.inl ⟨a,data.1.property _ _ a⟩
  · exact Or.inr ⟨b,data.1.property _ _ b⟩

def component {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Fin s → (Σ i,V i) // Clique req links f}) (i : Fin s) : V i :=
  find_right (blockPermutation f) i ▸ (f.val (find (blockPermutation f) i)).2

private theorem cast_pair {s : Nat} {V : Fin s → Type} (x : Σ j,V j) (i : Fin s)
    (id : x.1=i) : (⟨i,id ▸ x.2⟩ : Σ j,V j)=x := by
  rcases x with ⟨j,a⟩
  change j=i at id
  subst j
  rfl

theorem assembled {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Fin s → (Σ i,V i) // Clique req links f}) (i : Fin s) :
    (⟨i,component f i⟩ : Σ j,V j)=f.val (find (blockPermutation f) i) :=
  cast_pair _ i (find_right (blockPermutation f) i)

theorem components_agree {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Fin s → (Σ i,V i) // Clique req links f}) :
    Agrees req links (component f) := by
  intro i j sorted required
  let p := blockPermutation f
  have distinct : find p i≠find p j := by
    intro equal
    have same := congrArg p.val equal
    rw [find_right,find_right] at same
    exact (Nat.ne_of_lt sorted) (congrArg Fin.val same)
  have edge := f.property _ _ distinct
  change Compatible req links (f.val (find p i)) (f.val (find p j)) at edge
  rw [← assembled f i,← assembled f j] at edge
  rcases edge with h | h
  · exact h.2 required
  · have bad := h.1
    change j.val<i.val at bad
    omega

def decode {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Fin s → (Σ i,V i) // Clique req links f}) :
    {v : (i : Fin s) → V i // Agrees req links v} × Permutation s :=
  (⟨component f,components_agree f⟩,blockPermutation f)

theorem encode_decode {s : Nat} {V : Fin s → Type} {req : Required s} {links : Links V}
    (f : {f : Fin s → (Σ i,V i) // Clique req links f}) :
    encode req links (decode f)=f := by
  apply Subtype.ext
  funext i
  let p := blockPermutation f
  change (⟨p.val i,component f (p.val i)⟩ : Σ j,V j)=f.val i
  rw [assembled f (p.val i),find_left]

theorem decode_encode {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V)
    (x : {v : (i : Fin s) → V i // Agrees req links v} × Permutation s) :
    decode (encode req links x)=x := by
  have perm : blockPermutation (encode req links x)=x.2 := Subtype.ext rfl
  apply Prod.ext
  · apply Subtype.ext
    funext i
    have same := assembled (encode req links x) i
    rw [perm] at same
    change (⟨i,component (encode req links x) i⟩ : Σ j,V j)=
      ⟨x.2.val (find x.2 i),x.1.val (x.2.val (find x.2 i))⟩ at same
    rw [find_right] at same
    exact eq_of_heq (Sigma.mk.inj same).2
  · exact perm

def tagged {s : Nat} {V : Fin s → Type} (req : Required s) (links : Links V) :
    WitnessEquiv ({v : (i : Fin s) → V i // Agrees req links v} × Permutation s)
      {f : Fin s → (Σ i,V i) // Clique req links f} :=
  ⟨encode req links,decode,decode_encode req links,encode_decode⟩

end NPFormal.CompactMapWitnesses
