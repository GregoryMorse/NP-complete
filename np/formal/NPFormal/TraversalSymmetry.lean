import NPFormal.CyclicPositions
import NPFormal.InvolutionNormalization
import NPFormal.HamiltonianEncoding
set_option linter.unusedSimpArgs false

namespace NPFormal.TraversalSymmetry
open PermutationMatrix HamiltonianMatrix

def reindex {n : Nat} (p : Permutation n) (e : WitnessEquiv (Fin n) (Fin n)) : Permutation n :=
  ⟨fun i => p.val (e.encode i),⟨fun i j h => e.encode_injective (p.property.1 _ _ h),by
    intro v
    obtain ⟨i,hi⟩ := p.property.2 v
    exact ⟨e.decode i,by simp only [e.encode_decode,hi]⟩⟩⟩

def reverse {n : Nat} (p : Permutation n) : Permutation n := reindex p (CyclicPositions.opposite n)
def rotate {n : Nat} (p : Permutation n) (offset : Fin n) : Permutation n := reindex p (CyclicPositions.shift offset)

theorem reverse_reverse {n : Nat} (p : Permutation n) : reverse (reverse p)=p := by
  apply Subtype.ext
  funext i
  exact congrArg p.val (CyclicPositions.neg_neg i)

theorem rotate_rotate {n : Nat} (p : Permutation n) (a b : Fin n) :
    rotate (rotate p a) b=rotate p (b+a) := by
  apply Subtype.ext
  funext i
  exact congrArg p.val (CyclicPositions.add_assoc i b a)

theorem rotate_zero {n : Nat} (large : 2≤n) (p : Permutation n) :
    rotate p (CyclicPositions.zero n (by omega))=p := by
  apply Subtype.ext
  funext i
  exact congrArg p.val (CyclicPositions.add_zero (by omega) i)

theorem reverse_rooted {n : Nat} (large : 2≤n) (p : Permutation n) (rooted : Rooted large p.val) :
    Rooted large (reverse p).val := by
  change p.val (-CyclicPositions.zero n (by omega))=zero n large
  rw [CyclicPositions.neg_zero]
  exact rooted

theorem rotate_traversal {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool)
    (p : Permutation n) (valid : Traversal adjacent p.val) (offset : Fin n) :
    Traversal adjacent (rotate p offset).val := by
  intro i
  have h := valid (i+offset)
  rw [CyclicPositions.next_shift large] at h
  exact h

theorem reverse_traversal {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (p : Permutation n)
    (valid : Traversal adjacent p.val) : Traversal adjacent (reverse p).val := by
  intro i
  have h := valid (-(next i))
  rw [CyclicPositions.next_opposite_next large] at h
  change adjacent (p.val (-i)) (p.val (-(next i)))=true
  rw [symmetric]
  exact h

theorem reverse_orientation {n : Nat} (large : 3≤n) (p : Permutation n) :
    Oriented (by omega) (reverse p).val ↔ ¬Oriented (by omega) p.val := by
  change (p.val (-(first n (by omega)))).val<(p.val (-(last n (by omega)))).val ↔
    ¬(p.val (first n (by omega))).val<(p.val (last n (by omega))).val
  rw [CyclicPositions.opposite_first,CyclicPositions.opposite_last]
  have different : (p.val (first n (by omega))).val≠(p.val (last n (by omega))).val := by
    intro same
    have positions := p.property.1 _ _ (Fin.ext same)
    have values := congrArg Fin.val positions
    simp only [first,last] at values
    omega
  omega

def RootedCycles {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) :=
  {p : Permutation n // Rooted large p.val ∧ Traversal adjacent p.val}

def UnrootedCycles {n : Nat} (adjacent : Fin n → Fin n → Bool) :=
  {p : Permutation n // Traversal adjacent p.val}

def CanonicalCycles {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool) :=
  {p : RootedCycles (by omega) adjacent // Oriented (by omega) p.val.val}

def flip {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) : RootedCycles (by omega) adjacent → RootedCycles (by omega) adjacent :=
  fun p => ⟨reverse p.val,reverse_rooted (by omega) p.val p.property.1,
    reverse_traversal (by omega) adjacent symmetric p.val p.property.2⟩

theorem flip_flip {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (p : RootedCycles (by omega) adjacent) :
    flip large adjacent symmetric (flip large adjacent symmetric p)=p :=
  Subtype.ext (reverse_reverse p.val)

def reversal {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) :
    WitnessEquiv (RootedCycles (by omega) adjacent) (CanonicalCycles large adjacent × Bool) := by
  let canonical := fun p : RootedCycles (by omega) adjacent => Oriented (by omega) p.val.val
  letI : DecidablePred canonical := fun _ => inferInstanceAs (Decidable (_ < _))
  exact InvolutionNormalization.witnesses (flip large adjacent symmetric)
    (flip_flip large adjacent symmetric) canonical (fun p => reverse_orientation large p.val)

def rootPosition {n : Nat} (large : 2≤n) (p : Permutation n) : Fin n :=
  (select (vertices n) (fun i => p.val i == zero n large) (by
    obtain ⟨i,hi⟩ := p.property.2 (zero n large)
    exact ⟨i,beq_iff_eq.mpr hi⟩)).val

theorem rootPosition_true {n : Nat} (large : 2≤n) (p : Permutation n) :
    p.val (rootPosition large p)=zero n large :=
  eq_of_beq (select (vertices n) (fun i => p.val i == zero n large) (by
    obtain ⟨i,hi⟩ := p.property.2 (zero n large)
    exact ⟨i,beq_iff_eq.mpr hi⟩)).property

theorem rootPosition_unique {n : Nat} (large : 2≤n) (p : Permutation n) (i : Fin n)
    (hit : p.val i=zero n large) : rootPosition large p=i :=
  p.property.1 _ _ ((rootPosition_true large p).trans hit.symm)

theorem rotated_root {n : Nat} (large : 2≤n) (p : Permutation n) :
    Rooted large (rotate p (rootPosition large p)).val := by
  change p.val (CyclicPositions.zero n (by omega)+rootPosition large p)=zero n large
  rw [CyclicPositions.zero_add]
  exact rootPosition_true large p

theorem rotated_root_position {n : Nat} (large : 2≤n) (p : Permutation n)
    (rooted : Rooted large p.val) (i : Fin n) : rootPosition large (rotate p (-i))=i := by
  apply rootPosition_unique
  change p.val (i+(-i))=zero n large
  rw [CyclicPositions.add_neg]
  exact rooted

def rotation {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) :
    WitnessEquiv (UnrootedCycles adjacent) (RootedCycles large adjacent × Fin n) where
  encode p := (⟨rotate p.val (rootPosition large p.val),rotated_root large p.val,
    rotate_traversal large adjacent p.val p.property _⟩,rootPosition large p.val)
  decode p := ⟨rotate p.1.val (-p.2),rotate_traversal large adjacent p.1.val p.1.property.2 _⟩
  decode_encode p := by
    apply Subtype.ext
    change rotate (rotate p.val (rootPosition large p.val)) (-(rootPosition large p.val))=p.val
    rw [rotate_rotate,CyclicPositions.neg_add,rotate_zero large]
  encode_decode p := by
    have chosen := rotated_root_position large p.1.val p.1.property.1 p.2
    apply Prod.ext
    · apply Subtype.ext
      change rotate (rotate p.1.val (-p.2)) (rootPosition large (rotate p.1.val (-p.2)))=p.1.val
      rw [chosen,rotate_rotate,CyclicPositions.add_neg,rotate_zero large]
    · exact chosen

def reversalTags {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) :
    WitnessEquiv (RootedCycles (by omega) adjacent) (CanonicalCycles large adjacent × Fin 2) :=
  (reversal large adjacent symmetric).trans ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)

def dihedral {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) :
    WitnessEquiv (UnrootedCycles adjacent) (CanonicalCycles large adjacent × Fin (2*n)) :=
  WitnessEquiv.uniformTrans (by omega) (reversalTags large adjacent symmetric) (rotation (by omega) adjacent)

def directedWitnesses {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) :
    WitnessEquiv {p : Permutation n // Valid adjacent true large p} (RootedCycles large adjacent) where
  encode p := ⟨p.val,p.property.1,p.property.2.1⟩
  decode p := ⟨p.val,p.property.1,p.property.2,fun bad => Bool.noConfusion bad⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def canonicalWitnesses {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool) :
    WitnessEquiv {p : Permutation n // Valid adjacent false large p} (CanonicalCycles large adjacent) where
  encode p := ⟨⟨p.val,p.property.1,p.property.2.1⟩,p.property.2.2 rfl⟩
  decode p := ⟨p.val.val,p.val.property.1,p.val.property.2,fun _ => p.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

end NPFormal.TraversalSymmetry
