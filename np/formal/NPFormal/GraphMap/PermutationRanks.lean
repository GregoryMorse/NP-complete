import NPFormal.GraphMap.CompactMapWitnesses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PermutationRanks
open PermutationMatrix

def insertIndex {n : Nat} (gap : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val<gap.val then i.val else i.val+1,by have h := i.isLt; split <;> omega⟩

def dropIndex {n : Nat} (gap : Fin (n+1)) (i : {j : Fin (n+1) // j≠gap}) : Fin n :=
  ⟨if i.val.val<gap.val then i.val.val else i.val.val-1,by
    have h := i.val.isLt
    have u := gap.isLt
    have diff : i.val.val≠gap.val := fun eq => i.property (Fin.ext eq)
    split <;> omega⟩

def skip {n : Nat} (gap : Fin (n+1)) : WitnessEquiv (Fin n) {i : Fin (n+1) // i≠gap} where
  encode i := ⟨insertIndex gap i,fun eq => by
    have same := congrArg Fin.val eq
    change (if i.val<gap.val then i.val else i.val+1)=gap.val at same
    split at same <;> omega⟩
  decode := dropIndex gap
  decode_encode i := by
    apply Fin.ext
    by_cases lt : i.val<gap.val
    · simp [insertIndex,dropIndex,lt]
    · have large : ¬i.val+1<gap.val := by omega
      simp [insertIndex,dropIndex,lt,large]
  encode_decode i := by
    apply Subtype.ext
    apply Fin.ext
    by_cases lt : i.val.val<gap.val
    · simp [insertIndex,dropIndex,lt]
    · have diff : i.val.val≠gap.val := fun eq => i.property (Fin.ext eq)
      have large : ¬i.val.val-1<gap.val := by omega
      simp [insertIndex,dropIndex,lt,large]
      omega

def tailEntry {n : Nat} (p : Permutation (n+1)) (i : Fin n) :
    {j : Fin (n+1) // j≠p.val 0} :=
  ⟨p.val i.succ,fun same => by
    have impossible := congrArg Fin.val (p.property.1 i.succ 0 same)
    simp at impossible⟩

def shorter {n : Nat} (p : Permutation (n+1)) : Permutation n := by
  let codec := skip (p.val 0)
  let tail := fun i => codec.decode (tailEntry p i)
  have injective : ∀ a b,tail a=tail b → a=b := by
    intro a b same
    have lifted := codec.symm.encode_injective same
    have entry := congrArg Subtype.val lifted
    have parent := p.property.1 a.succ b.succ entry
    apply Fin.ext
    have indices := congrArg Fin.val parent
    simp only [Fin.val_succ] at indices
    omega
  exact ⟨tail,injective,CompactMapWitnesses.endomap_surjective n tail injective⟩

def lengthen {n : Nat} (head : Fin (n+1)) (tail : Permutation n) : Permutation (n+1) := by
  let codec := skip head
  let next := fun i => (codec.encode (tail.val i)).val
  let order : Fin (n+1) → Fin (n+1) := Fin.cases head next
  have injective : ∀ a b,order a=order b → a=b := by
    intro a b eq
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · next j =>
      exact False.elim ((codec.encode (tail.val j)).property eq.symm)
    · next i =>
      exact False.elim ((codec.encode (tail.val i)).property eq)
    · next i j =>
      have same : codec.encode (tail.val i)=codec.encode (tail.val j) := Subtype.ext eq
      exact congrArg Fin.succ (tail.property.1 i j (codec.encode_injective same))
  exact ⟨order,injective,CompactMapWitnesses.endomap_surjective (n+1) order injective⟩

def headTail (n : Nat) : WitnessEquiv (Permutation (n+1)) (Fin (n+1) × Permutation n) where
  encode p := (p.val 0,shorter p)
  decode p := lengthen p.1 p.2
  decode_encode p := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases
    · rfl
    · next i =>
      exact congrArg Subtype.val ((skip (p.val 0)).encode_decode (tailEntry p i))
  encode_decode p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      exact (skip p.1).decode_encode (p.2.val i)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem positive (n : Nat) : 0<factorial n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem strict {n : Nat} (large : 1<n) : 1<factorial n := by
  cases n with
  | zero => omega
  | succ n =>
    have each := positive n
    change 1<(n+1)*factorial n
    have bound := Nat.mul_le_mul_left (n+1) (show 1≤factorial n from each)
    simp only [Nat.mul_one] at bound
    omega

def blank : Permutation 0 := ⟨Fin.elim0,fun a => Fin.elim0 a,fun a => Fin.elim0 a⟩

def rank : (n : Nat) → WitnessEquiv (Permutation n) (Fin (factorial n))
  | 0 => ⟨fun _ => (0 : Fin 1),fun _ => blank,
      fun p => Subtype.ext (funext (fun i => Fin.elim0 i)),
      fun k => Fin.ext (by have fit := k.isLt; change k.val<1 at fit; omega)⟩
  | n+1 => (headTail n).trans
      (((WitnessEquiv.refl _).product (rank n)).trans
        (WitnessEquiv.finProduct (n+1) (factorial n) (positive n)))

end NPFormal.PermutationRanks
