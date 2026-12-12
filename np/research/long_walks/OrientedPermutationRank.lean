import NPFormal.GraphMap.PermutationRanks
import NPFormal.TraversalSymmetry
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrientedPermutationRank
open PermutationMatrix (Permutation)
open PermutationRanks (skip tailEntry shorter headTail factorial)

def penultimate (n : Nat) : Fin (n+2) := ⟨n,by omega⟩

def Ordered {n : Nat} (p : Permutation (n+2)) : Prop :=
  (p.val (penultimate n)).val<(p.val (Fin.last (n+1))).val

abbrev Words (n : Nat) := {p : Permutation (n+2) // Ordered p}

theorem skip_lt {n : Nat} (gap : Fin (n+1)) (a b : Fin n) :
    ((skip gap).encode a).val.val<((skip gap).encode b).val.val ↔ a.val<b.val := by
  change (if a.val<gap.val then a.val else a.val+1) <
    (if b.val<gap.val then b.val else b.val+1) ↔ _
  split <;> split <;> omega

theorem shorter_order {n : Nat} (p : Permutation (n+3)) :
    Ordered p ↔ Ordered (shorter p) := by
  have recover (i : Fin (n+2)) : ((skip (p.val 0)).encode ((shorter p).val i)).val=p.val i.succ :=
    congrArg Subtype.val ((skip (p.val 0)).encode_decode (tailEntry p i))
  have a : (penultimate n).succ=penultimate (n+1) := rfl
  have b : (Fin.last (n+1)).succ=Fin.last (n+2) := rfl
  have eq := skip_lt (p.val 0) ((shorter p).val (penultimate n)) ((shorter p).val (Fin.last (n+1)))
  rw [recover,recover,a,b] at eq
  exact eq

def shorten (n : Nat) : WitnessEquiv (Words (n+1)) (Fin (n+3) × Words n) :=
  ((headTail (n+2)).restrict _ (fun x => Ordered x.2) shorter_order).trans {
    encode w := (w.val.1,⟨w.val.2,w.property⟩)
    decode w := ⟨(w.1,w.2.val),w.2.property⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }

def seed : Words 0 := ⟨⟨id,fun _ _ h => h,fun v => ⟨v,rfl⟩⟩,by change 0<1; decide⟩

theorem seed_unique (p : Words 0) : p=seed := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Fin.ext
  have a := (p.val.val (0 : Fin 2)).isLt
  have b := (p.val.val (1 : Fin 2)).isLt
  have ord : (p.val.val (0 : Fin 2)).val<(p.val.val (1 : Fin 2)).val := p.property
  have idx : i.val=0 ∨ i.val=1 := by have hi := i.isLt; omega
  change (p.val.val i).val=i.val
  rcases idx with h|h
  · rw [show i=0 from Fin.ext h]
    change (p.val.val 0).val=0
    omega
  · rw [show i=1 from Fin.ext h]
    change (p.val.val 1).val=1
    omega

/-- Rank the first n positions of a permutation of n+2 labels. The last
    two remaining labels are forced to be ascending. -/
def count : Nat → Nat
  | 0 => 1
  | n+1 => (n+3)*count n

theorem positive (n : Nat) : 0<count n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem twice_count (n : Nat) : count n*2=factorial (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (n+3)*count n*2=(n+3)*factorial (n+2)
    rw [Nat.mul_assoc,ih]

theorem factorial_half (n : Nat) : count n=factorial (n+2)/2 := by
  have h := twice_count n
  omega

def rank : (n : Nat) → WitnessEquiv (Words n) (Fin (count n))
  | 0 => ⟨fun _ => ⟨0,by decide⟩,fun _ => seed,fun p => (seed_unique p).symm,
          fun i => Fin.ext (by have hi := i.isLt; change i.val<1 at hi; change 0=i.val; omega)⟩
  | n+1 => (shorten n).trans (((WitnessEquiv.refl _).product (rank n)).trans
      (WitnessEquiv.finProduct (n+3) (count n) (positive n)))

def swap {n : Nat} (a b i : Fin n) : Fin n := if i=a then b else if i=b then a else i

theorem swap_twice {n : Nat} (a b i : Fin n) : swap a b (swap a b i)=i := by
  by_cases left : i=a
  · subst i
    by_cases same : b=a
    · subst b; simp [swap]
    · simp [swap,same]
  · by_cases right : i=b
    · subst i
      simp [swap,left]
    · simp [swap,left,right]

def swapPositions {n : Nat} (a b : Fin n) : WitnessEquiv (Fin n) (Fin n) :=
  ⟨swap a b,swap a b,swap_twice a b,swap_twice a b⟩

def exchange (n : Nat) : WitnessEquiv (Permutation (n+2)) (Permutation (n+2)) :=
  let e := swapPositions (0 : Fin (n+2)) (penultimate n)
  ⟨fun p => TraversalSymmetry.reindex p e,fun p => TraversalSymmetry.reindex p e,
    fun p => Subtype.ext (funext fun i => congrArg p.val (e.decode_encode i)),
    fun p => Subtype.ext (funext fun i => congrArg p.val (e.encode_decode i))⟩

theorem exchange_order {n : Nat} (p : Permutation (n+2)) :
    (p.val 0).val<(p.val (Fin.last (n+1))).val ↔ Ordered ((exchange n).encode p) := by
  have noLast0 : Fin.last (n+1)≠(0 : Fin (n+2)) := by
    intro eq
    have v := congrArg Fin.val eq
    change n+1=0 at v
    omega
  have noLastMid : Fin.last (n+1)≠penultimate n := by
    intro eq
    have v := congrArg Fin.val eq
    change n+1=n at v
    omega
  have moved : swap (0 : Fin (n+2)) (penultimate n) (penultimate n)=0 := by
    by_cases same : penultimate n=0 <;> simp [swap,same]
  change _ ↔ (p.val (swap 0 (penultimate n) (penultimate n))).val <
    (p.val (swap 0 (penultimate n) (Fin.last (n+1)))).val
  rw [moved]
  simp [swap,noLast0,noLastMid]

def ends (n : Nat) : WitnessEquiv
    {p : Permutation (n+2) // (p.val 0).val<(p.val (Fin.last (n+1))).val}
    (Fin (count n)) :=
  ((exchange n).restrict _ _ exchange_order).trans (rank n)

end NPFormal.OrientedPermutationRank
