import BitThresholdRank
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MemoThresholdRank
open BitThresholdRank (tail Words)

def lookup (row : Array Nat) (k : Nat) : Nat := row[k]?.getD 0

def row : Nat → Array Nat
  | 0 => #[1]
  | n+1 =>
    let prev := row n
    Array.ofFn (fun k : Fin (n+2) => lookup prev k.val + lookup prev (k.val-1))

def fast (n k : Nat) : Nat := lookup (row n) k

theorem tail_zero (n k : Nat) (above : n<k) : tail n k=0 := by
  induction n generalizing k with
  | zero => simp [tail,show k≠0 by omega]
  | succ n ih =>
    rw [tail,ih k (by omega),ih (k-1) (by omega)]

theorem fast_eq (n k : Nat) : fast n k=tail n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    change (Array.ofFn (fun i : Fin (n+2) => fast n i.val + fast n (i.val-1)))[k]?.getD 0=tail (n+1) k
    rw [Array.getElem?_ofFn]
    split
    · simp only [Option.getD_some,ih,tail]
    · exact (tail_zero (n+1) k (by omega)).symm

theorem branch_count (n k : Nat) : fast n k+fast n (k-1)=fast (n+1) k := by
  simp only [fast_eq,tail]

def lazySum {A B C D : Type} (a : Unit → WitnessEquiv A B) (b : Unit → WitnessEquiv C D) :
    WitnessEquiv (Sum A C) (Sum B D) where
  encode
    | .inl w => .inl ((a ()).encode w)
    | .inr w => .inr ((b ()).encode w)
  decode
    | .inl i => .inl ((a ()).decode i)
    | .inr i => .inr ((b ()).decode i)
  decode_encode s := by cases s <;> simp [(a ()).decode_encode,(b ()).decode_encode]
  encode_decode s := by cases s <;> simp [(a ()).encode_decode,(b ()).encode_decode]

def rank : (n k : Nat) → WitnessEquiv (Words n k) (Fin (fast n k))
  | 0,k => (BitThresholdRank.zeroRank k).trans (WitnessEquiv.finCast (fast_eq 0 k).symm)
  | n+1,k => BitThresholdRank.split.trans
      ((lazySum (fun _ => rank n k) (fun _ => rank n (k-1))).trans
        ((BlockRanks.finSum _ _).trans (WitnessEquiv.finCast (branch_count n k))))

end NPFormal.MemoThresholdRank
