import NPFormal.CanonicalColumns
import NPFormal.Composition

/- Little-endian rank arithmetic for block positions and appended free bits. -/

namespace NPFormal.LaminarRadix

@[simp] theorem cast_encode_value {a b : Nat} (same : a = b) (i : Fin a) :
    ((WitnessEquiv.finCast same).encode i).val = i.val := by cases same; rfl

@[simp] theorem cast_decode_value {a b : Nat} (same : a = b) (i : Fin b) :
    ((WitnessEquiv.finCast same).decode i).val = i.val := by cases same; rfl

def boolDigit : WitnessEquiv Bool (Fin 2) where
  encode b := ⟨if b then 1 else 0, by cases b <;> decide⟩
  decode i := i.val == 1
  decode_encode b := by cases b <;> rfl
  encode_decode i := by
    apply Fin.ext
    have le := i.isLt
    have options : i.val = 0 ∨ i.val = 1 := by omega
    rcases options with zero | one
    · simp [zero]
    · simp [one]

def wordValue : (free : Nat) → (Fin free → Bool) → Nat
  | 0, _ => 0
  | n+1, w =>
    (if w (Fin.last n) then 2^n else 0) + wordValue n (fun i => w i.castSucc)

def freeCode : (free : Nat) → WitnessEquiv (Fin free → Bool) (Fin (2^free))
  | 0 =>
    { encode := fun _ => ⟨0, by decide⟩
      decode := fun _ => Fin.elim0
      decode_encode := fun w => funext (fun i => i.elim0)
      encode_decode := fun i => Fin.ext (by have bound := i.isLt; omega) }
  | n+1 =>
    (CanonicalColumns.appendBit n).symm.trans
      ((boolDigit.product (freeCode n)).trans
        ((WitnessEquiv.finProduct 2 (2^n) (Nat.two_pow_pos _)).trans
          (WitnessEquiv.finCast (by simp [Nat.pow_succ, Nat.mul_comm]))))

theorem freeCode_value (free : Nat) (word : Fin free → Bool) :
    ((freeCode free).encode word).val = wordValue free word := by
  induction free with
  | zero => rfl
  | succ n ih =>
    simp only [freeCode, WitnessEquiv.trans, WitnessEquiv.product, WitnessEquiv.symm,
      cast_encode_value, CanonicalColumns.appendBit, WitnessEquiv.finProduct, wordValue]
    rw [ih]
    cases last : word (Fin.last n) <;> simp [boolDigit]

def readWord : (free : Nat) → Nat → Fin free → Bool
  | 0, _, i => i.elim0
  | n+1, ordinal, i =>
    Fin.lastCases (ordinal / 2^n == 1) (readWord n (ordinal % 2^n)) i

theorem freeCode_reads_word (free : Nat) (rank : Fin (2^free)) :
    (freeCode free).decode rank = readWord free rank.val := by
  induction free with
  | zero => rfl
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [freeCode, WitnessEquiv.trans, WitnessEquiv.product, WitnessEquiv.symm,
        CanonicalColumns.appendBit, WitnessEquiv.finProduct, boolDigit, readWord]
    · simp [freeCode, WitnessEquiv.trans, WitnessEquiv.product, WitnessEquiv.symm,
        CanonicalColumns.appendBit, WitnessEquiv.finProduct, readWord, ih]

def packSum {free : Nat} (word : Fin free → Bool) : Nat :=
  ((List.finRange free).map fun i => if word i then 2^i.val else 0).sum

theorem packSum_eq_wordValue (free : Nat) (word : Fin free → Bool) :
    packSum word = wordValue free word := by
  induction free with
  | zero => rfl
  | succ n ih =>
    rw [packSum, List.finRange_succ_last, List.map_append, List.map_map, List.sum_append,
      wordValue, Nat.add_comm]
    simpa [packSum, Function.comp_def] using ih (fun i => word i.castSucc)

theorem readWord_is_testBit (free ordinal : Nat) (fits : ordinal < 2^free)
    (i : Fin free) : readWord free ordinal i = ordinal.testBit i.val := by
  induction free generalizing ordinal with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have quot : ordinal / 2^n < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by
          simpa [Nat.pow_succ, Nat.mul_comm] using fits)
      simp [readWord, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt quot]
      exact Bool.eq_iff_iff.mpr (by simp)
    · simp [readWord, ih (ordinal % 2^n) (Nat.mod_lt _ (Nat.two_pow_pos n)) j, j.isLt]

/-- Pack and test bits directly using the proved little-endian interpretation. -/
def packedFreeCode (free : Nat) : WitnessEquiv (Fin free → Bool) (Fin (2^free)) where
  encode word := ⟨packSum word, by
    simpa only [packSum_eq_wordValue, freeCode_value] using ((freeCode free).encode word).isLt⟩
  decode rank i := rank.val.testBit i.val
  decode_encode word := by
    funext i
    change (packSum word).testBit i.val = word i
    rw [← readWord_is_testBit free _ (by
      simpa only [packSum_eq_wordValue, freeCode_value] using ((freeCode free).encode word).isLt),
      packSum_eq_wordValue, ← freeCode_value free word, ← freeCode_reads_word]
    exact congrFun ((freeCode free).decode_encode word) i
  encode_decode rank := by
    apply Fin.ext
    change packSum (fun i : Fin free => rank.val.testBit i.val) = rank.val
    rw [packSum_eq_wordValue]
    have read : (fun i : Fin free => rank.val.testBit i.val) = readWord free rank.val :=
      funext (fun i => (readWord_is_testBit free rank.val rank.isLt i).symm)
    rw [read]
    rw [← freeCode_reads_word free rank, ← freeCode_value, WitnessEquiv.encode_decode]

def Digits (free : Nat) : List Nat → Type
  | [] => Fin free → Bool
  | radix :: rest => Fin radix × Digits free rest

def capacity (free : Nat) : List Nat → Nat
  | [] => 2^free
  | radix :: rest => radix * capacity free rest

theorem capacity_product (free : Nat) (radices : List Nat) :
    capacity free radices = radices.prod * 2^free := by
  induction radices with
  | nil => simp [capacity]
  | cons radix rest ih => simp [capacity, ih, Nat.mul_assoc]

def digitValue (free : Nat) : (sizes : List Nat) → Digits free sizes → Nat
  | [], word => wordValue free word
  | size :: more, pair => pair.1.val + size * digitValue free more pair.2

private def exchange (A B : Type) : WitnessEquiv (A × B) (B × A) where
  encode p := (p.2, p.1)
  decode p := (p.2, p.1)
  decode_encode _ := rfl
  encode_decode _ := rfl

def mixedCode (free : Nat) : (sizes : List Nat) → (∀ k ∈ sizes, 0 < k) →
    WitnessEquiv (Digits free sizes) (Fin (capacity free sizes))
  | [], _ => packedFreeCode free
  | size :: more, live =>
    (exchange (Fin size) (Digits free more)).trans
      (((mixedCode free more (fun k member => live k (by simp [member]))).product
        (WitnessEquiv.refl (Fin size))).trans
        ((WitnessEquiv.finProduct (capacity free more) size (live size (by simp))).trans
          (WitnessEquiv.finCast (Nat.mul_comm _ _))))

theorem mixedCode_value (free : Nat) (sizes : List Nat) (live : ∀ k ∈ sizes, 0 < k)
    (input : Digits free sizes) : ((mixedCode free sizes live).encode input).val =
      digitValue free sizes input := by
  induction sizes with
  | nil => exact packSum_eq_wordValue free input
  | cons size more ih =>
    simp only [mixedCode, exchange, WitnessEquiv.trans, WitnessEquiv.product, WitnessEquiv.refl,
      capacity, cast_encode_value, WitnessEquiv.finProduct, digitValue]
    rw [ih]
    rw [Nat.mul_comm, Nat.add_comm]
    rfl

/-- The first block consumes the least-significant digit, as in Python's divmod loop. -/
theorem mixedCode_low_digit (free radix : Nat) (sizes : List Nat)
    (positive : ∀ k ∈ radix :: sizes, 0 < k) (rank : Fin (capacity free (radix :: sizes))) :
    ((mixedCode free (radix :: sizes) positive).decode rank).1.val = rank.val % radix := by
  simp [mixedCode, capacity, exchange, WitnessEquiv.trans, WitnessEquiv.product, WitnessEquiv.refl,
    WitnessEquiv.finProduct]

theorem mixedCode_high_rank (free radix : Nat) (sizes : List Nat)
    (positive : ∀ k ∈ radix :: sizes, 0 < k) (rank : Fin (capacity free (radix :: sizes))) :
    ((mixedCode free sizes (fun k member => positive k (by simp [member]))).encode
      (((mixedCode free (radix :: sizes) positive).decode rank).2)).val = rank.val / radix := by
  simp [mixedCode, capacity, exchange, WitnessEquiv.trans, WitnessEquiv.product, WitnessEquiv.refl,
    WitnessEquiv.finProduct, WitnessEquiv.encode_decode]

end NPFormal.LaminarRadix
