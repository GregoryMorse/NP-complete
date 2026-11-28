import NPFormal.TemplateBridge
import Init.Data.Nat.Bitwise.Lemmas
set_option linter.unusedSimpArgs false

namespace NPFormal.BitCodes
open TemplateBridge

def encode : (n : Nat) → (Fin n → Bool) → Nat
  | 0,_ => 0
  | n+1,a => encode n (fun i => a i.castSucc) + if a (Fin.last n) then 2^n else 0

theorem encode_lt (n : Nat) (a : Fin n → Bool) : encode n a < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => a i.castSucc)
    simp only [encode,Nat.pow_succ]
    split <;> omega

theorem decode_encode (n : Nat) (a : Fin n → Bool) : world n (encode n a) = a := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have h := ih (fun i => a i.castSucc)
    have bound := encode_lt n (fun i => a i.castSucc)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (encode (n+1) a).testBit n = a (Fin.last n)
      cases hb : a (Fin.last n) <;> simp only [encode,hb,↓reduceIte,Nat.add_zero]
      · exact Nat.testBit_lt_two_pow bound
      · rw [Nat.add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow bound]
        rfl
    · have hj := congrFun h j
      change (encode (n+1) a).testBit j.val = a j.castSucc
      cases hb : a (Fin.last n) <;> simp only [encode,hb,↓reduceIte,Nat.add_zero]
      · exact hj
      · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt j.isLt]
        exact hj

theorem world_injective (n : Nat) (u v : Fin (2^n))
    (same : world n u.val = world n v.val) : u = v := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun same ⟨i,hi⟩
  · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.isLt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt le)]

def equivalence (n : Nat) : WitnessEquiv (Fin n → Bool) (Fin (2^n)) where
  encode a := ⟨encode n a,encode_lt n a⟩
  decode u := world n u.val
  decode_encode := decode_encode n
  encode_decode u := world_injective n _ _ (decode_encode n (world n u.val))

theorem encoded_bit {n : Nat} (a : Fin n → Bool) (i : Fin n) :
    (encode n a).testBit i.val=a i := congrFun (decode_encode n a) i

theorem encode_world (n u : Nat) (small : u<2^n) : encode n (world n u)=u :=
  congrArg Fin.val ((equivalence n).encode_decode ⟨u,small⟩)

theorem encoded_high_bit {n : Nat} (a : Fin n → Bool) (i : Nat) (high : n≤i) :
    (encode n a).testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encode_lt n a)
    (Nat.pow_le_pow_right (by decide) high))

end NPFormal.BitCodes
