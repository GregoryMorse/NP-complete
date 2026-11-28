import NPFormal.ORFamilyBounds
import NPFormal.FiniteModels
import NPFormal.BitCodes
import NPFormal.Composition
namespace NPFormal.ORFamily

def source (n : Nat) (a : Fin n → Bool) : Bool := (List.finRange n).any a

theorem source_positive (n : Nat) (a : Fin n → Bool) : source n a=true ↔ 0<BitCodes.encode n a := by
  induction n with
  | zero => simp [source,BitCodes.encode]
  | succ n ih =>
    have split : source (n+1) a = (source n (fun i => a i.castSucc) || a (Fin.last n)) := by
      simp [source,List.finRange_succ_last,List.any_map,Function.comp_def]
    rw [split]
    cases h : a (Fin.last n) with
    | false => simpa [BitCodes.encode,h] using ih (fun i => a i.castSucc)
    | true =>
      have power := Nat.two_pow_pos n
      simp [BitCodes.encode,h]
      omega

def positiveCodes (n : Nat) : WitnessEquiv {u : Fin (2^n) // 0<u.val} (Fin (2^n-1)) where
  encode u := ⟨u.val.val-1,by have bound:=u.val.isLt;have positive:=u.property;omega⟩
  decode i := ⟨⟨i.val+1,by have bound:=i.isLt;omega⟩,by exact Nat.zero_lt_succ i.val⟩
  decode_encode u := by apply Subtype.ext; apply Fin.ext; have positive:=u.property; change u.val.val-1+1=u.val.val;omega
  encode_decode i := by apply Fin.ext; simp

def indexEquivalence (n : Nat) : WitnessEquiv {a // source n a=true} (Fin (2^n-1)) :=
  (WitnessEquiv.restrict (BitCodes.equivalence n) (fun a => source n a=true)
    (fun u => 0<u.val) (source_positive n)).trans (positiveCodes n)

theorem source_count (n : Nat) : CountCubes.count (source n)=2^n-1 := by
  classical
  have h := witness_count_eq (indexEquivalence n)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (source n)) (finEnumeration (2^n-1))
  simpa [FiniteModels.filterEnumeration_length,finEnumeration,CountCubes.count] using h

theorem difference_squares (a : Nat) : 2^(2*a)-1=(2^a-1)*(2^a+1) := by
  have pos := Nat.two_pow_pos a
  have bound : 2^a ≤ 2^a*2^a := by
    have h:=Nat.mul_le_mul_left (2^a) (show 1 ≤ 2^a by omega)
    simpa using h
  rw [show 2*a=a+a by omega,Nat.pow_add,Nat.mul_add,Nat.sub_mul]
  simp only [Nat.one_mul,Nat.mul_one]
  omega

/-- The inductive even-arity witness step; no exponential model enumeration. -/
def evenIndex (a : Nat) : WitnessEquiv {x // source (2*a) x=true}
    ({x // source a x=true} × Fin (2^a+1)) :=
  (indexEquivalence (2*a)).trans ((WitnessEquiv.finCast (difference_squares a)).trans
    ((WitnessEquiv.finProduct (2^a-1) (2^a+1) (Nat.zero_lt_succ _)).symm.trans
      ((indexEquivalence a).symm.product (WitnessEquiv.refl _))))

def doublingVariables : Nat → Nat
  | 0 => 0
  | t+1 => doublingVariables t+2^t+1

theorem doubling_variables_closed (t : Nat) : doublingVariables t=2^t+t-1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [doublingVariables,ih,Nat.pow_succ]
    have pos:=Nat.two_pow_pos t
    omega
end NPFormal.ORFamily
