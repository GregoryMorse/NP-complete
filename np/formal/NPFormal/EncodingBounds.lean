import NPFormal.CompilerBounds
import NPFormal.CanonicalColumns
set_option linter.unusedSimpArgs false

/-! A declared-variable unary header prevents unused variables from disappearing
from the counted instance representation. These are serialization and witness-
length proofs, not a Turing-machine running-time assertion. Elementary codec
size recurrences follow the reviewed Palomar SATBounds source. -/

namespace NPFormal.EncodingBounds
open Complexity.SAT
open FlatCompiler

def encode (inst : Nat × Complexity.SAT.CNF) : List Bool :=
  writeNat inst.1 ++ Complexity.SAT.encode inst.2

def decode (bits : List Bool) : Option (Nat × Complexity.SAT.CNF) := do
  let (n,rest) ← readNat bits
  let cs ← Complexity.SAT.decode rest
  pure (n,cs)

theorem decode_encode (inst : Nat × Complexity.SAT.CNF) : decode (encode inst) = some inst := by
  cases inst with
  | mk n cs => simp [decode,encode]

theorem encode_injective (a b : Nat × Complexity.SAT.CNF) (h : encode a = encode b) : a = b := by
  have he := congrArg decode h
  simpa [decode_encode] using he

@[simp] theorem writeNat_length (n : Nat) : (writeNat n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [writeNat,ih,Nat.add_assoc]

theorem literal_length (l : Complexity.SAT.Literal) : (encodeLiteral l).length = l.var+2 := by
  simp [encodeLiteral,Nat.add_assoc]

theorem clause_cons_length (l : Complexity.SAT.Literal) (c : Clause) :
    (encodeClause (l::c)).length = l.var+3+(encodeClause c).length := by
  simp [encodeClause,writeList,writeValues,literal_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega

theorem formula_cons_length (c : Clause) (cs : Complexity.SAT.CNF) :
    (Complexity.SAT.encode (c::cs)).length = (encodeClause c).length+1+(Complexity.SAT.encode cs).length := by
  simp [Complexity.SAT.encode,writeList,writeValues,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega

theorem clause_lower (c : Clause) : c.length+1 ≤ (encodeClause c).length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l c ih => rw [clause_cons_length]; simp only [List.length_cons]; omega

theorem formula_lower (cs : Complexity.SAT.CNF) :
    cs.length + literals cs + 1 ≤ (Complexity.SAT.encode cs).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have hc := clause_lower c
    rw [formula_cons_length]
    simp only [List.length_cons,literals,List.map_cons,List.sum_cons] at *
    omega

/-- Every complete assignment has length at most the encoded instance length. -/
theorem witness_length (inst : Nat × Complexity.SAT.CNF) : inst.1 ≤ (encode inst).length := by
  simp [encode] <;> omega

theorem declared_lower (n : Nat) (cs : Complexity.SAT.CNF) :
    n + cs.length + literals cs + 2 ≤ (encode (n,cs)).length := by
  have hl := formula_lower cs
  simp only [encode,List.length_append,writeNat_length]
  omega

theorem clause_upper (n : Nat) (c : Clause) (h : ∀ l ∈ c, l.var < n) :
    (encodeClause c).length ≤ (n+2)*c.length+1 := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l c ih =>
    have hl := h l (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    rw [clause_cons_length]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem three_upper (n : Nat) (cs : Complexity.SAT.CNF) (h : Below n cs)
    (width : ∀ c ∈ cs, c.length ≤ 3) :
    (Complexity.SAT.encode cs).length ≤ (3*n+8)*cs.length+1 := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have hr := ih (fun d hd => h d (by simp [hd])) (fun d hd => width d (by simp [hd]))
    have hc := clause_upper n c (h c (by simp))
    have hm := Nat.mul_le_mul_left (n+2) (width c (by simp))
    rw [formula_cons_length]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- The concrete flattened prefix output has polynomial bit size in the
declared input encoding, with unused variables, signs and empty clauses kept. -/
theorem compiled_polynomial_size (f : NPFormal.CNF) :
    (encode (output f)).length ≤ 32*((encode (f.n,PalomarBridge.formula f)).length+1)^2 := by
  let cs := PalomarBridge.formula f
  let size := (encode (f.n,cs)).length
  let t := size+1
  have source := declared_lower f.n cs
  have aux := auxiliaries_le_literals cs
  have hp := output_parameters f
  have hn : (output f).1 ≤ size := by change f.n+auxiliaries cs ≤ size; omega
  have hm : (output f).2.length ≤ 3*size := by
    change (formula f.n cs).length ≤ 3*size
    rw [(formula_sizes f.n cs).2.1]
    omega
  have encoded := three_upper (output f).1 (output f).2 hp.2.2.2.2 hp.2.2.2.1
  have coeff : 3*(output f).1+8 ≤ 8*t := by dsimp [t]; omega
  have count : (output f).2.length ≤ 3*t := by dsimp [t]; omega
  have mult := Nat.mul_le_mul coeff count
  have prod : (8*t)*(3*t) = 24*(t*t) := by ac_rfl
  rw [prod] at mult
  have ht : 1 ≤ t := by dsimp [t]; omega
  have square : t ≤ t*t := by simpa using Nat.mul_le_mul_left t ht
  change (encode (output f)).length ≤ 32*(t^2)
  simp only [encode,List.length_append,writeNat_length]
  rw [Nat.pow_two]
  dsimp [t] at *
  omega

def modelCount (n : Nat) (cs : Complexity.SAT.CNF) : Nat :=
  ((CanonicalColumns.columns n).values.filter
    (fun a => evalCNF (PalomarBridge.extend a) cs)).length

theorem modelCount_bound (n : Nat) (cs : Complexity.SAT.CNF) : modelCount n cs ≤ 2^n := by
  have h := List.length_filter_le (fun a => evalCNF (PalomarBridge.extend a) cs) (CanonicalColumns.columns n).values
  simpa [modelCount,CanonicalColumns.columns_length] using h

theorem empty_formula_count (n : Nat) : modelCount n [] = 2^n := by
  change (((CanonicalColumns.columns n).values).filter (fun _ => true)).length = 2^n
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  exact CanonicalColumns.columns_length n

end NPFormal.EncodingBounds
