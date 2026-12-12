module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- The state `k` steps from the blank tape (`none` once halted). -/
def TM.stateAt (M : TM) (k : Nat) : Option Nat := (M.conf k).map (·.q)

/-- The number of times strictly between `i` and `j` at which the machine is in its beep state. -/
def TM.beepsBetween (M : TM) (i j : Nat) : Nat :=
  ((List.range (j - i - 1)).filter fun t => M.stateAt (i + 1 + t) == some M.beep).length

/-- BBBB: a machine with a beep state and a boop state outputs, at each boop, the number of beeps
since the previous boop. It pseudoquasihalts iff some output recurs forever: arbitrarily late
there are consecutive boops with exactly `v` beeps between them. -/
def Pseudoquasihalts (M : TM) (boop : Nat) : Prop :=
  ∃ v, ∀ N, ∃ i j, N ≤ i ∧ i < j ∧ M.stateAt i = some boop ∧ M.stateAt j = some boop ∧
    (∀ k, i < k → k < j → M.stateAt k ≠ some boop) ∧ M.beepsBetween i j = v

/-- The instruction about to run `k` steps from the blank tape: its state and the symbol read
(`none` once halted). -/
def TM.instrAt (M : TM) (k : Nat) : Option (Nat × Bool) := (M.conf k).map fun c => (c.q, c.tape c.head)

/-- BBBB with a beep transition and a boop transition, each an instruction `(state, symbol read)`:
at each boop the machine outputs the number of beeps since the previous boop, and it
pseudoquasihalts iff some output recurs forever. -/
def PseudoquasihaltsAt (M : TM) (beep boop : Nat × Bool) : Prop :=
  ∃ v, ∀ N, ∃ i j, N ≤ i ∧ i < j ∧ M.instrAt i = some boop ∧ M.instrAt j = some boop ∧
    (∀ k, i < k → k < j → M.instrAt k ≠ some boop) ∧
    ((List.range (j - i - 1)).filter fun t => M.instrAt (i + 1 + t) == some beep).length = v

open Classical in
/-- The radical of `n`: the product of the distinct primes dividing it. -/
noncomputable def rad (n : Nat) : Nat :=
  ((List.range (n + 1)).map fun p => if IsPrime p ∧ n % p = 0 then p else 1).foldl (· * ·) 1

/-- The abc conjecture: for every `ε = 1 / n` only finitely many coprime `a + b = c` have
`c > rad(abc)^(1 + ε)`, that is `c^n > rad(abc)^(n + 1)`; only finitely many, as a bound on `c`. -/
def ABC : Prop :=
  ∀ n, 1 ≤ n → ∃ C, ∀ a b, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 →
    rad (a * b * (a + b)) ^ (n + 1) < (a + b) ^ n → a + b ≤ C

end ZC
