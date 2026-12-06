module

@[expose] public section

namespace ZC
/-- A machine is a table of rows `(code on 0, code on 1)`, start state 0, and a
beep state. A transition code is `0` (undefined: the machine halts) or
`1 + w + 2*d + 4*q'`: write `w`, move right if `d = 1` and left if `d = 0`, then go to
state `q'`. A state past the end of the table also halts. -/
structure TM where
  table : List (Nat × Nat)
  beep  : Nat
/-- Configuration: state, tape (`true` = 1), head position. -/
structure Conf where
  q    : Nat
  tape : Int → Bool
  head : Int
/-- One step; `none` means the machine has halted. -/
def TM.step (M : TM) (c : Conf) : Option Conf :=
  match M.table[c.q]? with
  | none => none
  | some (c0, c1) =>
    let code := if c.tape c.head then c1 else c0
    if code = 0 then none
    else
      let x := code - 1
      some { q := x / 4
             tape := fun i => if i = c.head then decide (x % 2 = 1) else c.tape i
             head := if (x / 2) % 2 = 1 then c.head + 1 else c.head - 1 }
/-- Configuration after `k` steps from the blank tape (`none` once halted). -/
def TM.conf (M : TM) : Nat → Option Conf
  | 0 => some ⟨0, fun _ => false, 0⟩
  | k + 1 => (M.conf k).bind M.step
/-- The machine halts: some step from the blank tape finds no transition. -/
def Halts (M : TM) : Prop := ∃ k, M.conf k = none
/-- The machine is in its beep state at only finitely many times. -/
def Quasihalts (M : TM) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ c, M.conf k = some c → c.q ≠ M.beep
/-- `p` is prime (core Lean has no `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0
/-- There are infinitely many Mersenne primes `2 ^ p - 1`. -/
def MersennePrimes : Prop := ∀ n, ∃ p, n ≤ p ∧ IsPrime (2 ^ p - 1)
def mersenneMachineRows0 : List (Nat × Nat) := [(8,35),(30,8),(23,15),(19,16),(24,20),(26,4),(29,26),(11,30),(0,39),(41,49),(77,0),(73,49),(53,50),(60,54),(61,67),(59,62),(71,68),(48,72),(77,74),(8,82),(88,82),(35,88)]
/-- `machines/mersenne_native.txt` (22 states, beep state 10, SHA-256 of the
standard text 27d040128694474b8138c9e973889d9ca69db40fdd3b90ea355d699cd0c9d0af). Row q is (code on 0, code on 1). -/
def mersenneMachineTable : List (Nat × Nat) :=
  mersenneMachineRows0
/-- mersenne_native as a machine with its designated beep state. -/
def mersenneMachine : TM := ⟨mersenneMachineTable, 10⟩
end ZC

/-!
# Cryptids: advertised statements

Hand-designed 2-symbol machines for open problems (`cryptids/README.md`). Each table is the literal
file `machines/<name>.txt`; `ZC.Halts`, `ZC.Quasihalts` and the conjectures are defined above, in
core Lean only.
-/

/-- The Mersenne-prime beeper (22 states) beeps infinitely often iff there are infinitely many
Mersenne primes. -/
theorem ZC.mersenne_quasihalts_iff : ZC.Quasihalts ZC.mersenneMachine ↔ ¬ ZC.MersennePrimes := by
  sorry
