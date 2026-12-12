module

@[expose] public section

/-!
# Cryptids: the trusted core

The cryptid machines (`cryptids/`) have their own Challenge (`ChallengeCryptids.lean`), so their
definitions live in the namespace `ZC`. `TM`, `Conf`, `TM.step`, `TM.conf` and `Quasihalts` are
verbatim copies of `ZP/Defs.lean`; `ZP/Cryptid/Bridge.lean` proves the two copies agree.

Two ways for a machine to stop, one per Busy Beaver variant:

* `Halts` (BB): it reaches a configuration with no transition;
* `Quasihalts` (BBB): it is in its beep state only finitely often.

`QuasihaltsAt` is BBB with the beep on one instruction (a state and the symbol it reads) instead
of on a state.
-/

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

/-- Beep transition instead of beep state: the machine is in state `q` reading `b` (about to run that
instruction) at only finitely many times. -/
def QuasihaltsAt (M : TM) (q : Nat) (b : Bool) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ c, M.conf k = some c → ¬ (c.q = q ∧ c.tape c.head = b)

/-- `p` is prime (core Lean has no `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0

end ZC
