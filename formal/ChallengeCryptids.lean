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
/-- Decimal digits of `x`, least significant first (`[]` for `0`), with fuel `f`. -/
def digitsF : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x % 10 :: digitsF f (x / 10)
/-- Decimal digits of `x`, least significant first (fuel `x` suffices, as `x / 10 < x`). -/
def digits (x : Nat) : List Nat := digitsF x x
/-- The number with decimal digits `ds`, least significant first. -/
def ofDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * ofDigits ds
/-- One reverse-and-add step: `x + rev x`. -/
def revAdd (x : Nat) : Nat := x + ofDigits (digits x).reverse
/-- `x` after `n` reverse-and-add steps. -/
def revAddIter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => revAddIter n (revAdd x)
/-- 196 is a Lychrel number: no number on its reverse-and-add trajectory (196 itself included)
is a palindrome. -/
def Lychrel196 : Prop := ∀ n, digits (revAddIter n 196) ≠ (digits (revAddIter n 196)).reverse
def mersenneMachineRows0 : List (Nat × Nat) := [(8,35),(30,8),(23,15),(19,16),(24,20),(26,4),(29,26),(11,30),(0,39),(41,49),(77,0),(73,49),(53,50),(60,54),(61,67),(59,62),(71,68),(48,72),(77,74),(8,82),(88,82),(35,88)]
/-- `machines/mersenne_native.txt` (22 states, beep state 10, SHA-256 of the
standard text 27d040128694474b8138c9e973889d9ca69db40fdd3b90ea355d699cd0c9d0af). Row q is (code on 0, code on 1). -/
def mersenneMachineTable : List (Nat × Nat) :=
  mersenneMachineRows0
/-- mersenne_native as a machine with its designated beep state. -/
def mersenneMachine : TM := ⟨mersenneMachineTable, 10⟩
def lychrelMachineRows0 : List (Nat × Nat) := [(492,507),(193,198),(201,510),(553,206),(211,492),(0,492),(215,220),(239,244),(388,222),(412,566),(263,184),(311,188),(323,192),(484,338),(252,342),(256,346),(260,350),(268,354),(272,358),(276,362),(280,366),(284,370),(288,374),(292,378),(296,386),(133,392),(393,398),(403,264),(407,228),(304,411),(413,418),(1,562)]
def lychrelMachineRows1 : List (Nat × Nat) := [(47,422),(507,426),(431,436),(308,438),(316,442),(447,452),(455,460),(323,464),(467,472),(467,464),(475,480),(483,488),(483,480),(320,140),(328,43),(332,172),(491,6),(5,6),(495,10),(13,14),(84,24),(497,28),(27,28),(561,34),(229,227),(229,234),(336,10),(501,32),(31,32),(510,48),(64,0),(68,0)]
def lychrelMachineRows2 : List (Nat × Nat) := [(44,0),(72,156),(76,0),(80,0),(88,0),(52,0),(92,0),(96,0),(100,0),(520,0),(120,0),(144,0),(48,0),(148,32),(184,0),(112,0),(188,168),(116,0),(164,0),(36,0),(508,66),(383,62),(383,520),(383,70),(383,74),(383,78),(383,82),(383,86),(383,90),(383,94),(383,58),(97,384)]
def lychrelMachineRows3 : List (Nat × Nat) := [(40,9),(104,0),(523,528),(105,106),(514,152),(192,120),(56,112),(531,535),(121,122),(129,130),(133,134),(538,140),(139,140),(145,142),(543,142),(546,152),(151,152),(550,156),(155,156),(159,160),(172,164),(163,559),(236,180),(171,172),(60,176),(175,515),(19,51),(28,0),(33,0),(37,0),(247,544),(9,10)]
def lychrelMachineRows4 : List (Nat × Nat) := [(105,6),(300,4),(519,104),(558,553),(562,0),(566,0),(130,0),(340,116),(54,0),(142,0),(496,14),(5,106),(125,394),(121,508)]
/-- `machines/lychrel196_native.txt` (142 states, no beep state, SHA-256 of the
standard text d25953fa0a08fcec648d6c96cee3f079535b0c8b797da3b2ee00af07537515a7). Row q is (code on 0, code on 1). -/
def lychrelMachineTable : List (Nat × Nat) :=
  lychrelMachineRows0 ++
  lychrelMachineRows1 ++
  lychrelMachineRows2 ++
  lychrelMachineRows3 ++
  lychrelMachineRows4
/-- lychrel196_native as a machine (its beep field is unused). -/
def lychrelMachine : TM := ⟨lychrelMachineTable, 142⟩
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

/-- The 196 machine (142 states) halts iff 196 is not a Lychrel number: some number on 196's
reverse-and-add trajectory is a palindrome. -/
theorem ZC.lychrel_halts_iff : ZC.Halts ZC.lychrelMachine ↔ ¬ ZC.Lychrel196 := by
  sorry
