module

public import ZP.Cryptid.AllDefs
public import ZP.CompileHalt

@[expose] public section

/-!
# The cryptid definitions agree with the project's

`ZC.TM`, `ZC.TM.conf`, … are verbatim copies of `ZP.TM`, `ZP.TM.conf`, … (`ZP/Cryptid/Defs.lean`),
so a cryptid machine runs exactly as its `ZP` image, and the whole `ZP` development (`ZP/Compile.lean`,
`ZP/TwinTM.lean`, …) applies to it.
-/

namespace ZC

def TM.toZP (M : TM) : ZP.TM := ⟨M.table, M.beep⟩
def Conf.toZP (c : Conf) : ZP.Conf := ⟨c.q, c.tape, c.head⟩

theorem step_toZP (M : TM) (c : Conf) : (M.step c).map Conf.toZP = M.toZP.step c.toZP := by
  obtain ⟨q, tape, head⟩ := c
  unfold TM.step ZP.TM.step TM.toZP Conf.toZP
  dsimp only
  cases M.table[q]? with
  | none => rfl
  | some p =>
    obtain ⟨c0, c1⟩ := p
    dsimp only
    by_cases h : tape head = true <;> by_cases h0 : c0 = 0 <;> by_cases h1 : c1 = 0 <;>
      simp [h, h0, h1]

theorem conf_toZP (M : TM) (k : Nat) : (M.conf k).map Conf.toZP = M.toZP.conf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((M.conf k).bind M.step).map Conf.toZP = (M.toZP.conf k).bind M.toZP.step
    rw [← ih]
    cases M.conf k with
    | none => rfl
    | some c => exact step_toZP M c

theorem halts_iff (M : TM) : Halts M ↔ ZP.Halts M.toZP := by
  unfold Halts ZP.Halts
  refine exists_congr fun k => ?_
  rw [← conf_toZP]
  cases M.conf k <;> simp

theorem quasihalts_iff (M : TM) : Quasihalts M ↔ ZP.Quasihalts M.toZP := by
  unfold Quasihalts ZP.Quasihalts
  refine exists_congr fun N => forall_congr' fun k => forall_congr' fun _ => ?_
  rw [← conf_toZP]
  cases M.conf k with
  | none => simp
  | some c =>
    constructor
    · intro h c' hc'
      cases hc'
      exact h c rfl
    · intro h c' hc'
      cases hc'
      exact h c.toZP rfl

theorem isPrime_iff (p : Nat) : IsPrime p ↔ ZP.IsPrime p := Iff.rfl

end ZC
