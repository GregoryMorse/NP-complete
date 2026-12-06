module

public import ZP.BinRun
public import ZP.Cryptid.Bridge

@[expose] public section

/-!
# Mersenne primes: `Quasihalts mersenneMachine ↔ ¬ MersennePrimes`

The machine (`cryptids/mersenne.py`, 22 states) is the twin-prime beeper's trial-division walk
(`ZP/TwinRound.lean`, whose walk lemmas are repeated here with this machine's state numbers) with a
check for `d ∣ m` only and a rebuild that doubles the block of `m + 1` ones, so the candidates are
`m = 3, 7, 15, … = 2 ^ (n + 2) - 1`.

States: 0 C5, 1 C1, 2 D1, 3 D2, 4 D3, 5 D4, 6 D5, 7 D6, 8 G1, 9 G2, 10 BP (beep), 11 B, 12 Y1,
13 Y2, 14 A, 15 W, 16 Z1, 17 Z2, 18 V, 19 X1, 20 H0, 21 H1.
-/

namespace ZP
namespace Mers

open BR

abbrev MM : TM := ZC.mersenneMachine.toZP

theorem mR {q q' : Nat} {b w : Bool} (L R : BS) (hq : q ≠ MM.beep)
    (h : MM.act q b = some (q', w.toNat, 1)) : Rp MM ⟨q, L, bcons b R⟩ ⟨q', bcons w L, R⟩ :=
  tR L R hq h

theorem mL {q q' : Nat} {b w : Bool} (a : Bool) (L R : BS) (hq : q ≠ MM.beep)
    (h : MM.act q b = some (q', w.toNat, 0)) :
    Rp MM ⟨q, bcons a L, bcons b R⟩ ⟨q', L, bcons a (bcons w R)⟩ :=
  tL a L R hq h

theorem sR {q : Nat} (hq : q ≠ MM.beep) (h : MM.act q true = some (q, 1, 1)) (n : Nat) (L R : BS) :
    Rn MM ⟨q, L, bo n R⟩ ⟨q, bo n L, R⟩ := scanR hq h n L R

theorem sL {q : Nat} (hq : q ≠ MM.beep) (h : MM.act q true = some (q, 1, 0)) (n : Nat) (L R : BS) :
    Rn MM ⟨q, bo n L, bcons true R⟩ ⟨q, L, bcons true (bo n R)⟩ := scanL hq h n L R

/-! ## The walk (as in `ZP/TwinRound.lean`) -/

/-- The left part of the tape: `e` ones, the hole, `c` ones, then the blank. -/
def Dl (e c : Nat) : BS := bo e (bcons false (bo c bblank))

/-- Y2 sweeps left over `k` ones plus the one it stands on, then fills the hole. -/
theorem y2sweep (k : Nat) (X R : BS) :
    Rn MM ⟨13, bo k (bcons false X), bcons true R⟩ ⟨14, bcons true X, bo (k + 1) R⟩ := by
  have h1 := sL (q := 13) (by decide) (by decide) k (bcons false X) R
  have h2 := mL (q := 13) (q' := 13) (b := true) (w := true) false X (bo k R) (by decide) (by decide)
  have h3 := mR (q := 13) (q' := 14) (b := false) (w := true) X (bcons true (bo k R)) (by decide) (by decide)
  exact (h1.tr (h2.tr' h3.rn))

theorem y1A (e c : Nat) (Rr : BS) :
    Rn MM ⟨12, Dl e c, bcons false Rr⟩ ⟨14, bo (c + 1) bblank, bo e (bcons false Rr)⟩ := by
  cases e with
  | zero =>
    have h1 := mL (q := 12) (q' := 13) (b := false) (w := false) false (bo c bblank) Rr
      (by decide) (by decide)
    have h2 := mR (q := 13) (q' := 14) (b := false) (w := true) (bo c bblank) (bcons false Rr)
      (by decide) (by decide)
    exact h1.tr' h2.rn
  | succ k =>
    have h1 := mL (q := 12) (q' := 13) (b := false) (w := false) true
      (bo k (bcons false (bo c bblank))) Rr (by decide) (by decide)
    have h2 := y2sweep k (bo c bblank) (bcons false Rr)
    exact h1.tr' h2

theorem zt (k : Nat) (X : BS) (j : Nat) (rest : BS) :
    Rn MM ⟨16, bcons false X, bo k (bcons false (bo j (bcons false rest)))⟩
      ⟨11, bo (j + 1) (bcons false (bo k (bcons false X))), rest⟩ := by
  have h1 := sR (q := 16) (by decide) (by decide) k (bcons false X) (bcons false (bo j (bcons false rest)))
  have h2 := mR (q := 16) (q' := 17) (b := false) (w := false) (bo k (bcons false X))
    (bo j (bcons false rest)) (by decide) (by decide)
  have h3 := sR (q := 17) (by decide) (by decide) j (bcons false (bo k (bcons false X))) (bcons false rest)
  have h4 := mR (q := 17) (q' := 11) (b := false) (w := true) (bo j (bcons false (bo k (bcons false X))))
    rest (by decide) (by decide)
  exact h1.tr (h2.tr' (h3.tr h4.rn))

theorem wA (k c j : Nat) (rest : BS) :
    Rn MM ⟨14, bo (c + 1) bblank, bo (k + 1) (bcons false (bo j (bcons false rest)))⟩
      ⟨11, bo (j + 1) (bcons false (Dl k (c + 1))), rest⟩ := by
  have h1 := mR (q := 14) (q' := 16) (b := true) (w := false) (bo (c + 1) bblank)
    (bo k (bcons false (bo j (bcons false rest)))) (by decide) (by decide)
  exact h1.tr' (zt k (bo (c + 1) bblank) j rest)

theorem wW (c j : Nat) (rest : BS) :
    Rn MM ⟨14, bo (c + 1) bblank, bcons false (bo j (bcons false rest))⟩
      ⟨11, bo (j + 1) (bcons false (Dl c 0)), rest⟩ := by
  have e : bo c bblank = bo c (bcons false bblank) := by rw [bblank_cons]
  have h1 := mL (q := 14) (q' := 15) (b := false) (w := false) true (bo c bblank)
    (bo j (bcons false rest)) (by decide) (by decide)
  rw [e] at h1
  have h2 := sL (q := 15) (by decide) (by decide) c (bcons false bblank)
    (bcons false (bo j (bcons false rest)))
  have h3 := mL (q := 15) (q' := 15) (b := true) (w := true) false bblank
    (bo c (bcons false (bo j (bcons false rest)))) (by decide) (by decide)
  have h4 := mR (q := 15) (q' := 14) (b := false) (w := false) bblank
    (bcons true (bo c (bcons false (bo j (bcons false rest))))) (by decide) (by decide)
  have h5 := mR (q := 14) (q' := 16) (b := true) (w := false) (bcons false bblank)
    (bo c (bcons false (bo j (bcons false rest)))) (by decide) (by decide)
  have h6 := zt c (bcons false bblank) j rest
  have hh := h1.tr' (h2.tr (h3.tr' (h4.tr' (h5.tr' h6))))
  have e2 : bcons false (bcons false bblank) = bcons false bblank := congrArg (bcons false) bblank_cons
  rw [e2] at hh
  have e3 : bo (c + 1) bblank = bcons true (bo c (bcons false bblank)) := by rw [← e]; rfl
  rw [e3]
  exact hh

theorem bw (j : Nat) (D' R : BS) :
    Rn MM ⟨11, bo (j + 1) (bcons false D'), bcons true R⟩
      ⟨12, D', bcons false (bo (j + 1) (bcons false R))⟩ := by
  have h1 := mL (q := 11) (q' := 12) (b := true) (w := false) true (bo j (bcons false D')) R
    (by decide) (by decide)
  have h2 := sL (q := 12) (by decide) (by decide) j (bcons false D') (bcons false R)
  have h3 := mL (q := 12) (q' := 12) (b := true) (w := true) false D'
    (bo j (bcons false R)) (by decide) (by decide)
  exact h1.tr' (h2.tr h3.rn)

/-- One walk step: hole of `D` (`d` cells) at `c` moves to `(c+1) % d`; R's hole moves right. -/
theorem wstepB (d c j : Nat) (rest : BS) (hc : c < d) :
    Rn MM ⟨12, Dl (d - 1 - c) c, bcons false (bo j (bcons false rest))⟩
      ⟨11, bo (j + 1) (bcons false (Dl (d - 1 - (c + 1) % d) ((c + 1) % d))), rest⟩ := by
  have h1 := y1A (d - 1 - c) c (bo j (bcons false rest))
  by_cases hlt : c + 1 < d
  · obtain ⟨k, hk⟩ : ∃ k, d - 1 - c = k + 1 := ⟨d - 2 - c, by omega⟩
    rw [hk] at h1 ⊢
    rw [Nat.mod_eq_of_lt hlt, show d - 1 - (c + 1) = k by omega]
    exact h1.tr (wA k c j rest)
  · have hd : c + 1 = d := by omega
    have hk : d - 1 - c = 0 := by omega
    rw [hk] at h1 ⊢
    rw [hd, Nat.mod_self, show d - 1 - 0 = c by omega]
    exact h1.tr (wW c j rest)

theorem walkN (d : Nat) :
    ∀ (s c j : Nat), c < d →
    Rn MM ⟨12, Dl (d - 1 - c) c, bcons false (bo j (bcons false (bo s bblank)))⟩
      ⟨12, Dl (d - 1 - (c + s) % d) ((c + s) % d), bcons false (bo (j + s) (bcons false bblank))⟩ := by
  intro s
  induction s with
  | zero =>
    intro c j hc
    rw [Nat.add_zero, Nat.mod_eq_of_lt hc]
    exact Rn.refl _
  | succ s ih =>
    intro c j hc
    have h1 := wstepB d c j (bo (s + 1) bblank) hc
    have h2 := bw j (Dl (d - 1 - (c + 1) % d) ((c + 1) % d)) (bo s bblank)
    have h3 := ih ((c + 1) % d) (j + 1) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_add_mod, show j + 1 + s = j + (s + 1) by omega,
      show c + 1 + s = c + (s + 1) by omega] at h3
    exact h1.tr (h2.tr h3)

theorem vph (r' : Nat) (D : BS) :
    Rn MM ⟨11, bo (r' + 1) (bcons false D), bblank⟩ ⟨18, D, bcons false (bo (r' + 1) bblank)⟩ := by
  have h1 := mL (q := 11) (q' := 18) (b := false) (w := false) true (bo r' (bcons false D)) bblank
    (by decide) (by decide)
  rw [bblank_cons] at h1
  have h2 := sL (q := 18) (by decide) (by decide) r' (bcons false D) bblank
  have h3 := mL (q := 18) (q' := 18) (b := true) (w := true) false D (bo r' bblank)
    (by decide) (by decide)
  exact h1.tr' (h2.tr h3.rn)

theorem ptail (a e r' : Nat) :
    Rn MM ⟨21, bo a bblank, bo e (bcons false (bo (r' + 1) bblank))⟩
      ⟨9, bcons false (bcons false (bo (e + a) bblank)), bo r' bblank⟩ := by
  have h1 := sR (q := 21) (by decide) (by decide) e (bo a bblank) (bcons false (bo (r' + 1) bblank))
  have h2 := mR (q := 21) (q' := 8) (b := false) (w := false) (bo e (bo a bblank))
    (bo (r' + 1) bblank) (by decide) (by decide)
  have h3 := mR (q := 8) (q' := 9) (b := true) (w := false) (bcons false (bo e (bo a bblank)))
    (bo r' bblank) (by decide) (by decide)
  have := h1.tr (h2.tr' h3.rn)
  rw [bo_add] at this
  exact this

/-- Walk start: G2 on R's first cell, `D` has `d` cells with its hole on the last one,
and R has `r` cells. -/
def Kz (d r : Nat) : BZ := ⟨9, bcons false (bcons false (bo (d - 1) bblank)), bo r bblank⟩

theorem round_core (d r' : Nat) (hd : 2 ≤ d) :
    Rp MM (Kz d (r' + 1))
      ⟨18, Dl (d - 1 - (d + r') % d) ((d + r') % d), bcons false (bo (r' + 1) bblank)⟩ := by
  have h1 := mL (q := 9) (q' := 12) (b := true) (w := false) false
    (bcons false (bo (d - 1) bblank)) (bo r' bblank) (by decide) (by decide)
  have h2 := walkN d r' (d - 1) 0 (by omega)
  rw [show d - 1 - (d - 1) = 0 by omega, Nat.zero_add] at h2
  have h3 := wstepB d ((d - 1 + r') % d) r' bblank (Nat.mod_lt _ (by omega))
  rw [Nat.mod_add_mod, show d - 1 + r' + 1 = d + r' by omega] at h3
  have h4 := vph r' (Dl (d - 1 - (d + r') % d) ((d + r') % d))
  exact Rp.trans h1 (h2.tr (h3.tr h4))

/-! ## The check: `d ∣ m` iff D's hole is on its last cell -/

/-- H0 sweeps left over `k` ones plus the one it stands on, then fills the hole. -/
theorem h0sweep (k : Nat) (X R : BS) :
    Rn MM ⟨20, bo k (bcons false X), bcons true R⟩ ⟨21, bcons true X, bo (k + 1) R⟩ := by
  have h1 := sL (q := 20) (by decide) (by decide) k (bcons false X) R
  have h2 := mL (q := 20) (q' := 20) (b := true) (w := true) false X (bo k R) (by decide) (by decide)
  have h3 := mR (q := 20) (q' := 21) (b := false) (w := true) X (bcons true (bo k R))
    (by decide) (by decide)
  exact h1.tr (h2.tr' h3.rn)

/-- Pass (`D`'s hole is not on its last cell): fill it, the separator moves right. -/
theorem ckPass (e c r' : Nat) (he : 1 ≤ e) :
    Rn MM ⟨18, Dl e c, bcons false (bo (r' + 1) bblank)⟩
      ⟨9, bcons false (bcons false (bo (e + c + 1) bblank)), bo r' bblank⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 := mL (q := 18) (q' := 19) (b := false) (w := false) true
    (bo k (bcons false (bo c bblank))) (bo (r' + 1) bblank) (by decide) (by decide)
  have h2 : Rn MM ⟨19, bo k (bcons false (bo c bblank)), bcons true (bcons false (bo (r' + 1) bblank))⟩
      ⟨21, bo (c + 1) bblank, bo (k + 1) (bcons false (bo (r' + 1) bblank))⟩ := by
    cases k with
    | zero =>
      have a1 := mL (q := 19) (q' := 20) (b := true) (w := true) false (bo c bblank)
        (bcons false (bo (r' + 1) bblank)) (by decide) (by decide)
      have a2 := mR (q := 20) (q' := 21) (b := false) (w := true) (bo c bblank)
        (bcons true (bcons false (bo (r' + 1) bblank))) (by decide) (by decide)
      exact a1.tr' a2.rn
    | succ k =>
      have a1 := mL (q := 19) (q' := 20) (b := true) (w := true) true
        (bo k (bcons false (bo c bblank))) (bcons false (bo (r' + 1) bblank)) (by decide) (by decide)
      have a2 := h0sweep k (bo c bblank) (bcons true (bcons false (bo (r' + 1) bblank)))
      have := a1.tr' a2
      rw [bo_succ'] at this
      exact this
  have h3 := ptail (c + 1) (k + 1) r'
  have := h1.tr' (h2.tr h3)
  rw [show k + 1 + (c + 1) = k + 1 + c + 1 by omega] at this
  exact this

/-- Fail (`d ∣ m`): X1 fills the hole and hands over to the rebuild. -/
theorem ckFail (c r : Nat) :
    Rn MM ⟨18, Dl 0 c, bcons false (bo r bblank)⟩ ⟨1, bo (c + 1) bblank, bcons false (bo r bblank)⟩ := by
  have h1 := mL (q := 18) (q' := 19) (b := false) (w := false) false (bo c bblank) (bo r bblank)
    (by decide) (by decide)
  have h2 := mR (q := 19) (q' := 1) (b := false) (w := true) (bo c bblank)
    (bcons false (bo r bblank)) (by decide) (by decide)
  exact h1.tr' h2.rn

/-! ## The rebuild: double the block, then cut `D = 1 0` and the separator -/

/-- One doubling round: the leftmost one of the left part is erased and two ones are appended. -/
theorem dblStep (k j : Nat) :
    Rn MM ⟨2, bblank, bo (k + 1) (bcons false (bo (2 * j) bblank))⟩
      ⟨2, bblank, bo k (bcons false (bo (2 * (j + 1)) bblank))⟩ := by
  have a1 := mR (q := 2) (q' := 3) (b := true) (w := false) bblank
    (bo k (bcons false (bo (2 * j) bblank))) (by decide) (by decide)
  have a2 := sR (q := 3) (by decide) (by decide) k (bcons false bblank)
    (bcons false (bo (2 * j) bblank))
  have a3 := mR (q := 3) (q' := 4) (b := false) (w := false) (bo k (bcons false bblank))
    (bo (2 * j) bblank) (by decide) (by decide)
  have a4 := sR (q := 4) (by decide) (by decide) (2 * j) (bcons false (bo k (bcons false bblank)))
    bblank
  have a5 : Rp MM ⟨4, bo (2 * j) (bcons false (bo k (bcons false bblank))), bblank⟩
      ⟨5, bcons true (bo (2 * j) (bcons false (bo k (bcons false bblank)))), bcons false bblank⟩ :=
    (mR (q := 4) (q' := 5) (b := false) (w := true) (bo (2 * j) (bcons false (bo k (bcons false bblank))))
      bblank (by decide) (by decide)).congr (by rw [bblank_cons]) (by rw [bblank_cons])
  have a6 := mL (q := 5) (q' := 6) (b := false) (w := true) true
    (bo (2 * j) (bcons false (bo k (bcons false bblank)))) bblank (by decide) (by decide)
  have a7 := sL (q := 6) (by decide) (by decide) (2 * j) (bcons false (bo k (bcons false bblank)))
    (bcons true bblank)
  have a8 := mL (q := 6) (q' := 6) (b := true) (w := true) false (bo k (bcons false bblank))
    (bo (2 * j) (bcons true bblank)) (by decide) (by decide)
  have hd : bcons true (bo (2 * j) (bcons true bblank)) = bo (2 * (j + 1)) bblank := by
    rw [bo_succ', show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    rfl
  have head := a1.tr' (a2.tr (a3.tr' (a4.tr (a5.tr' (a6.tr' (a7.tr a8.rn))))))
  rw [hd] at head
  cases k with
  | zero =>
    have a9 := mL (q := 6) (q' := 7) (b := false) (w := false) false bblank
      (bo (2 * (j + 1)) bblank) (by decide) (by decide)
    have a10 := mR (q := 7) (q' := 2) (b := false) (w := false) bblank
      (bcons false (bo (2 * (j + 1)) bblank)) (by decide) (by decide)
    exact head.tr ((a9.tr' a10.rn).congr rfl (by rw [bblank_cons]; rfl))
  | succ k =>
    have a9 := mL (q := 6) (q' := 7) (b := false) (w := false) true (bo k (bcons false bblank))
      (bo (2 * (j + 1)) bblank) (by decide) (by decide)
    have a10 := sL (q := 7) (by decide) (by decide) k (bcons false bblank)
      (bcons false (bo (2 * (j + 1)) bblank))
    have a11 := mL (q := 7) (q' := 7) (b := true) (w := true) false bblank
      (bo k (bcons false (bo (2 * (j + 1)) bblank))) (by decide) (by decide)
    have a12 := mR (q := 7) (q' := 2) (b := false) (w := false) bblank
      (bcons true (bo k (bcons false (bo (2 * (j + 1)) bblank)))) (by decide) (by decide)
    exact head.tr ((a9.tr' (a10.tr (a11.tr' a12.rn))).congr rfl (by rw [bblank_cons]; rfl))

theorem dbl : ∀ k j : Nat, Rn MM ⟨2, bblank, bo k (bcons false (bo (2 * j) bblank))⟩
    ⟨2, bblank, bcons false (bo (2 * (j + k)) bblank)⟩
  | 0, j => by rw [Nat.add_zero]; exact Rn.refl _
  | k + 1, j => by
    have h := dbl k (j + 1)
    rw [show j + 1 + k = j + (k + 1) by omega] at h
    exact (dblStep k j).tr h

/-- The rebuild from C1 on the separator, after a failed check: `D`, the separator and `R` make
`c + r + 2` ones, doubled to `2 (c + r + 2)`; then `D = 1 0`, the separator, and `R` the rest. -/
theorem rb (c r : Nat) :
    Rn MM ⟨1, bo (c + 1) bblank, bcons false (bo r bblank)⟩ (Kz 2 (2 * (c + r + 2) - 3)) := by
  have a1 := mL (q := 1) (q' := 7) (b := false) (w := true) true (bo c bblank) (bo r bblank)
    (by decide) (by decide)
  have a2 := sL (q := 7) (by decide) (by decide) c bblank (bcons true (bo r bblank))
  have a3 : Rp MM ⟨7, bblank, bcons true (bo c (bcons true (bo r bblank)))⟩
      ⟨7, bblank, bcons false (bcons true (bo c (bcons true (bo r bblank))))⟩ :=
    (mL (q := 7) (q' := 7) (b := true) (w := true) false bblank (bo c (bcons true (bo r bblank)))
      (by decide) (by decide)).congr (by rw [bblank_cons]) rfl
  have a4 : Rp MM ⟨7, bblank, bcons false (bcons true (bo c (bcons true (bo r bblank))))⟩
      ⟨2, bblank, bo (c + r + 2) (bcons false (bo (2 * 0) bblank))⟩ :=
    (mR (q := 7) (q' := 2) (b := false) (w := false) bblank
      (bcons true (bo c (bcons true (bo r bblank)))) (by decide) (by decide)).congr rfl (by
        rw [bblank_cons, Nat.mul_zero, bo_succ', bo_add, show c + 1 + r = c + r + 1 by omega,
          bo_zero, bblank_cons]
        rfl)
  have a5 := dbl (c + r + 2) 0
  obtain ⟨t, ht⟩ : ∃ t, 2 * (0 + (c + r + 2)) = t + 3 := ⟨2 * (c + r + 2) - 3, by omega⟩
  rw [ht] at a5
  have a6 := mR (q := 2) (q' := 5) (b := false) (w := false) bblank (bo (t + 3) bblank)
    (by decide) (by decide)
  have a7 := mR (q := 5) (q' := 0) (b := true) (w := true) (bcons false bblank) (bo (t + 2) bblank)
    (by decide) (by decide)
  have a8 := mR (q := 0) (q' := 8) (b := true) (w := false) (bcons true (bcons false bblank))
    (bo (t + 1) bblank) (by decide) (by decide)
  have a9 := mR (q := 8) (q' := 9) (b := true) (w := false)
    (bcons false (bcons true (bcons false bblank))) (bo t bblank) (by decide) (by decide)
  have h := a1.tr' (a2.tr (a3.tr' (a4.tr' (a5.tr (a6.tr' (a7.tr' (a8.tr' a9.rn)))))))
  rw [show 2 * (c + r + 2) - 3 = t by omega]
  exact h.congr rfl (by rw [bblank_cons]; rfl)

/-! ## Rounds, trial division, candidates -/

theorem mod1 (cf d : Nat) (h : cf < d) (h0 : (cf + 1) % d = 0) : cf + 1 = d := by
  by_cases hlt : cf + 1 < d
  · rw [Nat.mod_eq_of_lt hlt] at h0
    omega
  · omega

theorem roundFail (d r' : Nat) (hd : 2 ≤ d) (hF : (d + r' + 1) % d = 0) :
    Rp MM (Kz d (r' + 1)) (Kz 2 (2 * (d + r' + 1) - 1)) := by
  have hcf : (d + r') % d < d := Nat.mod_lt _ (by omega)
  have hc1 : (d + r') % d + 1 = d := by
    rw [← Nat.mod_add_mod] at hF
    exact mod1 _ d hcf hF
  have h1 := round_core d r' hd
  rw [show d - 1 - (d + r') % d = 0 by omega] at h1
  have h2 := (ckFail ((d + r') % d) (r' + 1)).tr (rb ((d + r') % d) (r' + 1))
  rw [show 2 * ((d + r') % d + (r' + 1) + 2) - 3 = 2 * (d + r' + 1) - 1 by omega] at h2
  exact Rp.trans h1 h2

theorem roundPass (d r' : Nat) (hd : 2 ≤ d) (hF : ¬ (d + r' + 1) % d = 0) :
    Rp MM (Kz d (r' + 1)) (Kz (d + 1) r') := by
  have hcf : (d + r') % d < d := Nat.mod_lt _ (by omega)
  have hn : 1 ≤ d - 1 - (d + r') % d := by
    apply Classical.byContradiction
    intro hc
    apply hF
    rw [← Nat.mod_add_mod, show (d + r') % d + 1 = d by omega, Nat.mod_self]
  have h := ckPass (d - 1 - (d + r') % d) ((d + r') % d) r' hn
  rw [show d - 1 - (d + r') % d + (d + r') % d + 1 = d + 1 - 1 by omega] at h
  exact Rp.trans (round_core d r' hd) h

/-- `d = m`: R is empty, G2 reads a blank and beeps; BP steps onto the hole and X1 fails. -/
theorem beepPath (d' : Nat) :
    ∃ n, 0 < n ∧ TSeg MM (Kz (d' + 1) 0) n (Kz 2 (2 * (d' + 1) - 1)) True := by
  have hK : Kz (d' + 1) 0 = ⟨9, bcons false (bcons false (bo d' bblank)), bcons false bblank⟩ := by
    unfold Kz
    rw [show d' + 1 - 1 = d' by omega, bblank_cons]
    rfl
  rw [hK]
  obtain ⟨n1, -, h1r⟩ := mL (q := 9) (q' := 10) (b := false) (w := false) false
    (bcons false (bo d' bblank)) bblank (by decide) (by decide)
  have h2 := zL (M := MM) (q := 10) (q' := 19) (b := false) (w := false) false (bo d' bblank)
    (bcons false bblank) (by decide)
  obtain ⟨n3, -, h3r⟩ := mR (q := 19) (q' := 1) (b := false) (w := true) (bo d' bblank)
    (bcons false (bcons false bblank)) (by decide) (by decide)
  obtain ⟨n4, h4r⟩ := rb d' 0
  have e : (⟨1, bo (d' + 1) bblank, bcons false (bo 0 bblank)⟩ : BZ) =
      ⟨1, bcons true (bo d' bblank), bcons false (bcons false bblank)⟩ := by
    simp only [bo_zero, bblank_cons]
    rfl
  rw [e] at h4r
  rw [show 2 * (d' + 0 + 2) - 3 = 2 * (d' + 1) - 1 by omega] at h4r
  exact ⟨n1 + 1 + (n3 + n4), by omega,
    TSeg.of_beep h1r rfl h2 (by rw [TM.zrun_add, h3r]; exact h4r)⟩

/-- Trial division from divisor `d` on, starting at the walk start `Kz d t` of `m = d + t`. -/
theorem trial (m : Nat) : ∀ (t d : Nat), d + t = m → 2 ≤ d →
    ∃ n, 0 < n ∧ TSeg MM (Kz d t) n (Kz 2 (2 * m - 1))
      (∀ d', d ≤ d' → d' < m → m % d' ≠ 0) := by
  intro t
  induction t with
  | zero =>
    intro d hdm hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨n, hn, hs⟩ := beepPath d'
    rw [show m = d' + 1 by omega]
    exact ⟨n, hn, hs.congr ⟨fun _ d'' h1 h2 => absurd h2 (by omega), fun _ => trivial⟩⟩
  | succ r' ih =>
    intro d hdm hd
    by_cases hF : m % d = 0
    · have hF' : (d + r' + 1) % d = 0 := by rw [show d + r' + 1 = m by omega]; exact hF
      obtain ⟨n, hn, hr⟩ := roundFail d r' hd hF'
      rw [show d + r' + 1 = m by omega] at hr
      refine ⟨n, hn, (TSeg.of_run hr).congr ⟨fun h => h.elim, fun h => ?_⟩⟩
      exact absurd hF (h d (Nat.le_refl _) (by omega))
    · have hF' : ¬ (d + r' + 1) % d = 0 := by rw [show d + r' + 1 = m by omega]; exact hF
      obtain ⟨n0, hn0, hr⟩ := roundPass d r' hd hF'
      obtain ⟨n1, hn1, hs⟩ := ih (d + 1) (by omega) (by omega)
      refine ⟨n0 + n1, by omega, (TSeg.pre hr hs).congr ⟨fun h d' h1 h2 => ?_, fun h d' h1 h2 => ?_⟩⟩
      · by_cases he : d' = d
        · subst he; exact hF
        · exact h d' (by omega) h2
      · exact h d' (by omega) h2

theorem prime_iff (m : Nat) (hm : 2 ≤ m) : IsPrime m ↔ ∀ d', 2 ≤ d' → d' < m → m % d' ≠ 0 :=
  ⟨fun ⟨_, h⟩ d' hd hl => h d' hl hd, fun h => ⟨hm, fun d' hl hd => h d' hd hl⟩⟩

/-- One candidate: from `Kz 2 (m - 2)` to the next candidate's walk start, beeping iff `m` is prime. -/
theorem cand (m : Nat) (hm : 3 ≤ m) :
    ∃ n, 0 < n ∧ TSeg MM (Kz 2 (m - 2)) n (Kz 2 (2 * m - 1)) (IsPrime m) := by
  obtain ⟨n, hn, hs⟩ := trial m (m - 2) 2 (by omega) (Nat.le_refl _)
  exact ⟨n, hn, hs.congr (prime_iff m (by omega)).symm⟩

/-- From the blank tape the machine reaches the walk start of `m = 3`, without beeping. -/
theorem start : Rn MM ⟨0, bblank, bblank⟩ (Kz 2 1) := by
  have a1 : Rp MM ⟨0, bblank, bblank⟩ ⟨1, bcons true bblank, bcons false bblank⟩ :=
    (mR (q := 0) (q' := 1) (b := false) (w := true) bblank bblank (by decide) (by decide)).congr
      (by rw [bblank_cons]) (by rw [bblank_cons])
  exact a1.tr' (rb 0 0)

/-! ## Top -/

/-- Candidate `n`: `m = 2 ^ (n + 2) - 1`. -/
def lay (n : Nat) : BZ := Kz 2 (2 ^ (n + 2) - 3)
def bad (n : Nat) : Prop := IsPrime (2 ^ (n + 2) - 1)

theorem pow_ge (n : Nat) : 4 ≤ 2 ^ (n + 2) :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)

theorem mstep (n : Nat) : ∃ pl, 0 < pl ∧ TSeg MM (lay n) pl (lay (n + 1)) (bad n) := by
  have h4 := pow_ge n
  obtain ⟨pl, hpl, hs⟩ := cand (2 ^ (n + 2) - 1) (by omega)
  have e1 : 2 ^ (n + 2) - 1 - 2 = 2 ^ (n + 2) - 3 := by omega
  have e2 : 2 * (2 ^ (n + 2) - 1) - 1 = 2 ^ (n + 1 + 2) - 3 := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.pow_succ (m := n + 2)]
    omega
  rw [e1, e2] at hs
  exact ⟨pl, hpl, hs⟩

theorem k0 : ∃ k0, MM.zconf k0 = some (lay 0) := by
  obtain ⟨n, hn⟩ := start
  exact ⟨0 + n, (bzconf_add MM 0 n (z := ⟨0, bblank, bblank⟩) rfl hn).1⟩

theorem quasihalts_iff : Quasihalts MM ↔ ¬ ∀ n, ∃ p, n ≤ p ∧ IsPrime (2 ^ p - 1) := by
  rw [quasihalts_of_segs lay bad mstep k0]
  constructor
  · rintro ⟨N, hN⟩ h
    obtain ⟨p, hp, h1⟩ := h (N + 2)
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
    exact hN n (by omega) h1
  · intro h
    obtain ⟨n0, hn0⟩ : ∃ n, ¬ ∃ p, n ≤ p ∧ IsPrime (2 ^ p - 1) :=
      Classical.byContradiction fun hc =>
        h (fun n => Classical.byContradiction fun hn => hc ⟨n, hn⟩)
    exact ⟨n0, fun k hk hb => hn0 ⟨k + 2, by omega, hb⟩⟩

end Mers
end ZP

namespace ZC

theorem mersenneQuasihalts_iff : Quasihalts mersenneMachine ↔ ¬ MersennePrimes :=
  (quasihalts_iff mersenneMachine).trans ZP.Mers.quasihalts_iff

end ZC
