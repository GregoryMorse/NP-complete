module

public import ZP.BinRun
public import ZP.Cryptid.Bridge

@[expose] public section

/-!
# Collatz: `Quasihalts collatzMachine ↔ ¬ Collatz`

The 17-state beeper of Mira-Cult (`machines/collatz17_native`, from `Mira-Cult/math`,
`turing-machines/collatz/beeping17`). It tests the starting values `n = 1, 2, 3, …` in order: the
value `v` is a hole in a field of ones right of cell `-1`, the input is a counter of `n - 1` ones left
of it, and each macro step is a shortcut Collatz step `v ↦ v / 2` or `v ↦ (3 v + 1) / 2`. When `v`
reaches 1 the machine visits the beep state `n` times, copying the counter into the field, and starts
on `n + 1`. So it beeps infinitely often iff every trajectory reaches 1.

States: A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11, M 12, N 13, O 14 (beep),
P 15, Q 16.

The run is cut into segments (`ZP.BR.TSeg`) between the configurations of `St`: `ar c h t` is the
machine in A at cell 0 with counter `c` (`n = c + 1`), hole at `h` (`v = h + 1`) and `t` ones past
the hole; `ob c r u` is the machine in O on its `r + 1`-st visit of a reset.
-/

namespace ZP
namespace Col

open BR

abbrev CM : TM := ZC.collatzMachine.toZP

theorem cR {q q' : Nat} {b w : Bool} (L R : BS) (hq : q ≠ CM.beep)
    (h : CM.act q b = some (q', w.toNat, 1)) : Rp CM ⟨q, L, bcons b R⟩ ⟨q', bcons w L, R⟩ :=
  tR L R hq h

theorem cL {q q' : Nat} {b w : Bool} (a : Bool) (L R : BS) (hq : q ≠ CM.beep)
    (h : CM.act q b = some (q', w.toNat, 0)) :
    Rp CM ⟨q, bcons a L, bcons b R⟩ ⟨q', L, bcons a (bcons w R)⟩ :=
  tL a L R hq h

theorem sR {q : Nat} (hq : q ≠ CM.beep) (h : CM.act q true = some (q, 1, 1)) (n : Nat) (L R : BS) :
    Rn CM ⟨q, L, bo n R⟩ ⟨q, bo n L, R⟩ := scanR hq h n L R

theorem sL {q : Nat} (hq : q ≠ CM.beep) (h : CM.act q true = some (q, 1, 0)) (n : Nat) (L R : BS) :
    Rn CM ⟨q, bo n L, bcons true R⟩ ⟨q, L, bcons true (bo n R)⟩ := scanL hq h n L R

/-- A step from the beep state, moving right. -/
theorem zR {q q' : Nat} {b w : Bool} (L R : BS) (h : CM.act q b = some (q', w.toNat, 1)) :
    CM.zstep ⟨q, L, bcons b R⟩ = some ⟨q', bcons w L, R⟩ := by
  unfold TM.zstep
  show (match CM.act q b with | none => none | some (q', w, r) => if r = 1 then _ else _) = _
  rw [h]
  cases w <;> rfl

/-- `s` ones then the blank: its first cell, and the rest. -/
theorem bo_blank_split (s : Nat) : bo s bblank = bcons (decide (0 < s)) (bo (s - 1) bblank) := by
  cases s with
  | zero => exact bblank_cons.symm
  | succ s => rfl

/-- Left of cell 0: the separator, then the counter of `c` ones. -/
def Lsep (c : Nat) : BS := bcons false (bo c bblank)

theorem bcons_tl (Z : BS) : bcons (Z 0) (BZ.tl Z) = Z := by
  funext i; cases i <;> rfl

theorem tl_bo_blank (s : Nat) : BZ.tl (bo s bblank) = bo (s - 1) bblank := by
  cases s with
  | zero => funext i; rfl
  | succ s => rfl

/-- J, F and L do the same on 0 and 1. -/
theorem actJ (x : Bool) : CM.act 9 x = some (5, (true).toNat, 1) := by cases x <;> decide
theorem actF (x : Bool) : CM.act 5 x = some (6, (false).toNat, 0) := by cases x <;> decide
theorem actL (x : Bool) : CM.act 11 x = some (12, (false).toNat, 0) := by cases x <;> decide

/-! ## Halving: the marker and the hole meet -/

/-- One shuttle: the marker moves right and the hole left by one cell. -/
theorem shuttle (i g : Nat) (X Y : BS) :
    Rn CM ⟨1, bcons false (bo i X), bo (g + 2) (bcons false (bo i Y))⟩
      ⟨1, bcons false (bo (i + 1) X), bo g (bcons false (bo (i + 1) Y))⟩ := by
  have h1 := sR (q := 1) (by decide) (by decide) (g + 2) (bcons false (bo i X)) (bcons false (bo i Y))
  have h2 := cL (q := 1) (q' := 2) (b := false) (w := true) true (bo (g + 1) (bcons false (bo i X)))
    (bo i Y) (by decide) (by decide)
  have h3 := cL (q := 2) (q' := 3) (b := true) (w := false) true (bo g (bcons false (bo i X)))
    (bcons true (bo i Y)) (by decide) (by decide)
  have h4 := sL (q := 3) (by decide) (by decide) g (bcons false (bo i X))
    (bcons false (bcons true (bo i Y)))
  have h5 := cL (q := 3) (q' := 3) (b := true) (w := true) false (bo i X)
    (bo g (bcons false (bcons true (bo i Y)))) (by decide) (by decide)
  have h6 := cR (q := 3) (q' := 4) (b := false) (w := true) (bo i X)
    (bcons true (bo g (bcons false (bcons true (bo i Y))))) (by decide) (by decide)
  have h7 := cR (q := 4) (q' := 1) (b := true) (w := false) (bcons true (bo i X))
    (bo g (bcons false (bcons true (bo i Y)))) (by decide) (by decide)
  exact h1.tr (h2.tr' (h3.tr' (h4.tr (h5.tr' (h6.tr' h7.rn)))))

theorem shuttles (X Y : BS) : ∀ j i g,
    Rn CM ⟨1, bcons false (bo i X), bo (g + 2 * j) (bcons false (bo i Y))⟩
      ⟨1, bcons false (bo (i + j) X), bo g (bcons false (bo (i + j) Y))⟩
  | 0, i, g => Rn.refl _
  | j + 1, i, g => by
    have h1 := shuttle i (g + 2 * j) X Y
    rw [show g + 2 * j + 2 = g + 2 * (j + 1) by omega] at h1
    have h2 := shuttles X Y j (i + 1) g
    rw [show i + 1 + j = i + (j + 1) by omega] at h2
    exact h1.tr h2

/-- C on the marker: K returns over the `m` ones to the separator, then A at cell 0. -/
theorem kHome (c m : Nat) (Z : BS) :
    Rn CM ⟨2, bo m (Lsep c), bcons false Z⟩ ⟨0, Lsep c, bo m (bcons false Z)⟩ := by
  cases m with
  | zero =>
    have h1 := cL (q := 2) (q' := 10) (b := false) (w := false) false (bo c bblank) Z
      (by decide) (by decide)
    have h2 := cR (q := 10) (q' := 0) (b := false) (w := false) (bo c bblank) (bcons false Z)
      (by decide) (by decide)
    exact h1.tr' h2.rn
  | succ m =>
    have h1 := cL (q := 2) (q' := 10) (b := false) (w := false) true (bo m (Lsep c)) Z
      (by decide) (by decide)
    have h2 := sL (q := 10) (by decide) (by decide) m (Lsep c) (bcons false Z)
    have h3 := cL (q := 10) (q' := 10) (b := true) (w := true) false (bo c bblank)
      (bo m (bcons false Z)) (by decide) (by decide)
    have h4 := cR (q := 10) (q' := 0) (b := false) (w := false) (bo c bblank)
      (bcons true (bo m (bcons false Z))) (by decide) (by decide)
    exact h1.tr' (h2.tr (h3.tr' h4.rn))

/-- Even value `v = 2 (m + 1)`: the hole moves to `m`. -/
theorem even (c m t : Nat) :
    Rp CM ⟨0, Lsep c, bo (2 * m + 1) (bcons false (bo t bblank))⟩
      ⟨0, Lsep c, bo m (bcons false (bo (t + (m + 1)) bblank))⟩ := by
  have h1 := cR (q := 0) (q' := 1) (b := true) (w := false) (Lsep c)
    (bo (2 * m) (bcons false (bo t bblank))) (by decide) (by decide)
  have h2 := shuttles (Lsep c) (bo t bblank) m 0 0
  simp only [Nat.zero_add, bo_zero] at h2
  have h3 := cL (q := 1) (q' := 2) (b := false) (w := true) false (bo m (Lsep c))
    (bo m (bo t bblank)) (by decide) (by decide)
  have h4 := kHome c m (bcons true (bo m (bo t bblank)))
  have e : bcons true (bo m (bo t bblank)) = bo (t + (m + 1)) bblank := by
    rw [bo_add, ← bo_succ]; congr 1; omega
  have hh := h1.trans (h2.tr (h3.tr' h4))
  rw [e] at hh
  exact hh

/-! ## The odd step: the marker moves left one cell and the hole right two -/

/-- Drop the first `k` cells. -/
def drop (k : Nat) (Z : BS) : BS := fun i => Z (i + k)

theorem drop_bo_blank : ∀ k s, drop k (bo s bblank) = bo (s - k) bblank
  | 0, s => rfl
  | k + 1, s => by
    have := drop_bo_blank k (s - 1)
    rw [← tl_bo_blank, show s - 1 - k = s - (k + 1) by omega] at this
    rw [← this]
    funext i
    show bo s bblank (i + (k + 1)) = BZ.tl (bo s bblank) (i + k)
    rfl

/-- One expansion round, from I right of the marker: J fills the hole, F puts the next one two
cells further, G returns to the marker and fills it, and H reads the cell left of it. -/
theorem round1 (g : Nat) (X Z : BS) :
    Rn CM ⟨8, bcons false X, bo g (bcons false Z)⟩
      ⟨7, BZ.tl X, bcons (X 0) (bcons true (bcons true (bo (g + 1) (bcons false (drop 2 Z)))))⟩ := by
  have h1 := sR (q := 8) (by decide) (by decide) g (bcons false X) (bcons false Z)
  have h2 := cR (q := 8) (q' := 9) (b := false) (w := true) (bo g (bcons false X)) Z (by decide)
    (by decide)
  have h3 := cR (q := 9) (q' := 5) (b := Z 0) (w := true) (bcons true (bo g (bcons false X)))
    (BZ.tl Z) (by decide) (actJ _)
  rw [bcons_tl Z] at h3
  have h4 := cL (q := 5) (q' := 6) (b := BZ.tl Z 0) (w := false) true
    (bcons true (bo g (bcons false X))) (BZ.tl (BZ.tl Z)) (by decide) (actF _)
  rw [bcons_tl (BZ.tl Z)] at h4
  have h5 := sL (q := 6) (by decide) (by decide) (g + 1) (bcons false X)
    (bcons false (BZ.tl (BZ.tl Z)))
  have h6 := cL (q := 6) (q' := 6) (b := true) (w := true) false X
    (bo (g + 1) (bcons false (BZ.tl (BZ.tl Z)))) (by decide) (by decide)
  have h7 := cL (q := 6) (q' := 7) (b := false) (w := true) (X 0) (BZ.tl X)
    (bcons true (bo (g + 1) (bcons false (BZ.tl (BZ.tl Z))))) (by decide) (by decide)
  rw [bcons_tl X] at h7
  exact h1.tr (h2.tr' (h3.tr' (h4.tr' (h5.tr (h6.tr' h7.rn)))))

/-- `p + 1` expansion rounds, the last one ending on the separator. -/
theorem rounds (c : Nat) : ∀ p g Z,
    Rn CM ⟨8, bcons false (bo p (Lsep c)), bo g (bcons false Z)⟩
      ⟨0, Lsep c, bo (g + 3 * (p + 1)) (bcons false (drop (2 * (p + 1)) Z))⟩ := by
  intro p
  induction p with
  | zero =>
    intro g Z
    have h1 := round1 g (Lsep c) Z
    have h2 := cR (q := 7) (q' := 0) (b := false) (w := false) (bo c bblank)
      (bcons true (bcons true (bo (g + 1) (bcons false (drop 2 Z))))) (by decide) (by decide)
    exact h1.tr h2.rn
  | succ p ih =>
    intro g Z
    have h1 := round1 g (bo (p + 1) (Lsep c)) Z
    have h2 := cR (q := 7) (q' := 8) (b := true) (w := false) (bo p (Lsep c))
      (bcons true (bcons true (bo (g + 1) (bcons false (drop 2 Z))))) (by decide) (by decide)
    have h3 := ih (g + 3) (drop 2 Z)
    have hh := h1.tr (h2.tr' h3)
    refine hh.congr rfl ?_
    have e : drop (2 * (p + 1)) (drop 2 Z) = drop (2 * (p + 1 + 1)) Z := by
      funext i; show Z (i + 2 * (p + 1) + 2) = Z (i + 2 * (p + 1 + 1)); congr 1
    rw [e, show g + 3 + 3 * (p + 1) = g + 3 * (p + 1 + 1) by omega]

/-- Odd value `v = 2 (m + 1) + 1`: the hole moves to `3 (m + 1) + 1`. -/
theorem odd (c m t : Nat) :
    Rp CM ⟨0, Lsep c, bo (2 * m + 2) (bcons false (bo t bblank))⟩
      ⟨0, Lsep c, bo (3 * (m + 1) + 1) (bcons false (bo (t - (m + 1) - 1) bblank))⟩ := by
  have h1 := cR (q := 0) (q' := 1) (b := true) (w := false) (Lsep c)
    (bo (1 + 2 * m) (bcons false (bo t bblank))) (by decide) (by decide)
  have h2 := shuttles (Lsep c) (bo t bblank) m 0 1
  simp only [Nat.zero_add, bo_zero] at h2
  have h3 := sR (q := 1) (by decide) (by decide) 1 (bcons false (bo m (Lsep c)))
    (bcons false (bo m (bo t bblank)))
  have h4 := cL (q := 1) (q' := 2) (b := false) (w := true) true (bcons false (bo m (Lsep c)))
    (bo m (bo t bblank)) (by decide) (by decide)
  have h5 := cL (q := 2) (q' := 3) (b := true) (w := false) false (bo m (Lsep c))
    (bcons true (bo m (bo t bblank))) (by decide) (by decide)
  have h6 := cR (q := 3) (q' := 4) (b := false) (w := true) (bo m (Lsep c))
    (bcons false (bcons true (bo m (bo t bblank)))) (by decide) (by decide)
  have h7 := cR (q := 4) (q' := 5) (b := false) (w := false) (bcons true (bo m (Lsep c)))
    (bcons true (bo m (bo t bblank))) (by decide) (by decide)
  have h8 := cL (q := 5) (q' := 6) (b := true) (w := false) false (bcons true (bo m (Lsep c)))
    (bo m (bo t bblank)) (by decide) (by decide)
  have h9 := cL (q := 6) (q' := 7) (b := false) (w := true) true (bo m (Lsep c))
    (bcons false (bo m (bo t bblank))) (by decide) (by decide)
  have h10 := cR (q := 7) (q' := 8) (b := true) (w := false) (bo m (Lsep c))
    (bcons true (bcons false (bo m (bo t bblank)))) (by decide) (by decide)
  have h11 := rounds c m 1 (bo m (bo t bblank))
  have hh := h1.trans (h2.tr (h3.tr (h4.tr' (h5.tr' (h6.tr' (h7.tr' (h8.tr' (h9.tr' (h10.tr' h11)))))))))
  refine hh.congr ?_ ?_
  · rw [show 1 + 2 * m = 2 * m + 1 by omega]; rfl
  · rw [bo_add, drop_bo_blank, show 1 + 3 * (m + 1) = 3 * (m + 1) + 1 by omega,
      show m + t - 2 * (m + 1) = t - (m + 1) - 1 by omega]

/-! ## The reset: `n` visits to O -/

/-- M on the separator (or a copy marker): N runs left over `d` ones to the next zero, fills it,
and enters O. -/
theorem nRet (d : Nat) (X W : BS) :
    Rn CM ⟨12, bo d (bcons false X), bcons false W⟩ ⟨14, bcons true X, bo d (bcons false W)⟩ := by
  cases d with
  | zero =>
    have h1 := cL (q := 12) (q' := 13) (b := false) (w := false) false X W (by decide) (by decide)
    have h2 := cR (q := 13) (q' := 14) (b := false) (w := true) X (bcons false W) (by decide)
      (by decide)
    exact h1.tr' h2.rn
  | succ d =>
    have h1 := cL (q := 12) (q' := 13) (b := false) (w := false) true (bo d (bcons false X)) W
      (by decide) (by decide)
    have h2 := sL (q := 13) (by decide) (by decide) d (bcons false X) (bcons false W)
    have h3 := cL (q := 13) (q' := 13) (b := true) (w := true) false X (bo d (bcons false W))
      (by decide) (by decide)
    have h4 := cR (q := 13) (q' := 14) (b := false) (w := true) X
      (bcons true (bo d (bcons false W))) (by decide) (by decide)
    exact h1.tr' (h2.tr (h3.tr' h4.rn))

/-- Value 1: to the first visit to O. -/
theorem resetIn (c t : Nat) :
    Rp CM ⟨0, Lsep c, bcons false (bo t bblank)⟩
      ⟨14, bo 1 bblank, bo c (bcons false (bo 1 (bcons false (bo (t - 1) bblank))))⟩ := by
  have h1 := cR (q := 0) (q' := 11) (b := false) (w := true) (Lsep c) (bo t bblank) (by decide)
    (by decide)
  have h2 := cL (q := 11) (q' := 12) (b := bo t bblank 0) (w := false) true (Lsep c)
    (BZ.tl (bo t bblank)) (by decide) (actL _)
  rw [bcons_tl, tl_bo_blank] at h2
  have h3 := cL (q := 12) (q' := 12) (b := true) (w := true) false (bo c bblank)
    (bcons false (bo (t - 1) bblank)) (by decide) (by decide)
  have h4 := nRet c bblank (bcons true (bcons false (bo (t - 1) bblank)))
  rw [← bo_blank c] at h4
  exact h1.trans (h2.tr' (h3.tr' h4))

/-- A copy trip: from the `r + 1`-st visit to O, past the beep step, to the next visit. -/
theorem copy (r d u : Nat) :
    Rn CM ⟨15, bcons false (bo (r + 1) bblank), bo d (bcons false (bo (r + 1) (bcons false (bo u bblank))))⟩
      ⟨14, bo (r + 2) bblank, bo d (bcons false (bo (r + 2) (bcons false (bo (u - 1) bblank))))⟩ := by
  have h1 := sR (q := 15) (by decide) (by decide) d (bcons false (bo (r + 1) bblank))
    (bcons false (bo (r + 1) (bcons false (bo u bblank))))
  have h2 := cR (q := 15) (q' := 16) (b := false) (w := false) (bo d (bcons false (bo (r + 1) bblank)))
    (bo (r + 1) (bcons false (bo u bblank))) (by decide) (by decide)
  have h3 := sR (q := 16) (by decide) (by decide) (r + 1)
    (bcons false (bo d (bcons false (bo (r + 1) bblank)))) (bcons false (bo u bblank))
  have h4 := cR (q := 16) (q' := 11) (b := false) (w := true)
    (bo (r + 1) (bcons false (bo d (bcons false (bo (r + 1) bblank))))) (bo u bblank) (by decide)
    (by decide)
  have h5 := cL (q := 11) (q' := 12) (b := bo u bblank 0) (w := false) true
    (bo (r + 1) (bcons false (bo d (bcons false (bo (r + 1) bblank))))) (BZ.tl (bo u bblank))
    (by decide) (actL _)
  rw [bcons_tl, tl_bo_blank] at h5
  have h6 := sL (q := 12) (by decide) (by decide) (r + 1)
    (bcons false (bo d (bcons false (bo (r + 1) bblank)))) (bcons false (bo (u - 1) bblank))
  have h7 := cL (q := 12) (q' := 12) (b := true) (w := true) false
    (bo d (bcons false (bo (r + 1) bblank))) (bo (r + 1) (bcons false (bo (u - 1) bblank)))
    (by decide) (by decide)
  have h8 := nRet d (bo (r + 1) bblank) (bcons true (bo (r + 1) (bcons false (bo (u - 1) bblank))))
  exact h1.tr (h2.tr' (h3.tr (h4.tr' (h5.tr' (h6.tr (h7.tr' h8))))))

/-! ## The segments -/

/-- The configurations between segments. -/
inductive St where
  | ar (c h t : Nat)
  | ob (c r u : Nat)

/-- The configuration of `St`. -/
def enc : St → BZ
  | .ar c h t => ⟨0, Lsep c, bo h (bcons false (bo t bblank))⟩
  | .ob c r u => ⟨14, bo (r + 1) bblank, bo (c - r) (bcons false (bo (r + 1) (bcons false (bo u bblank))))⟩

/-- The next configuration. -/
def nx : St → St
  | .ar c h t =>
    if h = 0 then .ob c 0 (t - 1)
    else if h % 2 = 1 then .ar c (h / 2) (t + (h / 2 + 1))
    else .ar c (3 * (h / 2) + 1) (t - h / 2 - 1)
  | .ob c r u => if r < c then .ob c (r + 1) (u - 1) else .ar (c + 1) (c + 1) u

theorem nx_zero (c t : Nat) : nx (.ar c 0 t) = .ob c 0 (t - 1) := rfl

theorem nx_even (c m t : Nat) : nx (.ar c (2 * m + 1) t) = .ar c m (t + (m + 1)) := by
  show (if 2 * m + 1 = 0 then _ else _) = _
  rw [if_neg (by omega), if_pos (by omega), show (2 * m + 1) / 2 = m by omega]

theorem nx_odd (c m t : Nat) :
    nx (.ar c (2 * m + 2) t) = .ar c (3 * m + 4) (t - (m + 1) - 1) := by
  show (if 2 * m + 2 = 0 then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega), show (2 * m + 2) / 2 = m + 1 by omega,
    show 3 * (m + 1) + 1 = 3 * m + 4 by omega]

theorem nx_lt {c r : Nat} (u : Nat) (h : r < c) : nx (.ob c r u) = .ob c (r + 1) (u - 1) := by
  show (if r < c then _ else _) = _
  rw [if_pos h]

theorem nx_eq (c u : Nat) : nx (.ob c c u) = .ar (c + 1) (c + 1) u := by
  show (if c < c then _ else _) = _
  rw [if_neg (Nat.lt_irrefl c)]

theorem hcases (h : Nat) : h = 0 ∨ (∃ m, h = 2 * m + 1) ∨ ∃ m, h = 2 * m + 2 := by
  by_cases h0 : h = 0
  · exact Or.inl h0
  · by_cases ho : h % 2 = 1
    · exact Or.inr (Or.inl ⟨h / 2, by omega⟩)
    · exact Or.inr (Or.inr ⟨h / 2 - 1, by omega⟩)

def valid : St → Prop
  | .ar _ _ _ => True
  | .ob c r _ => r ≤ c

def isOb : St → Prop
  | .ar _ _ _ => False
  | .ob _ _ _ => True

theorem nx_valid : ∀ s, valid s → valid (nx s)
  | .ar c h t, _ => by
    rcases hcases h with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [nx_zero]; exact Nat.zero_le c
    · rw [nx_even]; trivial
    · rw [nx_odd]; trivial
  | .ob c r u, hv => by
    change r ≤ c at hv
    by_cases hrc : r < c
    · rw [nx_lt u hrc]; exact hrc
    · rw [show r = c by omega, nx_eq]; trivial

theorem seg : ∀ s, valid s → ∃ pl, 0 < pl ∧ TSeg CM (enc s) pl (enc (nx s)) (isOb s)
  | .ar c h t, _ => by
    have key : Rp CM (enc (.ar c h t)) (enc (nx (.ar c h t))) := by
      rcases hcases h with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [nx_zero]
        exact resetIn c t
      · rw [nx_even]
        exact even c m t
      · rw [nx_odd, show 3 * m + 4 = 3 * (m + 1) + 1 by omega]
        exact odd c m t
    obtain ⟨n, hn, hr⟩ := key
    exact ⟨n, hn, (TSeg.of_run hr).congr (by simp [isOb])⟩
  | .ob c r u, hv => by
    change r ≤ c at hv
    have hz : CM.zrun 0 (enc (.ob c r u)) = some (enc (.ob c r u)) := rfl
    by_cases hrc : r < c
    · obtain ⟨d, hd⟩ : ∃ d, c - r = d + 1 := ⟨c - r - 1, by omega⟩
      have hs : CM.zstep (enc (.ob c r u)) =
          some ⟨15, bcons false (bo (r + 1) bblank), bo d (bcons false (bo (r + 1) (bcons false (bo u bblank))))⟩ := by
        show CM.zstep ⟨14, _, bo (c - r) _⟩ = _
        rw [hd]
        exact zR (q := 14) (q' := 15) (b := true) (w := false) _ _ (by decide)
      obtain ⟨n2, hn2⟩ := copy r d u
      rw [nx_lt u hrc]
      refine ⟨0 + 1 + n2, by omega, (TSeg.of_beep hz rfl hs ?_).congr (by simp [isOb])⟩
      refine hn2.trans ?_
      show some (BZ.mk 14 _ _) = some (BZ.mk 14 _ _)
      rw [show c - (r + 1) = d by omega]
    · have hrc' : r = c := by omega
      subst hrc'
      have hs : CM.zstep (enc (.ob r r u)) =
          some ⟨0, bcons false (bo (r + 1) bblank), bo (r + 1) (bcons false (bo u bblank))⟩ := by
        show CM.zstep ⟨14, _, bo (r - r) _⟩ = _
        rw [Nat.sub_self, bo_zero]
        exact zR (q := 14) (q' := 0) (b := false) (w := false) _ _ (by decide)
      rw [nx_eq]
      exact ⟨0 + 1 + 0, by omega, (TSeg.of_beep hz rfl hs rfl).congr (by simp [isOb])⟩

/-- The configurations at the segment boundaries. -/
def run : Nat → St
  | 0 => .ar 0 0 0
  | n + 1 => nx (run n)

theorem run_valid : ∀ n, valid (run n)
  | 0 => trivial
  | n + 1 => nx_valid _ (run_valid n)

theorem quasihalts_run : Quasihalts CM ↔ ∃ N, ∀ n, N ≤ n → ¬ isOb (run n) := by
  refine quasihalts_of_segs (fun n => enc (run n)) (fun n => isOb (run n))
    (fun n => seg (run n) (run_valid n)) ⟨0, ?_⟩
  show some (BZ.mk 0 bblank bblank) = some (enc (.ar 0 0 0))
  show some (BZ.mk 0 bblank bblank) = some (BZ.mk 0 (bcons false bblank) (bcons false bblank))
  rw [bblank_cons]

/-! ## Collatz -/

theorem step_even (m : Nat) : ZC.collatzStep (2 * m + 2) = m + 1 := by
  unfold ZC.collatzStep; rw [if_pos (by omega)]; omega

theorem step_odd (m : Nat) : ZC.collatzStep (2 * m + 3) = 6 * m + 10 := by
  unfold ZC.collatzStep; rw [if_neg (by omega)]; omega

theorem step_odd2 (m : Nat) : ZC.collatzStep (6 * m + 10) = 3 * m + 5 := by
  unfold ZC.collatzStep; rw [if_pos (by omega)]; omega

theorem repeat_succ' (f : Nat → Nat) : ∀ k a, Nat.repeat f (k + 1) a = Nat.repeat f k (f a)
  | 0, _ => rfl
  | k + 1, a => by
    show f (Nat.repeat f (k + 1) a) = f (Nat.repeat f k (f a))
    rw [repeat_succ' f k a]

/-- `v` reaches 1 in `k` steps. -/
def Reach (v k : Nat) : Prop := Nat.repeat ZC.collatzStep k v = 1

theorem reach_step {v k : Nat} (hv : v ≠ 1) (h : Reach v k) :
    ∃ k', k' < k ∧ Reach (ZC.collatzStep v) k' := by
  cases k with
  | zero => exact absurd h hv
  | succ k =>
    refine ⟨k, by omega, ?_⟩
    unfold Reach at h ⊢
    rw [repeat_succ'] at h
    exact h

theorem reach_back {v k : Nat} (h : Reach (ZC.collatzStep v) k) : Reach v (k + 1) := by
  unfold Reach at h ⊢
  rw [repeat_succ']
  exact h

theorem run_succ (n : Nat) : run (n + 1) = nx (run n) := rfl

/-- The arithmetic segments of input `c + 1` bring the value to 1 if the map does. -/
theorem to_one (c : Nat) : ∀ k i h t, Reach (h + 1) k → run i = .ar c h t →
    ∃ j t', run (i + j) = .ar c 0 t' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i h t hr hi
    rcases (show h = 0 ∨ (∃ m, h = 2 * m + 1) ∨ ∃ m, h = 2 * m + 2 from by
      by_cases h0 : h = 0
      · exact Or.inl h0
      · by_cases ho : h % 2 = 1
        · exact Or.inr (Or.inl ⟨h / 2, by omega⟩)
        · exact Or.inr (Or.inr ⟨h / 2 - 1, by omega⟩)) with h0 | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · subst h0; exact ⟨0, t, hi⟩
    · obtain ⟨k1, hk1, hr1⟩ := reach_step (by omega) hr
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, step_even] at hr1
      obtain ⟨j, t2, hj⟩ := ih k1 hk1 (i + 1) m _ hr1 (by rw [run_succ, hi, nx_even])
      exact ⟨1 + j, t2, by rw [← Nat.add_assoc]; exact hj⟩
    · obtain ⟨k1, hk1, hr1⟩ := reach_step (by omega) hr
      rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega, step_odd] at hr1
      obtain ⟨k2, hk2, hr2⟩ := reach_step (by omega) hr1
      rw [step_odd2, show 3 * m + 5 = 3 * m + 4 + 1 by omega] at hr2
      obtain ⟨j, t2, hj⟩ := ih k2 (by omega) (i + 1) (3 * m + 4) _ hr2 (by rw [run_succ, hi, nx_odd])
      exact ⟨1 + j, t2, by rw [← Nat.add_assoc]; exact hj⟩

/-- A trajectory that never reaches 1 keeps the machine in arithmetic segments. -/
theorem stuck (c : Nat) : ∀ j i h t, (∀ k, ¬ Reach (h + 1) k) → run i = .ar c h t →
    ∃ h' t', (∀ k, ¬ Reach (h' + 1) k) ∧ run (i + j) = .ar c h' t' := by
  intro j
  induction j with
  | zero => intro i h t hr hi; exact ⟨h, t, hr, hi⟩
  | succ j ih =>
    intro i h t hr hi
    have hne : h ≠ 0 := fun e => hr 0 (by subst e; rfl)
    rcases (show (∃ m, h = 2 * m + 1) ∨ ∃ m, h = 2 * m + 2 from by
      by_cases ho : h % 2 = 1
      · exact Or.inl ⟨h / 2, by omega⟩
      · exact Or.inr ⟨h / 2 - 1, by omega⟩) with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hr' : ∀ k, ¬ Reach (m + 1) k := fun k hk => by
        apply hr (k + 1)
        apply reach_back
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, step_even]
        exact hk
      obtain ⟨h', t', h1, h2⟩ := ih (i + 1) m _ hr' (by rw [run_succ, hi, nx_even])
      exact ⟨h', t', h1, by rw [← h2]; congr 1; omega⟩
    · have hr' : ∀ k, ¬ Reach (3 * m + 4 + 1) k := fun k hk => by
        apply hr (k + 1 + 1)
        apply reach_back
        rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega, step_odd]
        apply reach_back
        rw [step_odd2]
        exact hk
      obtain ⟨h', t', h1, h2⟩ := ih (i + 1) (3 * m + 4) _ hr' (by rw [run_succ, hi, nx_odd])
      exact ⟨h', t', h1, by rw [← h2]; congr 1; omega⟩

/-- The reset after value 1: `c + 1` visits to O, then input `c + 2`. -/
theorem reset (c : Nat) : ∀ r i u, r ≤ c → run i = .ob c (c - r) u →
    (∀ s, s ≤ r → isOb (run (i + s))) ∧ ∃ u', run (i + r + 1) = .ar (c + 1) (c + 1) u' := by
  intro r
  induction r with
  | zero =>
    intro i u _ hi
    refine ⟨fun s hs => ?_, u, ?_⟩
    · rw [show s = 0 by omega, Nat.add_zero, hi]; trivial
    · rw [run_succ, hi, Nat.sub_zero, nx_eq]
  | succ r ih =>
    intro i u hr hi
    have h1 : run (i + 1) = .ob c (c - r) (u - 1) := by
      rw [run_succ, hi, nx_lt u (by omega), show c - (r + 1) + 1 = c - r by omega]
    obtain ⟨hob, u', hu⟩ := ih (i + 1) (u - 1) (by omega) h1
    refine ⟨fun s hs => ?_, u', by rw [show i + (r + 1) + 1 = i + 1 + r + 1 by omega]; exact hu⟩
    cases s with
    | zero => rw [Nat.add_zero, hi]; trivial
    | succ s => rw [show i + (s + 1) = i + 1 + s by omega]; exact hob s (by omega)

/-- Input `c + 1` whose trajectory reaches 1: on to input `c + 2`, visiting O on the way. -/
theorem round (c i h t k : Nat) (hr : Reach (h + 1) k) (hi : run i = .ar c h t) :
    ∃ j t', i < j ∧ isOb (run (j - 1)) ∧ run j = .ar (c + 1) (c + 1) t' := by
  obtain ⟨j, t1, hj⟩ := to_one c k i h t hr hi
  have h1 : run (i + j + 1) = .ob c (c - c) (t1 - 1) := by
    rw [run_succ, hj, Nat.sub_self, nx_zero]
  obtain ⟨hob, u', hu⟩ := reset c c (i + j + 1) (t1 - 1) (Nat.le_refl _) h1
  refine ⟨i + j + 1 + c + 1, u', by omega, ?_, hu⟩
  rw [show i + j + 1 + c + 1 - 1 = i + j + 1 + c by omega]
  exact hob c (Nat.le_refl _)

theorem least (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m :=
  Classical.byContradiction fun hc => by
    have : ∀ n, ¬ P n := fun n =>
      Nat.strongRecOn (motive := fun n => ¬ P n) n fun n ih hp => hc ⟨n, hp, ih⟩
    obtain ⟨n, hn⟩ := h
    exact this n hn

theorem quasihalts_iff : Quasihalts CM ↔ ¬ ZC.Collatz := by
  rw [quasihalts_run]
  constructor
  · rintro ⟨N, hN⟩ hC
    have all : ∀ c, ∃ i t, c ≤ i ∧ run i = .ar c c t := by
      intro c
      induction c with
      | zero => exact ⟨0, 0, Nat.le_refl _, rfl⟩
      | succ c ih =>
        obtain ⟨i, t, hi, hr⟩ := ih
        obtain ⟨k, hk⟩ := hC (c + 1) (by omega)
        obtain ⟨j, t', hij, -, hj⟩ := round c i c t k hk hr
        exact ⟨j, t', by omega, hj⟩
    obtain ⟨i, t, hi, hr⟩ := all N
    obtain ⟨k, hk⟩ := hC (N + 1) (by omega)
    obtain ⟨j, t', hij, hob, -⟩ := round N i N t k hk hr
    exact hN (j - 1) (by omega) hob
  · intro hC
    have hex : ∃ c, ∀ k, ¬ Reach (c + 1) k :=
      Classical.byContradiction fun hn => hC fun n hn1 => by
        obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
        exact Classical.byContradiction fun hk =>
          hn ⟨c, fun k hr => hk ⟨k, hr⟩⟩
    obtain ⟨b, hb, hmin⟩ := least _ hex
    have reach : ∀ c, c ≤ b → ∃ i t, run i = .ar c c t := by
      intro c
      induction c with
      | zero => intro _; exact ⟨0, 0, rfl⟩
      | succ c ih =>
        intro hc
        obtain ⟨i, t, hr⟩ := ih (by omega)
        obtain ⟨k, hk⟩ : ∃ k, Reach (c + 1) k :=
          Classical.byContradiction fun hn => hmin c (by omega) fun k hk => hn ⟨k, hk⟩
        obtain ⟨j, t', -, -, hj⟩ := round c i c t k hk hr
        exact ⟨j, t', hj⟩
    obtain ⟨i, t, hr⟩ := reach b (Nat.le_refl _)
    refine ⟨i, fun n hn hob => ?_⟩
    obtain ⟨h', t', -, e⟩ := stuck b (n - i) i b t hb hr
    rw [show i + (n - i) = n by omega] at e
    rw [e] at hob
    exact hob

end Col
end ZP

namespace ZC

theorem collatzQuasihalts_iff : Quasihalts collatzMachine ↔ ¬ Collatz :=
  (quasihalts_iff collatzMachine).trans ZP.Col.quasihalts_iff

end ZC
