module

public import ZP.Cryptid.GilbreathSeg
public import ZP.Cryptid.CertGilbreath

@[expose] public section

/-!
# The Gilbreath machine halts iff some difference row of the primes starts with something other than 1

`gilbreathLogic` (`cryptids/gilbreath.py`) keeps `M 1^d M 1^m W  B..B  L` on its tape: a mirrored prime
generator (`m` the candidate, `d` the trial divisor; it grows leftwards, so `W` stays put), a gap of
at least two blanks, and the array `L` of entries `1^v M`. For each prime `p` the array, the last
column `[R₀[j], R₁[j - 1], …, R_j[0]]` of the difference rows of the primes before `p`, becomes that
of the primes up to `p`: a new block `p`, then one round per old entry `A` against the last new
entry `B`, which appends `|A - B|`. Then the last entry, `R_{j+1}[0]`, must be `1`. The segments are
`ZP/Cryptid/GilbreathSeg.lean` (`formal/scripts/gen_gilbreath.py`).
-/

namespace ZP.GB

open ZP.Cry

/-- List normal form. -/
theorem rep_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x :=
  List.replicate_append_replicate.symm

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm,
  rep_add, Nat.zero_add, Nat.add_zero] at *)

/-! ## The prime generator -/

/-- Compare `m` with `d`, head on `W`; `T` lies past the blank right of `W`. -/
def cfgC (d m : Nat) (T : List Nat) : ZC :=
  hd QGilbreath.«cm0» (1 :: (List.replicate d 3 ++ 1 :: (List.replicate m 3 ++ [1]))) (0 :: T)

/-- The compare loop: `k` units of each marked, the head on the last unmarked unit of `m`. -/
def cM (a b k : Nat) (T : List Nat) : ZC :=
  hd QGilbreath.«cmM» (1 :: (List.replicate a 3 ++ List.replicate k 2 ++ 1 :: (List.replicate b 3 ++ [3])))
    (List.replicate k 2 ++ 1 :: 0 :: T)

/-- `m = d` is a prime. -/
def cfgPR (d : Nat) (T : List Nat) : ZC :=
  hdR QGilbreath.«PR» (1 :: (List.replicate d 3 ++ 1 :: List.replicate d 3)) (1 :: 0 :: T)

/-- On to the trial division of `m` by `d`. -/
def cfgMI (d m : Nat) (T : List Nat) : ZC :=
  hdR QGilbreath.«mdinit» (1 :: (List.replicate d 3 ++ 1 :: List.replicate m 3)) (1 :: 0 :: T)

theorem cmLoop (T : List Nat) (hT : W0123 T) : ∀ t a b k, LL.Reach (cM (a + t) (b + t) k T) (cM a b (k + t) T) := by
  intro t
  induction t with
  | zero => intro a b k; exact LTM.Reach.refl LL _
  | succ t ih =>
    intro a b k
    have h1 := cmPair T (a + t) (b + t) k hT
    have h2 := ih a b (k + 1)
    rw [show k + (t + 1) = k + 1 + t by omega]
    unfold cM at *
    rw [show a + (t + 1) = a + t + 1 by omega, show b + (t + 1) = b + t + 1 by omega]
    cnorm
    exact h1.trans h2

theorem cmBegin (T : List Nat) (hT : W0123 T) (d m : Nat) :
    LL.Reach (cfgC d (m + 1) T) (cM d m 0 T) := by
  have h := cmStart T d m hT
  unfold cfgC cM
  cnorm
  exact h

theorem cmpEq (T : List Nat) (hT : W0123 T) (c : Nat) : LL.Reach (cfgC (c + 1) (c + 1) T) (cfgPR (c + 1) T) := by
  have h1 := cmBegin T hT (c + 1) c
  have h2 := cmLoop T hT c 1 0 0
  have h3 := cmEq T c hT
  unfold cM cfgPR at *
  cnorm
  exact h1.trans (h2.trans h3)

theorem cmpNe (T : List Nat) (hT : W0123 T) (d m : Nat) (hd : 1 ≤ d) (hm : 1 ≤ m) (hne : d ≠ m) :
    LL.Reach (cfgC d m T) (cfgMI d m T) := by
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  have h1 := cmBegin T hT d c
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- `m > d`
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 + e := ⟨c - e - 1, by omega⟩
    have h2 := cmLoop T hT (e + 1) 0 b 0
    have h3 := cmDexh T b e hT
    rw [show b + (e + 1) = b + 1 + e by omega] at h2
    unfold cM cfgMI at *
    cnorm
    exact h1.trans (h2.trans h3)
  · -- `m < d`
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 + c := ⟨d - c - 2, by omega⟩
    have h2 := cmLoop T hT c (e + 2) 0 0
    have h3 := cmMexh T e c hT
    unfold cM cfgMI at *
    cnorm
    exact h1.trans (h2.trans h3)

/-- The trial division: the hole `h` cells from the right of `d = a + 1 + h`, the head on the next
unit of `m` (`j` more before it, `k` done). -/
def cMs (a h j k : Nat) (T : List Nat) : ZC :=
  hd QGilbreath.«mdscan» (1 :: (List.replicate a 3 ++ 2 :: (List.replicate h 3 ++ 1 :: (List.replicate j 3 ++ [3]))))
    (List.replicate k 2 ++ 1 :: 0 :: T)

/-- `d ∤ m`: on to `d + 1`. -/
def cfgINC (d m : Nat) (T : List Nat) : ZC :=
  hdR QGilbreath.«INCD0» (1 :: (List.replicate d 3 ++ 1 :: List.replicate m 3)) (1 :: 0 :: T)

/-- On to the next candidate (head on the last unit of `m + 1`). -/
def cfgNC (d m : Nat) (T : List Nat) : ZC :=
  hd QGilbreath.«NC1» (1 :: (List.replicate d 3 ++ 1 :: (List.replicate m 3 ++ [3]))) (1 :: 0 :: T)

theorem mdLoop (T : List Nat) (hT : W0123 T) : ∀ j a h k, 1 ≤ a + h →
    ((h + j + 1) % (a + 1 + h) = 0 → LL.Reach (cMs a h j k T) (cfgNC (a + 1 + h) (j + k) T)) ∧
    ((h + j + 1) % (a + 1 + h) ≠ 0 → LL.Reach (cMs a h j k T) (cfgINC (a + 1 + h) (j + k + 1) T)) := by
  intro j
  induction j with
  | zero =>
    intro a h k hah
    rcases a with _ | a
    · -- the hole wraps: `d ∣ m`
      obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      have hz : (h + 1 + 0 + 1) % (0 + 1 + (h + 1)) = 0 := by
        rw [show h + 1 + 0 + 1 = 0 + 1 + (h + 1) by omega]; exact Nat.mod_self _
      refine ⟨fun _ => ?_, fun hm => (hm hz).elim⟩
      have := mdLastW T h k hT
      unfold cMs cfgNC
      rw [show 0 + 1 + (h + 1) = h + 2 by omega, Nat.zero_add]
      cnorm
      exact this
    · refine ⟨fun hm => absurd hm ?_, fun _ => ?_⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rcases h with _ | h
      · have := mdLast0 T a k hT
        unfold cMs cfgINC
        rw [show a + 1 + 1 + 0 = a + 2 by omega, Nat.zero_add]
        cnorm
        exact this
      · have := mdLast1 T a h k hT
        unfold cMs cfgINC
        rw [show a + 1 + 1 + (h + 1) = a + h + 3 by omega, Nat.zero_add]
        cnorm
        exact this
  | succ j ih =>
    intro a h k hah
    rcases a with _ | a
    · obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      have h1 := mdWrap T h j k hT
      have ⟨i1, i2⟩ := ih (h + 1) 0 (k + 1) (by omega)
      have e : (h + 1 + (j + 1) + 1) % (0 + 1 + (h + 1)) = (0 + j + 1) % (h + 1 + 1 + 0) := by
        rw [show h + 1 + (j + 1) + 1 = (j + 1) + (h + 2) by omega, show 0 + 1 + (h + 1) = h + 2 by omega,
          show h + 1 + 1 + 0 = h + 2 by omega, Nat.add_mod_right, Nat.zero_add]
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have r := i1 (by rw [← e]; exact hm)
        rw [show h + 1 + 1 + 0 = 0 + 1 + (h + 1) by omega, show j + (k + 1) = j + 1 + k by omega] at r
        unfold cMs at *
        cnorm
        exact h1.trans r
      · have r := i2 (by rw [← e]; exact hm)
        rw [show h + 1 + 1 + 0 = 0 + 1 + (h + 1) by omega, show j + (k + 1) = j + 1 + k by omega] at r
        unfold cMs at *
        cnorm
        exact h1.trans r
    · have h1 := mdStep T a h j k hT
      have ⟨i1, i2⟩ := ih a (h + 1) (k + 1) (by omega)
      have e : (h + (j + 1) + 1) % (a + 1 + 1 + h) = (h + 1 + j + 1) % (a + 1 + (h + 1)) := by
        rw [show h + (j + 1) + 1 = h + 1 + j + 1 by omega, show a + 1 + 1 + h = a + 1 + (h + 1) by omega]
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have r := i1 (by rw [← e]; exact hm)
        rw [show a + 1 + (h + 1) = a + 1 + 1 + h by omega, show j + (k + 1) = j + 1 + k by omega] at r
        unfold cMs at *
        cnorm
        exact h1.trans r
      · have r := i2 (by rw [← e]; exact hm)
        rw [show a + 1 + (h + 1) = a + 1 + 1 + h by omega, show j + (k + 1) = j + 1 + k by omega] at r
        unfold cMs at *
        cnorm
        exact h1.trans r

/-- `m` against `d`: `d ∣ m` or `d + 1`. -/
theorem modPhase (T : List Nat) (hT : W0123 T) (d m : Nat) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (m % d = 0 → LL.Reach (cfgMI d m T) (cfgNC d (m - 1) T)) ∧
    (m % d ≠ 0 → LL.Reach (cfgMI d m T) (cfgC (d + 1) m T)) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 + 0 + 1 := ⟨d - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  have h0 := mdInit T (a + 1) b hT
  have ⟨i1, i2⟩ := mdLoop T hT b (a + 1) 0 0 (by omega)
  have h3 := incd T (a + 1 + 0 + 1) b hT
  rw [Nat.zero_add, Nat.add_zero, show b + 1 - 1 = b by omega] at *
  unfold cMs cfgMI cfgINC cfgC at *
  cnorm
  exact ⟨fun hm => h0.trans (i1 hm), fun hm => h0.trans ((i2 hm).trans h3)⟩

/-- The next candidate: `m + 1`, `d = 2`. -/
theorem ncPhase (T : List Nat) (hT : W0123 T) (d m : Nat) (hd : 2 ≤ d) :
    LL.Reach (cfgNC d m T) (cfgC 2 (m + 2) T) := by
  unfold cfgNC cfgC
  rcases d with _ | _ | _ | _ | e
  · omega
  · omega
  · have := nc2 T m hT; cnorm; exact this
  · have := nc3 T m hT; cnorm; exact this
  · have := nc4 T e m hT; cnorm; exact this

/-- The search from `d`: a prime reaches `PR`, a composite the next-candidate pass. -/
theorem trial (T : List Nat) (hT : W0123 T) (m : Nat) : ∀ t d, d + t = m → 2 ≤ d →
    (∀ d', 2 ≤ d' → d' < d → m % d' ≠ 0) →
    (ZC.IsPrime m → LL.Reach (cfgC d m T) (cfgPR m T)) ∧
    (¬ ZC.IsPrime m → ∃ d', 2 ≤ d' ∧ LL.Reach (cfgC d m T) (cfgNC d' (m - 1) T)) := by
  intro t
  induction t with
  | zero =>
    intro d hdm hd hlow
    rw [Nat.add_zero] at hdm
    subst hdm
    have hp : ZC.IsPrime d := ⟨hd, fun d' h1 h2 => hlow d' h2 h1⟩
    obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    exact ⟨fun _ => cmpEq T hT c, fun h => absurd hp h⟩
  | succ t ih =>
    intro d hdm hd hlow
    have h1 := cmpNe T hT d m (by omega) (by omega) (by omega)
    have ⟨m1, m2⟩ := modPhase T hT d m hd (by omega)
    by_cases hdiv : m % d = 0
    · have hnp : ¬ ZC.IsPrime m := fun hp => hp.2 d (by omega) hd hdiv
      exact ⟨fun hp => absurd hp hnp, fun _ => ⟨d, hd, h1.trans (m1 hdiv)⟩⟩
    · have ⟨i1, i2⟩ := ih (d + 1) (by omega) (by omega) fun d' h1 h2 => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h | h
        · exact hlow d' h1 h
        · subst h; exact hdiv
      refine ⟨fun hp => h1.trans ((m2 hdiv).trans (i1 hp)), fun hp => ?_⟩
      obtain ⟨d', hd', r⟩ := i2 hp
      exact ⟨d', hd', h1.trans ((m2 hdiv).trans r)⟩

/-! ## The array -/

/-- The array entries `1^v M`. -/
def enc : List Nat → List Nat
  | [] => []
  | v :: L => List.replicate v 3 ++ 1 :: enc L

theorem enc_snoc (L : List Nat) (v : Nat) : enc (L ++ [v]) = enc L ++ (List.replicate v 3 ++ [1]) := by
  induction L with
  | nil => simp [enc]
  | cons a L ih => simp only [List.cons_append, enc, ih, List.append_assoc]

theorem enc_append (L L' : List Nat) : enc (L ++ L') = enc L ++ enc L' := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append, enc, ih, List.append_assoc]

theorem enc_w (L : List Nat) : W13 (enc L) := by
  induction L with
  | nil => exact W13.nil
  | cons a L ih => exact W13.app (W13.rep (by decide)) (W13.cons (by decide) ih)

/-- The generator at a prime `p`. -/
def gen (p : Nat) : List Nat := 1 :: (List.replicate p 3 ++ 1 :: (List.replicate p 3 ++ [1]))

theorem gen_w (p : Nat) : W13 (gen p) :=
  W13.cons (by decide) (W13.app (W13.rep (by decide)) (W13.cons (by decide)
    (W13.app (W13.rep (by decide)) (W13.cons (by decide) W13.nil))))

/-- The gap: at least two blanks. -/
def gapL (g : Nat) : List Nat := 0 :: (List.replicate g 0 ++ [0])

/-- Copying `p`: `j` units marked, the new block `1^b M`, head on `W`. -/
def cX (d a j b g x : Nat) (Y : List Nat) : ZC :=
  hd QGilbreath.«XB3» (1 :: (List.replicate d 3 ++ 1 :: (List.replicate a 3 ++ List.replicate j 2 ++ [1])))
    (0 :: (List.replicate g 0 ++ 0 :: (3 :: 3 :: (List.replicate x 3 ++ 1 :: (Y ++ 0 :: (List.replicate b 3 ++ [1]))))))

theorem xfLoop (Y : List Nat) (hY : W13 Y) (d g x : Nat) : ∀ t a j b,
    LL.Reach (cX d (a + t) j b g x Y) (cX d a (j + t) (b + t) g x Y) := by
  intro t
  induction t with
  | zero => intro a j b; exact LTM.Reach.refl LL _
  | succ t ih =>
    intro a j b
    have h1 := xfStep Y d (a + t) j g x b hY
    have h2 := ih a (j + 1) (b + 1)
    rw [show j + (t + 1) = j + 1 + t by omega, show b + (t + 1) = b + 1 + t by omega]
    rw [show a + (t + 1) = a + t + 1 by omega]
    unfold cX at *
    cnorm
    exact h1.trans h2

/-- A round: `A = i + u` (`i` marked) against `B = i + s`, `Y` the later old entries, `Z` the
earlier new ones. -/
def cP (G : List Nat) (g i u s : Nat) (Y Z : List Nat) : ZC :=
  hdR QGilbreath.«SA» (G ++ gapL g)
    (List.replicate i 2 ++ List.replicate u 3 ++ 1 :: (Y ++ 0 :: (Z ++ List.replicate s 3 ++ List.replicate i 2 ++ [1])))

/-- The prime into a new block, and the first pairing. -/
theorem transfer (Y : List Nat) (hY : W13 Y) (a g x : Nat) :
    LL.Reach (cfgPR (a + 1) (List.replicate g 0 ++ 0 :: (List.replicate (x + 2) 3 ++ 1 :: Y)))
      (cP (gen (a + 1)) g 1 (x + 1) a Y []) := by
  have h1 := xfFirst Y (a + 1) a g x hY
  have h2 := xfLoop Y hY (a + 1) g x a 0 1 1
  have h3 := xfExit Y (a + 1) (a + 1) g x a hY
  rw [show 1 + a = a + 1 by omega] at h2
  unfold cfgPR cX cP gen gapL at *
  cnorm
  exact h1.trans (h2.trans h3)

theorem pairLoop (G Y Z : List Nat) (hG : W13 G) (hY : W13 Y) (hZ : W13 Z) (g : Nat) : ∀ t i u s,
    LL.Reach (cP G g i (u + t) (s + t) Y Z) (cP G g (i + t) u s Y Z) := by
  intro t
  induction t with
  | zero => intro i u s; exact LTM.Reach.refl LL _
  | succ t ih =>
    intro i u s
    have h1 := pairStep G Y Z g i (u + t) (s + t) hG hY hZ
    have h2 := ih (i + 1) u s
    rw [show i + (t + 1) = i + 1 + t by omega, show u + (t + 1) = u + t + 1 by omega,
      show s + (t + 1) = s + t + 1 by omega]
    unfold cP gapL at *
    cnorm
    exact h1.trans h2

/-- Copying the rest of `B` to `D`. -/
def cE1 (G : List Nat) (g i s c j : Nat) (Y Z : List Nat) : ZC :=
  hd QGilbreath.«E1c» (G ++ gapL g ++ List.replicate i 2 ++ 1 :: (Y ++ 0 :: (Z ++ List.replicate s 3 ++ List.replicate c 2 ++ [1])))
    (List.replicate j 2)

theorem cbLoop (G Y Z : List Nat) (hG : W13 G) (hY : W13 Y) (hZ : W13 Z) (g i : Nat) : ∀ t s c j,
    LL.Reach (cE1 G g i (s + t) c j Y Z) (cE1 G g i s (c + t) (j + t) Y Z) := by
  intro t
  induction t with
  | zero => intro s c j; exact LTM.Reach.refl LL _
  | succ t ih =>
    intro s c j
    have h1 := cbStep G Y Z g i (s + t) c j hG hY hZ
    have h2 := ih s (c + 1) (j + 1)
    rw [show c + (t + 1) = c + 1 + t by omega, show j + (t + 1) = j + 1 + t by omega,
      show s + (t + 1) = s + t + 1 by omega]
    unfold cE1 gapL at *
    cnorm
    exact h1.trans h2

/-- Copying the rest of `A` to `D`. -/
def cA (G : List Nat) (g c a e j : Nat) (Y Z : List Nat) : ZC :=
  hdR QGilbreath.«SA2» (G ++ gapL g)
    (List.replicate c 2 ++ List.replicate a 3 ++ 1 :: (Y ++ 0 :: (Z ++ List.replicate e 2 ++ 1 :: List.replicate j 2)))

theorem caLoop (G Y Z : List Nat) (hG : W13 G) (hY : W13 Y) (hZ : W13 Z) (g e : Nat) : ∀ t c a j,
    LL.Reach (cA G g c (a + t) e j Y Z) (cA G g (c + t) a e (j + t) Y Z) := by
  intro t
  induction t with
  | zero => intro c a j; exact LTM.Reach.refl LL _
  | succ t ih =>
    intro c a j
    have h1 := caStep G Y Z g c (a + t) e j hG hY hZ
    have h2 := ih (c + 1) a (j + 1)
    rw [show c + (t + 1) = c + 1 + t by omega, show j + (t + 1) = j + 1 + t by omega,
      show a + (t + 1) = a + t + 1 by omega]
    unfold cA gapL at *
    cnorm
    exact h1.trans h2

/-- At `SA`: the old entries `Y`, the new ones. -/
def cEnd (G : List Nat) (g : Nat) (Y new : List Nat) : ZC :=
  hdR QGilbreath.«SA» (G ++ gapL g) (Y ++ 0 :: enc new)

/-- One round appends `|B - A|`. -/
theorem round (G Y : List Nat) (hG : W13 G) (hY : W13 Y) (newZ : List Nat) (g i u s : Nat) :
    ∃ g', LL.Reach (cP G g i u s Y (enc newZ)) (cEnd G g' Y (newZ ++ [i + s, ZC.absDiff (i + s) (i + u)])) := by
  have hZ := enc_w newZ
  rcases Nat.lt_or_ge s u with hsu | hus
  rotate_left
  · -- `A ≤ B`
    obtain ⟨r, rfl⟩ : ∃ r, s = r + u := ⟨s - u, by omega⟩
    have h1 := pairLoop G Y (enc newZ) hG hY hZ g u i 0 r
    have h2 := x1Entry G Y (enc newZ) g (i + u) r hG hY hZ
    have h3 := cbLoop G Y (enc newZ) hG hY hZ g (i + u) r 0 (i + u) 0
    have hD : ZC.absDiff (i + (r + u)) (i + u) = r := by unfold ZC.absDiff; omega
    refine ⟨g + 1 + (i + u), ?_⟩
    rw [hD]
    rcases List.eq_nil_or_concat newZ with rfl | ⟨zs, z, rfl⟩ <;> try simp only [List.concat_eq_append] at *
    · have h4 := cbExitE G Y g (i + u) (i + u + r) r hG hY
      unfold cP cE1 cEnd gapL enc at *
      rw [show i + (r + u) = i + u + r by omega]
      cnorm
      exact h1.trans (h2.trans (h3.trans h4))
    · have h4 := cbExitZ G Y (enc zs ++ List.replicate z 3) g (i + u) (i + u + r) r hG hY
        (W13.app (enc_w zs) (W13.rep (by decide)))
      unfold cP cE1 cEnd gapL at *
      rw [show i + (r + u) = i + u + r by omega]
      simp only [enc_append, enc] at *
      cnorm
      exact h1.trans (h2.trans (h3.trans h4))
  · -- `A > B`
    obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 + s := ⟨u - s - 1, by omega⟩
    have h1 := pairLoop G Y (enc newZ) hG hY hZ g s i (a + 1) 0
    have h3 := caLoop G Y (enc newZ) hG hY hZ g (i + s) a (i + s + 1) 0 1
    have hD : ZC.absDiff (i + s) (i + (a + 1 + s)) = a + 1 := by unfold ZC.absDiff; omega
    refine ⟨g + 1 + (i + (a + 1 + s)), ?_⟩
    rw [hD]
    rcases List.eq_nil_or_concat newZ with rfl | ⟨zs, z, rfl⟩ <;> try simp only [List.concat_eq_append] at *
    · have h2 := x2EntryE G Y g (i + s) a hG hY
      have h4 := caExitE G Y g (i + s + 1 + a) (i + s) (1 + a) hG hY
      unfold cP cA cEnd gapL enc at *
      rw [show i + (a + 1 + s) = i + s + 1 + a by omega]
      cnorm
      exact h1.trans (h2.trans (h3.trans h4))
    · have hZ' : W13 (enc zs ++ List.replicate z 3) := W13.app (enc_w zs) (W13.rep (by decide))
      have h2 := x2EntryZ G Y (enc zs ++ List.replicate z 3) g (i + s) a hG hY hZ'
      have h4 := caExitZ G Y (enc zs ++ List.replicate z 3) g (i + s + 1 + a) (i + s) (1 + a) hG hY hZ'
      unfold cP cA cEnd gapL at *
      rw [show i + (a + 1 + s) = i + s + 1 + a by omega]
      simp only [enc_append, enc] at *
      cnorm
      exact h1.trans (h2.trans (h3.trans h4))

/-- The rest of the new entries after `x`, against the old entries. -/
def go : List Nat → Nat → List Nat
  | [], _ => []
  | l :: L, x => ZC.absDiff x l :: go L (ZC.absDiff x l)

theorem rounds (G : List Nat) (hG : W13 G) : ∀ old newZ b g, ∃ g',
    LL.Reach (cEnd G g (enc old) (newZ ++ [b])) (cEnd G g' [] (newZ ++ b :: go old b)) := by
  intro old
  induction old with
  | nil => intro newZ b g; exact ⟨g, by simpa [go, cEnd, enc] using LTM.Reach.refl LL _⟩
  | cons A old ih =>
    intro newZ b g
    obtain ⟨g1, h1⟩ := round G (enc old) hG (enc_w old) newZ g 0 A b
    obtain ⟨g2, h2⟩ := ih (newZ ++ [b]) (ZC.absDiff b A) g1
    refine ⟨g2, ?_⟩
    simp only [Nat.zero_add] at h1
    have e : newZ ++ [b, ZC.absDiff b A] = newZ ++ [b] ++ [ZC.absDiff b A] := by simp
    rw [e] at h1
    have e2 : newZ ++ [b] ++ ZC.absDiff b A :: go old (ZC.absDiff b A) = newZ ++ b :: go (A :: old) b := by
      simp [go]
    rw [e2] at h2
    have e3 : cEnd G g (enc (A :: old)) (newZ ++ [b]) = cP G g 0 A b (enc old) (enc newZ) := by
      unfold cEnd cP; rw [enc_snoc]; simp only [enc]; cnorm
    rw [e3]
    exact h1.trans h2

/-- The last entry is 1: back to the generator. -/
theorem checkOne (p g : Nat) (zs : List Nat) (z : Nat) :
    LL.Reach (cEnd (gen (p + 1)) g [] (zs ++ [z, 1]))
      (cfgNC (p + 1) p (List.replicate g 0 ++ 0 :: 0 :: enc (zs ++ [z, 1]))) := by
  have h := ckOne (enc zs ++ List.replicate z 3) (p + 1) p g (W13.app (enc_w zs) (W13.rep (by decide)))
  unfold cEnd cfgNC gen gapL at *
  simp only [enc_append, enc] at *
  cnorm
  exact h

/-- The last entry is not 1: a specified halt. -/
theorem checkHalt (G : List Nat) (hG : W13 G) (g : Nat) (zs : List Nat) (z v : Nat) (hv : v ≠ 1) :
    ∃ q A x R, LL.Reach (cEnd G g [] (zs ++ [z, v])) (hd q (A ++ [x]) R) ∧ (q, x) ∈ gilbreathHalt := by
  have hZ : W13 (enc zs ++ List.replicate z 3) := W13.app (enc_w zs) (W13.rep (by decide))
  rcases v with _ | _ | r
  · have h := ckZero G (enc zs ++ List.replicate z 3) g hG hZ
    refine ⟨QGilbreath.«K0», G ++ gapL g ++ 0 :: (enc zs ++ List.replicate z 3), 1, [1], ?_, by decide⟩
    unfold cEnd gapL at *
    simp only [enc_append, enc] at *
    cnorm
    exact h
  · exact absurd rfl hv
  · have h := ckBig G (enc zs ++ List.replicate z 3) g r hG hZ
    refine ⟨QGilbreath.«K1», G ++ gapL g ++ 0 :: (enc zs ++ List.replicate z 3 ++ 1 :: List.replicate r 3), 3, [3, 1], ?_,
      by decide⟩
    unfold cEnd gapL at *
    simp only [enc_append, enc] at *
    cnorm
    exact h

/-! ## The last column of the difference rows -/

/-- The last entry (`0` for `[]`). -/
def last : List Nat → Nat
  | [] => 0
  | [a] => a
  | _ :: b :: t => last (b :: t)

theorem last_snoc (p : Nat) : ∀ l : List Nat, last (l ++ [p]) = p
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    show last (b :: t ++ [p]) = p
    exact last_snoc p (b :: t)

theorem last_mem : ∀ l : List Nat, l ≠ [] → last l ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp [last]
  | a :: b :: t, _ => List.mem_cons_of_mem a (last_mem (b :: t) (List.cons_ne_nil _ _))

theorem length_diffs : ∀ l : List Nat, (ZC.diffs l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [ZC.diffs, List.length_cons, length_diffs (b :: t)]
    omega

/-- The last column of the difference rows: `[last l, last (diffs l), …]`. -/
def lc (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | a :: t => last (a :: t) :: lc (ZC.diffs (a :: t))
termination_by l.length
decreasing_by simp only [length_diffs, List.length_cons]; omega

theorem lc_nil : lc [] = [] := by rw [lc]

theorem lc_cons (a : Nat) (t : List Nat) : lc (a :: t) = last (a :: t) :: lc (ZC.diffs (a :: t)) := by
  rw [lc]

theorem lc_ne (l : List Nat) (h : l ≠ []) : lc l = last l :: lc (ZC.diffs l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact lc_cons a t

theorem diffs_snoc (p : Nat) : ∀ l : List Nat, l ≠ [] →
    ZC.diffs (l ++ [p]) = ZC.diffs l ++ [ZC.absDiff p (last l)]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: t, _ => by
    simp only [List.cons_append, ZC.diffs]
    rw [← List.cons_append, diffs_snoc p (b :: t) (List.cons_ne_nil _ _)]
    rfl

/-- The new array after `p`. -/
def step (L : List Nat) (p : Nat) : List Nat := p :: go L p

/-- The machine's update is the last column of the rows with `p` appended. -/
theorem lc_snoc : ∀ n (l : List Nat), l.length ≤ n → ∀ p, lc (l ++ [p]) = step (lc l) p := by
  intro n
  induction n with
  | zero =>
    intro l hl p
    have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e
    simp [lc_cons, lc_nil, step, go, last, ZC.diffs]
  | succ n ih =>
    intro l hl p
    rcases l.eq_nil_or_concat with rfl | ⟨l', a, rfl⟩
    · simp [lc_cons, lc_nil, step, go, last, ZC.diffs]
    simp only [List.concat_eq_append] at *
    have hne : l' ++ [a] ≠ [] := by simp
    rw [lc_ne _ (by simp), last_snoc, diffs_snoc p _ hne,
      ih _ (by rw [length_diffs]; simp at hl ⊢; omega), lc_ne _ hne]
    rfl

theorem diffRow_succ' : ∀ k (l : List Nat), ZC.diffRow l (k + 1) = ZC.diffRow (ZC.diffs l) k := by
  intro k
  induction k with
  | zero => intro l; rfl
  | succ k ih => intro l; show ZC.diffs (ZC.diffRow l (k + 1)) = ZC.diffs (ZC.diffRow (ZC.diffs l) k); rw [ih]

theorem length_diffRow (l : List Nat) : ∀ k, (ZC.diffRow l k).length = l.length - k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => show (ZC.diffs _).length = _; rw [length_diffs, ih]; omega

theorem lc_ne_nil (l : List Nat) (h : l ≠ []) : lc l ≠ [] := by rw [lc_ne l h]; simp

/-- The last entry of the last column heads the last row. -/
theorem lc_last : ∀ n (l : List Nat), l.length = n + 1 → (ZC.diffRow l n).head? = some (last (lc l)) := by
  intro n
  induction n with
  | zero =>
    intro l hl
    match l, hl with
    | [a], _ => simp [ZC.diffRow, lc_cons, lc_nil, last, ZC.diffs]
  | succ n ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl
    have hd : ZC.diffs l ≠ [] := by
      intro h; have := length_diffs l; rw [h] at this; simp at this; omega
    rw [diffRow_succ', ih _ (by rw [length_diffs]; omega), lc_ne l hne]
    obtain ⟨y, ys, e⟩ : ∃ y ys, lc (ZC.diffs l) = y :: ys := by
      cases h : lc (ZC.diffs l) with
      | nil => exact absurd h (lc_ne_nil _ hd)
      | cons y ys => exact ⟨y, ys, rfl⟩
    rw [e]
    rfl

theorem diffs_append (t : List Nat) : ∀ l : List Nat, l ≠ [] → ∃ u, ZC.diffs (l ++ t) = ZC.diffs l ++ u
  | [], h => absurd rfl h
  | [a], _ => ⟨ZC.diffs (a :: t), by simp [ZC.diffs]⟩
  | a :: b :: r, _ => by
    obtain ⟨u, hu⟩ := diffs_append t (b :: r) (List.cons_ne_nil _ _)
    refine ⟨u, ?_⟩
    simp only [List.cons_append, ZC.diffs] at hu ⊢
    rw [hu]

theorem diffRow_append (l t : List Nat) : ∀ k, k < l.length → ∃ u, ZC.diffRow (l ++ t) k = ZC.diffRow l k ++ u := by
  intro k
  induction k with
  | zero => intro _; exact ⟨t, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hu⟩ := ih (by omega)
    have hne : ZC.diffRow l k ≠ [] := by
      intro h; have := length_diffRow l k; rw [h] at this; simp at this; omega
    obtain ⟨u', hu'⟩ := diffs_append u _ hne
    exact ⟨u', by show ZC.diffs _ = ZC.diffs _ ++ _; rw [hu, hu']⟩

theorem head_diffRow_append (l t : List Nat) (k : Nat) (hk : k < l.length) :
    (ZC.diffRow (l ++ t) k).head? = (ZC.diffRow l k).head? := by
  obtain ⟨u, hu⟩ := diffRow_append l t k hk
  have hne : ZC.diffRow l k ≠ [] := by
    intro h; have := length_diffRow l k; rw [h] at this; simp at this; omega
  rw [hu]
  cases h : ZC.diffRow l k with
  | nil => exact absurd h hne
  | cons y ys => rfl

/-! ## The primes -/

theorem pb_succ (n : Nat) :
    ZC.primesBelow (n + 1) = ZC.primesBelow n ++ (if ZC.IsPrime n then [n] else []) := by
  unfold ZC.primesBelow
  rw [List.range_succ, List.filter_append]
  by_cases h : ZC.IsPrime n <;> simp [h]

theorem mem_pb {x n : Nat} : x ∈ ZC.primesBelow n ↔ ZC.IsPrime x ∧ x < n := by
  unfold ZC.primesBelow
  simp [List.mem_filter, List.mem_range, And.comm]

theorem two_prime : ZC.IsPrime 2 := ⟨Nat.le_refl 2, fun d h1 h2 => by omega⟩

theorem pb_ne (n : Nat) (h : 3 ≤ n) : ZC.primesBelow n ≠ [] := by
  intro e
  have : 2 ∈ ZC.primesBelow n := mem_pb.2 ⟨two_prime, by omega⟩
  rw [e] at this
  simp at this

/-- The check at the prime `p`: the last entry of the new array is `1`. -/
def Check (p : Nat) : Prop := last (step (lc (ZC.primesBelow p)) p) = 1

theorem gilbreath_iff : ZC.Gilbreath ↔ ∀ p, ZC.IsPrime p → 3 ≤ p → Check p := by
  constructor
  · intro hG p hp h3
    have e : ZC.primesBelow (p + 1) = ZC.primesBelow p ++ [p] := by rw [pb_succ]; simp [hp]
    have hk : 1 ≤ (ZC.primesBelow p).length := by
      have := pb_ne p h3; cases h : ZC.primesBelow p with
      | nil => exact absurd h this
      | cons _ _ => simp
    have h1 := hG (p + 1) (ZC.primesBelow p).length hk (by rw [e]; simp)
    rw [lc_last _ _ (by rw [e]; simp), e, lc_snoc _ _ (Nat.le_refl _)] at h1
    unfold Check
    simpa using h1
  · intro hC n
    induction n with
    | zero => intro k _ hk; simp [ZC.primesBelow] at hk
    | succ n ih =>
      intro k hk1 hk
      rw [pb_succ] at hk ⊢
      by_cases hp : ZC.IsPrime n
      · simp only [hp, ite_true] at hk ⊢
        rcases Nat.lt_or_ge k (ZC.primesBelow n).length with hlt | hge
        · rw [head_diffRow_append _ _ _ hlt]; exact ih k hk1 hlt
        · have hkl : k = (ZC.primesBelow n).length := by simp at hk; omega
          have h3 : 3 ≤ n := by
            refine Classical.byContradiction fun hn => ?_
            have : ZC.primesBelow n = [] := by
              apply List.eq_nil_iff_forall_not_mem.2
              intro x hx
              have := mem_pb.1 hx
              have := this.1.1
              omega
            rw [this] at hkl; simp at hkl; omega
          rw [lc_last k _ (by simp; omega), lc_snoc _ _ (Nat.le_refl _)]
          have := hC n hp h3
          unfold Check at this
          rw [this]
      · simp only [hp, ite_false, List.append_nil] at hk ⊢
        exact ih k hk1 hk

/-! ## The run -/

/-- A run of at least one step. -/
def Reach1 (c c' : ZC) : Prop := ∃ k, 0 < k ∧ LL.zrun k c = some c'

theorem Reach1.of {a b c : ZC} (h1 : LL.Reach a b) (hq : a.q ≠ b.q) (h2 : LL.Reach b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := reach_pos h1 hq
  obtain ⟨m, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

/-- The candidate `m`, `d = 2`, the array of the primes below `m`. -/
def Cand (m g : Nat) : ZC := cfgC 2 m (List.replicate g 0 ++ 0 :: enc (lc (ZC.primesBelow m)))

theorem T_w (g : Nat) (L : List Nat) : W0123 (List.replicate g 0 ++ 0 :: enc L) :=
  W0123.app (W0123.rep (by decide)) (W0123.cons (by decide) (W13.w0 (enc_w L)))

theorem composite (m g : Nat) (hm : 3 ≤ m) (hp : ¬ ZC.IsPrime m) : Reach1 (Cand m g) (Cand (m + 1) g) := by
  obtain ⟨d', hd', r⟩ := (trial _ (T_w g (lc (ZC.primesBelow m))) m (m - 2) 2 (by omega) (Nat.le_refl 2)
    (fun d' h1 h2 => by omega)).2 hp
  have h2 := ncPhase _ (T_w g (lc (ZC.primesBelow m))) d' (m - 1) hd'
  rw [show m - 1 + 2 = m + 1 by omega] at h2
  have e : ZC.primesBelow (m + 1) = ZC.primesBelow m := by rw [pb_succ]; simp [hp]
  unfold Cand
  rw [e]
  exact Reach1.of r (by show QGilbreath.«cm0» ≠ QGilbreath.«NC1»; decide) h2

/-- The array pass at a prime `p`. -/
theorem arrayRun (p g : Nat) (h3 : 3 ≤ p) : ∃ g', LL.Reach
    (cfgPR p (List.replicate g 0 ++ 0 :: enc (lc (ZC.primesBelow p))))
    (cEnd (gen p) g' [] (step (lc (ZC.primesBelow p)) p)) := by
  have hne := pb_ne p h3
  have hA : 2 ≤ last (ZC.primesBelow p) := (mem_pb.1 (last_mem _ hne)).1.1
  rw [lc_ne _ hne]
  generalize last (ZC.primesBelow p) = A at hA ⊢
  generalize lc (ZC.diffs (ZC.primesBelow p)) = L'
  obtain ⟨x, rfl⟩ : ∃ x, A = x + 2 := ⟨A - 2, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  have h1 := transfer (enc L') (enc_w L') a g x
  obtain ⟨g1, h2⟩ := round (gen (a + 1)) (enc L') (gen_w _) (enc_w L') [] g 1 (x + 1) a
  obtain ⟨g2, h4⟩ := rounds (gen (a + 1)) (gen_w _) L' [a + 1] (ZC.absDiff (a + 1) (x + 2)) g1
  refine ⟨g2, ?_⟩
  rw [show 1 + a = a + 1 by omega, show 1 + (x + 1) = x + 2 by omega] at h2
  have e : step ((x + 2) :: L') (a + 1) = [a + 1] ++ ZC.absDiff (a + 1) (x + 2) :: go L' (ZC.absDiff (a + 1) (x + 2)) := by
    simp [step, go]
  rw [e]
  have e2 : enc ((x + 2) :: L') = List.replicate (x + 2) 3 ++ 1 :: enc L' := rfl
  rw [e2]
  exact h1.trans (h2.trans h4)

theorem two_last (l : List Nat) (h : 2 ≤ l.length) : ∃ zs z, l = zs ++ [z, last l] := by
  rcases l.eq_nil_or_concat with rfl | ⟨l1, v, rfl⟩
  · simp at h
  rcases l1.eq_nil_or_concat with rfl | ⟨zs, z, rfl⟩
  · simp at h
  simp only [List.concat_eq_append]
  exact ⟨zs, z, by rw [last_snoc]; simp⟩

theorem step_len (p : Nat) (h3 : 3 ≤ p) : 2 ≤ (step (lc (ZC.primesBelow p)) p).length := by
  rw [lc_ne _ (pb_ne p h3)]
  simp [step, go]

theorem rep_succ_gap (g : Nat) (X : List Nat) :
    List.replicate (g + 1) 0 ++ 0 :: X = List.replicate g 0 ++ 0 :: 0 :: X := by
  rw [List.replicate_succ', List.append_assoc]; rfl

theorem primeStep (p g : Nat) (hp : ZC.IsPrime p) (h3 : 3 ≤ p) (hc : Check p) :
    ∃ g', Reach1 (Cand p g) (Cand (p + 1) g') := by
  have r1 := (trial _ (T_w g (lc (ZC.primesBelow p))) p (p - 2) 2 (by omega) (Nat.le_refl 2) (fun d' h1 h2 => by omega)).1 hp
  obtain ⟨g2, r2⟩ := arrayRun p g h3
  have hnew : lc (ZC.primesBelow (p + 1)) = step (lc (ZC.primesBelow p)) p := by
    rw [pb_succ]; simp only [hp, ite_true]; exact lc_snoc _ _ (Nat.le_refl _) p
  obtain ⟨zs, z, e⟩ := two_last _ (step_len p h3)
  unfold Check at hc
  rw [hc] at e
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  have r3 := checkOne c g2 zs z
  have r4 := ncPhase _ (T_w (g2 + 1) (zs ++ [z, 1])) (c + 1) c (by omega)
  rw [rep_succ_gap] at r4
  refine ⟨g2 + 1, Reach1.of r1 (by show QGilbreath.«cm0» ≠ QGilbreath.«PR»; decide) ?_⟩
  rw [e] at r2
  unfold Cand
  rw [hnew, e, rep_succ_gap]
  exact r2.trans (r3.trans r4)

theorem primeHalt (p g : Nat) (hp : ZC.IsPrime p) (h3 : 3 ≤ p) (hc : ¬ Check p) :
    ∃ q A x R, LL.Reach (Cand p g) (hd q (A ++ [x]) R) ∧ (q, x) ∈ gilbreathHalt := by
  have r1 := (trial _ (T_w g (lc (ZC.primesBelow p))) p (p - 2) 2 (by omega) (Nat.le_refl 2) (fun d' h1 h2 => by omega)).1 hp
  obtain ⟨g2, r2⟩ := arrayRun p g h3
  obtain ⟨zs, z, e⟩ := two_last _ (step_len p h3)
  rw [e] at r2
  obtain ⟨q, A, x, R, r3, hh⟩ := checkHalt (gen p) (gen_w p) g2 zs z _ hc
  exact ⟨q, A, x, R, r1.trans (r2.trans r3), hh⟩

theorem lc_two : lc (ZC.primesBelow 3) = [2] := by
  have : ZC.primesBelow 3 = [2] := by decide +kernel
  rw [this, lc_cons]
  simp [last, ZC.diffs, lc_nil]

theorem init' : LL.Reach ⟨0, blank, blank⟩ (Cand 3 2) := by
  unfold Cand cfgC
  rw [lc_two]
  exact init

/-- With every check before `n + 3` passed, the machine reaches the candidate `n + 3`. -/
theorem reachM : ∀ n, (∀ p, ZC.IsPrime p → 3 ≤ p → p < n + 3 → Check p) →
    ∃ t g, n ≤ t ∧ LL.zconf t = some (Cand (n + 3) g) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ := init'
    exact ⟨0 + m, 2, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ n ih =>
    intro hc
    obtain ⟨t, g, ht, h⟩ := ih fun p hp h3 hlt => hc p hp h3 (by omega)
    by_cases hp : ZC.IsPrime (n + 3)
    · obtain ⟨g', m, hm, e⟩ := primeStep (n + 3) g hp (by omega) (hc _ hp (by omega) (by omega))
      exact ⟨t + m, g', by omega, (zconf_add LL t m h e).1⟩
    · obtain ⟨m, hm, e⟩ := composite (n + 3) g (by omega) hp
      exact ⟨t + m, g, by omega, (zconf_add LL t m h e).1⟩

theorem hd_R0 (q : Nat) (A R : List Nat) (x : Nat) : (hd q (A ++ [x]) R).R 0 = x := by
  simp [hd, atL, SC.den, dL, Item.den, List.reverse_append]
  rfl

theorem haltAt (p : Nat) (hp : ZC.IsPrime p) (h3 : 3 ≤ p) (hc : ¬ Check p)
    (hb : ∀ p', ZC.IsPrime p' → 3 ≤ p' → p' < p → Check p') :
    ∃ k c, gilbreathLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ gilbreathHalt := by
  obtain ⟨t, g, -, h0⟩ := reachM (p - 3) fun p' h1 h2 h4 => hb p' h1 h2 (by omega)
  rw [show p - 3 + 3 = p by omega] at h0
  obtain ⟨q, A, x, R, ⟨m, hm⟩, hh⟩ := primeHalt p g hp h3 hc
  obtain ⟨c', hc', hrel⟩ := zconf_rel LL (t + m) _ (zconf_add LL t m h0 hm).1
  refine ⟨t + m, c', hc', ?_⟩
  have h1 : c'.q = q := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = x := by
    have := hrel.R 0
    simp at this
    rw [this]
    exact hd_R0 q A R x
  rw [h1, h2]
  exact hh

theorem haltOf : ∀ n, (∃ p ≤ n, ZC.IsPrime p ∧ 3 ≤ p ∧ ¬ Check p) →
    ∃ k c, gilbreathLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ gilbreathHalt := by
  intro n
  induction n with
  | zero => rintro ⟨p, hp, -, h3, -⟩; omega
  | succ n ih =>
    rintro ⟨p, hpn, hp, h3, hc⟩
    by_cases h' : ∃ p' ≤ n, ZC.IsPrime p' ∧ 3 ≤ p' ∧ ¬ Check p'
    · exact ih h'
    · have hpe : p = n + 1 := Nat.le_antisymm hpn (Nat.not_lt.1 fun hlt => h' ⟨p, by omega, hp, h3, hc⟩)
      subst hpe
      exact haltAt (n + 1) hp h3 hc fun p' h1 h2 h4 =>
        Classical.byContradiction fun hn => h' ⟨p', by omega, h1, h2, hn⟩

end ZP.GB

/-- The Gilbreath machine halts iff some difference row of the primes after the first starts with
something other than `1`. -/
theorem ZC.gilbreathHalts_iff : ZC.Halts ZC.gilbreathMachine ↔ ¬ ZC.Gilbreath := by
  refine ZP.gilbreath_halts_iff ZC.Gilbreath (fun hG k => ?_) (fun hG => ?_)
  · obtain ⟨t, g, hk, h⟩ := ZP.GB.reachM k fun p hp h3 _ => ZP.GB.gilbreath_iff.1 hG p hp h3
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (t - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ p, ZC.IsPrime p ∧ 3 ≤ p ∧ ¬ ZP.GB.Check p := Classical.byContradiction fun h =>
      hG (ZP.GB.gilbreath_iff.2 fun p hp h3 => Classical.byContradiction fun hc => h ⟨p, hp, h3, hc⟩)
    obtain ⟨p, hp, h3, hc⟩ := this
    exact ZP.GB.haltOf p ⟨p, Nat.le_refl _, hp, h3, hc⟩
