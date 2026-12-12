module

public import ZP.Cryptid.BealSeg
public import ZP.Cryptid.CertBeal

@[expose] public section

/-!
# The Beal machine halts iff `A^x + B^y = C^z` with `gcd(A, B) = 1`, `A, B ≥ 2`, `x, y, z ≥ 3`

`bealLogic` (`cryptids/beal.py`) keeps `N M L_1 M .. L_r M M` on its tape: the number `N` under
test and the powers `L_1 < .. < L_r` below it (`c^k`, `c ≥ 2`, `k ≥ 3`). A copy `w` of `N` goes
through `is_power` (for `c = 2, 3, ..` while `c^3 ≤ w`, the powers `c^3, c^4, ..` compared with `w`);
when `N` is a power, every `L_i = P` is paired with `Q = N - P`: `is_power Q`, then the
subtractive Euclid algorithm on `P M Q` in place, the halt when it ends at `1`. The segments are
`ZP/Cryptid/BealSeg.lean` (`formal/scripts/gen_beal.py`).
-/

namespace ZP.BL

open ZP.Cry

theorem rep_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x :=
  List.replicate_append_replicate.symm

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm,
  rep_add, Nat.zero_add, Nat.add_zero] at *)

@[simp] theorem w0_nil : W0123 [] := W0123.nil
@[simp] theorem w0_app {u v : List Nat} : W0123 (u ++ v) ↔ W0123 u ∧ W0123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W0123.app h.1 h.2⟩
@[simp] theorem w0_cons {a : Nat} {u : List Nat} : W0123 (a :: u) ↔ a < 4 ∧ W0123 u :=
  ⟨fun h => ⟨by have := h a List.mem_cons_self; simp [S0123] at this; omega,
    fun b hb => h b (List.mem_cons_of_mem _ hb)⟩, fun h => W0123.cons h.1 h.2⟩
@[simp] theorem w0_rep {k a : Nat} (ha : a < 4) : W0123 (List.replicate k a) := W0123.rep ha
@[simp] theorem w1_nil : W123 [] := W123.nil
@[simp] theorem w1_app {u v : List Nat} : W123 (u ++ v) ↔ W123 u ∧ W123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W123.app h.1 h.2⟩
@[simp] theorem w1_cons {a : Nat} {u : List Nat} : W123 (a :: u) ↔ (a = 1 ∨ a = 2 ∨ a = 3) ∧ W123 u :=
  ⟨fun h => ⟨by have := h a List.mem_cons_self; simp [S123] at this; omega,
    fun b hb => h b (List.mem_cons_of_mem _ hb)⟩, fun h => W123.cons h.1 h.2⟩
@[simp] theorem w1_rep {k a : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) : W123 (List.replicate k a) := W123.rep ha
@[simp] theorem w3_nil : W13 [] := W13.nil
@[simp] theorem w3_app {u v : List Nat} : W13 (u ++ v) ↔ W13 u ∧ W13 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W13.app h.1 h.2⟩
@[simp] theorem w3_cons {a : Nat} {u : List Nat} : W13 (a :: u) ↔ (a = 1 ∨ a = 3) ∧ W13 u :=
  ⟨fun h => ⟨by have := h a List.mem_cons_self; simp [S13] at this; omega,
    fun b hb => h b (List.mem_cons_of_mem _ hb)⟩, fun h => W13.cons h.1 h.2⟩
@[simp] theorem w3_rep {k a : Nat} (ha : a = 1 ∨ a = 3) : W13 (List.replicate k a) := W13.rep ha
@[simp] theorem w2_nil : W23 [] := W23.nil
@[simp] theorem w2_app {u v : List Nat} : W23 (u ++ v) ↔ W23 u ∧ W23 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W23.app h.1 h.2⟩
@[simp] theorem w2_cons {a : Nat} {u : List Nat} : W23 (a :: u) ↔ (a = 2 ∨ a = 3) ∧ W23 u :=
  ⟨fun h => ⟨by have := h a List.mem_cons_self; simp [S23] at this; omega,
    fun b hb => h b (List.mem_cons_of_mem _ hb)⟩, fun h => W23.cons h.1 h.2⟩
@[simp] theorem w2_rep {k a : Nat} (ha : a = 2 ∨ a = 3) : W23 (List.replicate k a) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; simp [S23]; omega

theorem W123.ofW13 {u : List Nat} (h : W13 u) : W123 u := W13.w h

/-! ## The walk left: `N += 1`, the marks undone -/

/-- A mark undone. -/
def um (a : Nat) : Nat := if a = 2 then 3 else a

theorem maWalk : ∀ Z A R, W123 Z → W0123 A → W0123 R →
    LL.Reach (hd QBeal.«MA» (A ++ Z) R) (hd QBeal.«MA» A (Z.map um ++ R)) := by
  intro Z
  induction Z with
  | nil => intro A R _ _ _; simpa using LTM.Reach.refl LL _
  | cons z Z ih =>
    intro A R hZ hA hR
    simp only [w1_cons] at hZ
    have h1 := ih (A ++ [z]) R hZ.2 (by simp [hA]; omega) hR
    rw [List.append_assoc, List.singleton_append] at h1
    refine h1.trans ?_
    have hR' : W0123 (Z.map um ++ R) := by
      refine W0123.app (fun a ha => ?_) hR
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      have := hZ.2 b hb
      simp [S123] at this
      simp [um, S0123]; split <;> omega
    rcases hZ.1 with rfl | rfl | rfl
    · exact maM A _ hA hR'
    · exact ma0 A _ hA hR'
    · exact ma1 A _ hA hR'

/-! ## gcd(x, y): `x M^(g+1) y` after `w`'s last unit and `M^(a+1)`, `K` units of each marked -/

def Em (W : List Nat) (a K m g n : Nat) : ZC :=
  hdR QBeal.«G5» (W ++ 3 :: List.replicate (a + 1) 1)
    (List.replicate K 2 ++ List.replicate m 3 ++ List.replicate (g + 1) 1 ++ List.replicate K 2 ++
      List.replicate n 3)

theorem pstep (W : List Nat) (hW : W0123 W) (a K m g n : Nat) :
    LL.Reach (Em W a K (m + 1) g (n + 1)) (Em W a (K + 1) m g n) := by
  have hY : W0123 (W ++ 3 :: List.replicate a 1) := by simp [hW]
  unfold Em
  rcases K with _ | k <;> rcases m with _ | i <;> rcases g with _ | b
  · have h := gStepB1 _ n hY; cnorm; exact h
  · have h := gStepB2 _ n b hY; cnorm; exact h
  · have h := gStepA1 _ i n hY; cnorm; exact h
  · have h := gStepA2 _ i n b hY; cnorm; exact h
  · have h := gStepD1 _ k n hY; cnorm; exact h
  · have h := gStepD2 _ k n b hY; cnorm; exact h
  · have h := gStepC1 _ k i n hY; cnorm; exact h
  · have h := gStepC2 _ k i n b hY; cnorm; exact h

theorem pairs (W : List Nat) (hW : W0123 W) (a g : Nat) : ∀ K m n,
    LL.Reach (Em W a 0 (K + m) g (K + n)) (Em W a K m g n) := by
  intro K
  induction K with
  | zero => intro m n; simpa using LTM.Reach.refl LL _
  | succ K ih =>
    intro m n
    have h := ih (m + 1) (n + 1)
    rw [show K + (m + 1) = K + 1 + m by omega, show K + (n + 1) = K + 1 + n by omega] at h
    exact h.trans (pstep W hW a K m g n)

/-- `y -= x`. -/
theorem roundLT (W : List Nat) (hW : W0123 W) (a g x y : Nat) (hx : 1 ≤ x) (hxy : x < y) :
    LL.Reach (Em W a 0 x g y) (Em W a 0 x (g + x) (y - x)) := by
  have h1 := pairs W hW a g x 0 (y - x)
  rw [Nat.add_zero, Nat.add_sub_cancel' (Nat.le_of_lt hxy)] at h1
  refine h1.trans ?_
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, y - (k + 1) = j + 1 := ⟨y - (k + 1) - 1, by omega⟩
  rw [hj]
  have hY : W0123 (W ++ 3 :: List.replicate a 1) := by simp [hW]
  unfold Em
  rcases g with _ | b
  · have h := gLT1 _ k j hY; cnorm; exact h
  · have h := gLT2 _ k j b hY
    rw [show b + 1 + (k + 1) + 1 = b + (k + 1) + 1 + 1 by omega]
    cnorm; exact h

/-- `x -= y`. -/
theorem roundGT (W : List Nat) (hW : W0123 W) (a g x y : Nat) (hy : 1 ≤ y) (hxy : y < x) :
    LL.Reach (Em W a 0 x g y) (Em W (a + y) 0 (x - y) g y) := by
  have h1 := pairs W hW a g y (x - y) 0
  rw [Nat.add_zero, Nat.add_sub_cancel' (Nat.le_of_lt hxy)] at h1
  refine h1.trans ?_
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  have hY : W0123 (W ++ 3 :: List.replicate a 1) := by simp [hW]
  unfold Em
  obtain ⟨m, hm⟩ : ∃ m, x - (k + 1) = m + 1 := ⟨x - (k + 1) - 1, by omega⟩
  rw [hm]
  rcases m with _ | i <;> rcases g with _ | b
  · have h := gGTB1 _ k hY; rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega]; cnorm; exact h
  · have h := gGTB2 _ k b hY; rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega]; cnorm; exact h
  · have h := gGTA1 _ k i hY; rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega]; cnorm; exact h
  · have h := gGTA2 _ k i b hY; rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega]; cnorm; exact h

/-- The halting configuration: state `EQ3` on an `M`. -/
def Halt3 (c : ZC) : Prop := ∃ A R, LL.Reach c (hd QBeal.«EQ3» (A ++ [1]) R)

theorem euclid (W : List Nat) (hW : W0123 W) : ∀ s a x g y, x + y ≤ s → 1 ≤ x → 1 ≤ y →
    (Nat.gcd x y = 1 → Halt3 (Em W a 0 x g y)) ∧
    (Nat.gcd x y ≠ 1 → LL.Reach (Em W a 0 x g y) (hd QBeal.«PL0» (W ++ [3]) [1])) := by
  intro s
  induction s with
  | zero => intro a x g y h hx _; have : x + y = 0 := Nat.le_zero.1 h; omega
  | succ s ih =>
    intro a x g y hs hx hy
    rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
    · have e : Nat.gcd x (y - x) = Nat.gcd x y := Nat.gcd_sub_self_right (Nat.le_of_lt hxy)
      obtain ⟨h1, h2⟩ := ih a x (g + x) (y - x) (by omega) hx (by omega)
      rw [e] at h1 h2
      have r := roundLT W hW a g x y hx hxy
      exact ⟨fun h => let ⟨A, R, hr⟩ := h1 h; ⟨A, R, r.trans hr⟩, fun h => r.trans (h2 h)⟩
    · have h1 := pairs W hW a g x 0 0
      simp only [Nat.add_zero] at h1
      have hY : W0123 (W ++ 3 :: List.replicate a 1) := by simp [hW]
      rw [Nat.gcd_self]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        rcases g with _ | b
        · refine ⟨W ++ 3 :: List.replicate a 1, [2, 1, 2], h1.trans ?_⟩
          have h := gHalt1 _ hY; unfold Em; cnorm; exact h
        · refine ⟨W ++ 3 :: List.replicate a 1, 2 :: 1 :: (List.replicate b 1 ++ [1, 2]), h1.trans ?_⟩
          have h := gHalt2 _ b hY; unfold Em; cnorm; exact h
      · refine h1.trans ?_
        obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
        unfold Em
        rcases g with _ | b
        · have h := gEQ1 W a k hW; cnorm; exact h
        · have h := gEQ2 W a k b hW; cnorm; exact h
    · have e : Nat.gcd (x - y) y = Nat.gcd x y := Nat.gcd_sub_self_left (Nat.le_of_lt hxy)
      obtain ⟨h1, h2⟩ := ih (a + y) (x - y) g y (by omega) (by omega) hy
      rw [e] at h1 h2
      have r := roundGT W hW a g x y hy hxy
      exact ⟨fun h => let ⟨A, R, hr⟩ := h1 h; ⟨A, R, r.trans hr⟩, fun h => r.trans (h2 h)⟩

/-! ## is_power: `p := p c` -/

theorem m4Loop (Y P : List Nat) (hY : W0123 Y) (hP : W23 P) (c : Nat) : ∀ k, k ≤ c →
    LL.Reach (hdR QBeal.«M4» (Y ++ [1]) (List.replicate c 3 ++ 1 :: P))
      (hdR QBeal.«M4» (Y ++ 1 :: List.replicate k 2)
        (List.replicate (c - k) 3 ++ 1 :: (P ++ List.replicate k 2))) := by
  intro k
  induction k with
  | zero => intro _; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj⟩ : ∃ j, c - k = j + 1 := ⟨c - k - 1, by omega⟩
    rw [hj, show c - (k + 1) = j by omega]
    have h := m4Step Y (P ++ List.replicate k 2) k j hY (by simp [hP])
    cnorm; exact h

theorem mRound (Y : List Nat) (hY : W0123 Y) (c i j e : Nat) :
    LL.Reach (hdR QBeal.«M1» (Y ++ 1 :: (List.replicate (c + 1) 3 ++ [1]))
        (List.replicate i 2 ++ 3 :: (List.replicate j 3 ++ List.replicate e 2)))
      (hdR QBeal.«M1» (Y ++ 1 :: (List.replicate (c + 1) 3 ++ [1]))
        (List.replicate (i + 1) 2 ++ (List.replicate j 3 ++ List.replicate (e + c) 2))) := by
  have h1 := m1Step Y (c + 1) i j e hY
  have h2 := m4Loop Y (List.replicate i 2 ++ 2 :: (List.replicate j 3 ++ List.replicate e 2)) hY
    (by simp) (c + 1) (c + 1) (Nat.le_refl _)
  have h3 := m4End Y (List.replicate i 2 ++ 2 :: (List.replicate j 3 ++ List.replicate e 2) ++
    List.replicate c 2) (c + 1) hY (by simp)
  rw [Nat.sub_self] at h2
  have h := h1.trans (h2.trans (by cnorm; exact h3))
  cnorm; exact h

theorem mLoop (Y : List Nat) (hY : W0123 Y) (c P : Nat) : ∀ t, t ≤ P →
    LL.Reach (hdR QBeal.«M1» (Y ++ 1 :: (List.replicate (c + 1) 3 ++ [1])) (List.replicate P 3))
      (hdR QBeal.«M1» (Y ++ 1 :: (List.replicate (c + 1) 3 ++ [1]))
        (List.replicate t 2 ++ (List.replicate (P - t) 3 ++ List.replicate (t * c) 2))) := by
  intro t
  induction t with
  | zero => intro _; simpa using LTM.Reach.refl LL _
  | succ t ih =>
    intro ht
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj⟩ : ∃ j, P - t = j + 1 := ⟨P - t - 1, by omega⟩
    rw [hj, show P - (t + 1) = j by omega, Nat.succ_mul]
    exact mRound Y hY c t j (t * c)

theorem mult (Y : List Nat) (hY : W0123 Y) (c P : Nat) (hc : 1 ≤ c) :
    LL.Reach (hdR QBeal.«M1» (Y ++ 1 :: (List.replicate c 3 ++ [1])) (List.replicate P 3))
      (hdR QBeal.«M1» (Y ++ 1 :: (List.replicate c 3 ++ [1])) (List.replicate (P * c) 2)) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have h := mLoop Y hY d P P (Nat.le_refl _)
  rw [Nat.sub_self, List.replicate_zero, List.nil_append, ← rep_add,
    show P + P * d = P * (d + 1) by rw [Nat.mul_succ, Nat.add_comm]] at h
  exact h

/-! ## is_power: the configurations (`X` left of `w`'s `M`) -/

/-- Multiplying: flags `f1 f2`, base `c`, power `p`. -/
def Mc (X : List Nat) (w f1 f2 c : Nat) (p : List Nat) : ZC :=
  hdR QBeal.«M1» (X ++ 1 :: (List.replicate w 3 ++ 1 :: f1 :: f2 :: 1 :: (List.replicate c 3 ++ [1]))) p

/-- Comparing `p` (all units unmarked) with `w`: flags `1 f2`. -/
def Cc (X : List Nat) (w f2 c P : Nat) : ZC :=
  hdR QBeal.«C1» (X ++ 1 :: (List.replicate w 3 ++ 1 :: 3 :: f2 :: 1 :: (List.replicate c 3 ++ [1])))
    (List.replicate P 3)

/-- Copying `c` to `p`. -/
def CPc (X : List Nat) (w f1 f2 c : Nat) : ZC :=
  hd QBeal.«CP2» (X ++ 1 :: (List.replicate w 3 ++ 1 :: f1 :: f2 :: 1 :: List.replicate c 3)) [1]

theorem multM (X : List Nat) (hX : W0123 X) (w f1 f2 c P : Nat) (hf : f1 < 4 ∧ f2 < 4) (hc : 1 ≤ c) :
    LL.Reach (Mc X w f1 f2 c (List.replicate P 3)) (Mc X w f1 f2 c (List.replicate (P * c) 2)) := by
  have h := mult (X ++ 1 :: (List.replicate w 3 ++ [1, f1, f2])) (by simp [hX]; omega) c P hc
  unfold Mc; cnorm; exact h

theorem cpLoop (Y : List Nat) (hY : W0123 Y) (c : Nat) : ∀ k, k ≤ c →
    LL.Reach (hd QBeal.«CP2» (Y ++ 1 :: List.replicate c 3) [1])
      (hd QBeal.«CP2» (Y ++ 1 :: (List.replicate k 2 ++ List.replicate (c - k) 3)) (1 :: List.replicate k 3)) := by
  intro k
  induction k with
  | zero => intro _; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj⟩ : ∃ j, c - k = j + 1 := ⟨c - k - 1, by omega⟩
    rw [hj, show c - (k + 1) = j by omega]
    rcases k with _ | k
    · have h := cpStep0 Y j hY; cnorm; exact h
    · have h := cpStepS Y k j hY; cnorm; exact h

theorem cpAll (X : List Nat) (hX : W0123 X) (w f c : Nat) (hf : f = 2 ∨ f = 3) (hc : 1 ≤ c) :
    LL.Reach (CPc X w f f c) (Mc X w 2 2 c (List.replicate c 3)) := by
  have h1 := cpLoop (X ++ 1 :: (List.replicate w 3 ++ [1, f, f])) (by simp [hX]; omega) c c (Nat.le_refl _)
  rw [Nat.sub_self] at h1
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  unfold CPc Mc
  rcases hf with rfl | rfl
  · have h2 := cpEnd00 (X ++ 1 :: (List.replicate w 3 ++ [1])) k (by simp [hX])
    cnorm; exact h1.trans h2
  · have h2 := cpEnd11 (X ++ 1 :: (List.replicate w 3 ++ [1])) k (by simp [hX])
    cnorm; exact h1.trans h2

/-! ## is_power: the comparison -/

def Ck (X : List Nat) (K u : Nat) (F : List Nat) (c v : Nat) : ZC :=
  hdR QBeal.«C1» (X ++ 1 :: (List.replicate K 2 ++ List.replicate u 3 ++ 1 :: (F ++ 1 :: (List.replicate c 3 ++ [1]))))
    (List.replicate K 2 ++ List.replicate v 3)

theorem cPairs (X F : List Nat) (hX : W0123 X) (hF : W23 F) (c : Nat) : ∀ K u v,
    LL.Reach (Ck X 0 (K + u) F c (K + v)) (Ck X K u F c v) := by
  intro K
  induction K with
  | zero => intro u v; simpa using LTM.Reach.refl LL _
  | succ K ih =>
    intro u v
    have h := ih (u + 1) (v + 1)
    rw [show K + (u + 1) = K + 1 + u by omega, show K + (v + 1) = K + 1 + v by omega] at h
    refine h.trans ?_
    unfold Ck
    rcases K with _ | k
    · have h := cStep0 X F u c v hX hF; cnorm; exact h
    · have h := cStepS X F k u c v hX hF; cnorm; exact h

theorem cc_ck (X : List Nat) (w f2 c P : Nat) : Cc X w f2 c P = Ck X 0 w [3, f2] c P := by
  unfold Cc Ck; cnorm

/-- `p < w`: restored, flags `11`, to multiply. -/
theorem cmpLT (X : List Nat) (hX : W0123 X) (w f2 c P : Nat) (hf : f2 = 2 ∨ f2 = 3) (h : P < w) :
    LL.Reach (Cc X w f2 c P) (Mc X w 3 3 c (List.replicate P 3)) := by
  rw [cc_ck]
  have h1 := cPairs X [3, f2] hX (by simp; omega) c P (w - P) 0
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h), Nat.add_zero] at h1
  refine h1.trans ?_
  obtain ⟨u, hu⟩ : ∃ u, w - P = u + 1 := ⟨w - P - 1, by omega⟩
  rw [hu]
  have e : w = P + u + 1 := by omega
  subst e
  unfold Ck Mc
  rcases hf with rfl | rfl
  · have h := cLT0 X P u c hX; cnorm; exact h
  · have h := cLT1 X P u c hX; cnorm; exact h

/-- `p = w`: a power. -/
theorem cmpEQ (X : List Nat) (hX : W0123 X) (w f2 c : Nat) (hf : f2 = 2 ∨ f2 = 3) (hw : 1 ≤ w) :
    ∃ A, W123 A ∧ LL.Reach (Cc X w f2 c w) (hd QBeal.«TD» X (1 :: (List.replicate w 3 ++ 1 :: A))) := by
  rw [cc_ck]
  have h1 := cPairs X [3, f2] hX (by simp; omega) c w 0 0
  simp only [Nat.add_zero] at h1
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  refine ⟨3 :: f2 :: 1 :: (List.replicate c 3 ++ 1 :: (List.replicate k 2 ++ [2])), by simp; omega, h1.trans ?_⟩
  have h := cEQ X [3, f2] k c hX (by simp; omega)
  unfold Ck; cnorm; exact h

/-- `p > w`, flags `11`: the next base. -/
theorem cmpGTn (X : List Nat) (hX : W0123 X) (w c P : Nat) (hw : 1 ≤ w) (h : w < P) :
    LL.Reach (Cc X w 3 c P) (CPc X w 3 3 (c + 1)) := by
  rw [cc_ck]
  have h1 := cPairs X [3, 3] hX (by simp) c w 0 (P - w)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h), Nat.add_zero] at h1
  refine h1.trans ?_
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, P - (k + 1) = v + 1 := ⟨P - (k + 1) - 1, by omega⟩
  rw [hv]
  have h := cGTn X k c v hX
  unfold Ck CPc; cnorm; exact h

/-- `c^3 > w`: no power. -/
theorem cmpGTf (X : List Nat) (hX : W0123 X) (w c P : Nat) (hw : 1 ≤ w) (h : w < P) :
    ∃ A, W123 A ∧ LL.Reach (Cc X w 2 c P) (hd QBeal.«FD4» X (1 :: (List.replicate w 3 ++ 1 :: A))) := by
  rw [cc_ck]
  have h1 := cPairs X [3, 2] hX (by simp) c w 0 (P - w)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h), Nat.add_zero] at h1
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, P - (k + 1) = v + 1 := ⟨P - (k + 1) - 1, by omega⟩
  rw [hv] at h1
  refine ⟨3 :: 2 :: 1 :: (List.replicate c 3 ++ 1 :: (List.replicate k 2 ++ 2 :: 2 :: List.replicate v 3)),
    by simp, h1.trans ?_⟩
  have h := cGTf X k c v hX
  unfold Ck; cnorm; exact h

theorem mEnd00M (X : List Nat) (hX : W0123 X) (w c e : Nat) :
    LL.Reach (Mc X w 2 2 c (List.replicate e 2)) (Mc X w 3 2 c (List.replicate e 3)) := by
  have h := mEnd00 (X ++ 1 :: (List.replicate w 3 ++ [1])) c e (by simp [hX])
  unfold Mc; cnorm; exact h

theorem mEnd10M (X : List Nat) (hX : W0123 X) (w c e : Nat) :
    LL.Reach (Mc X w 3 2 c (List.replicate e 2)) (Cc X w 2 c e) := by
  have h := mEnd10 (X ++ 1 :: (List.replicate w 3 ++ [1])) c e (by simp [hX])
  unfold Mc Cc; cnorm; exact h

theorem mEnd11M (X : List Nat) (hX : W0123 X) (w c e : Nat) :
    LL.Reach (Mc X w 3 3 c (List.replicate e 2)) (Cc X w 3 c e) := by
  have h := mEnd11 (X ++ 1 :: (List.replicate w 3 ++ [1])) c e (by simp [hX])
  unfold Mc Cc; cnorm; exact h

/-- After a comparison `p < w`: `p := p c`, compare again. -/
theorem ltNext (X : List Nat) (hX : W0123 X) (w f2 c P : Nat) (hf : f2 = 2 ∨ f2 = 3) (hc : 1 ≤ c) (h : P < w) :
    LL.Reach (Cc X w f2 c P) (Cc X w 3 c (P * c)) :=
  (cmpLT X hX w f2 c P hf h).trans ((multM X hX w 3 3 c P (by omega) hc).trans (mEnd11M X hX w c _))

/-- The powers `c^j, c^(j+1), ..` of a base `c` (after the first comparison) against `w`. -/
theorem inner (X : List Nat) (hX : W0123 X) (w c : Nat) (hw : 1 ≤ w) (hc : 2 ≤ c) : ∀ d j, w - c ^ j < d →
    ((∃ j', j ≤ j' ∧ c ^ j' = w) →
      ∃ A, W123 A ∧ LL.Reach (Cc X w 3 c (c ^ j)) (hd QBeal.«TD» X (1 :: (List.replicate w 3 ++ 1 :: A)))) ∧
    ((¬ ∃ j', j ≤ j' ∧ c ^ j' = w) → LL.Reach (Cc X w 3 c (c ^ j)) (CPc X w 3 3 (c + 1))) := by
  intro d
  induction d with
  | zero => intro j h; omega
  | succ d ih =>
    intro j hd
    rcases Nat.lt_trichotomy (c ^ j) w with h | h | h
    · have hlt : c ^ j < c ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨i1, i2⟩ := ih (j + 1) (by omega)
      have r := ltNext X hX w 3 c (c ^ j) (by omega) (by omega) h
      rw [← Nat.pow_succ] at r
      refine ⟨fun ⟨j', hj', e⟩ => ?_, fun hn => r.trans (i2 fun ⟨j', hj', e⟩ => hn ⟨j', by omega, e⟩)⟩
      have : j' ≠ j := by rintro rfl; omega
      obtain ⟨A, hA, r'⟩ := i1 ⟨j', by omega, e⟩
      exact ⟨A, hA, r.trans r'⟩
    · refine ⟨fun _ => ?_, fun hn => absurd ⟨j, Nat.le_refl _, h⟩ hn⟩
      rw [h]; exact cmpEQ X hX w 3 c (by omega) hw
    · refine ⟨fun ⟨j', hj', e⟩ => ?_, fun _ => cmpGTn X hX w c _ hw h⟩
      have := Nat.pow_le_pow_right (n := c) (by omega) hj'
      omega

theorem pow3 (c : Nat) : c ^ 3 = c * c * c := by simp [Nat.pow_succ]

/-- The bases `c, c + 1, ..`. -/
theorem outer (X : List Nat) (hX : W0123 X) (w : Nat) (hw : 1 ≤ w) : ∀ d c f, w + 1 - c < d → 2 ≤ c →
    (f = 2 ∨ f = 3) →
    ((∃ c' k, c ≤ c' ∧ 3 ≤ k ∧ c' ^ k = w) →
      ∃ A, W123 A ∧ LL.Reach (CPc X w f f c) (hd QBeal.«TD» X (1 :: (List.replicate w 3 ++ 1 :: A)))) ∧
    ((¬ ∃ c' k, c ≤ c' ∧ 3 ≤ k ∧ c' ^ k = w) →
      ∃ A, W123 A ∧ LL.Reach (CPc X w f f c) (hd QBeal.«FD4» X (1 :: (List.replicate w 3 ++ 1 :: A)))) := by
  intro d
  induction d with
  | zero => intro c f h; omega
  | succ d ih =>
    intro c f hd hc hf
    have r : LL.Reach (CPc X w f f c) (Cc X w 2 c (c ^ 3)) := by
      refine (cpAll X hX w f c hf (by omega)).trans ((multM X hX w 2 2 c c (by omega) (by omega)).trans
        ((mEnd00M X hX w c _).trans ((multM X hX w 3 2 c _ (by omega) (by omega)).trans ?_)))
      rw [pow3]; exact mEnd10M X hX w c _
    rcases Nat.lt_trichotomy (c ^ 3) w with h | h | h
    · have hc3 : c ^ 1 < c ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.pow_one] at hc3
      have r2 := ltNext X hX w 2 c (c ^ 3) (by omega) (by omega) h
      rw [← Nat.pow_succ] at r2
      obtain ⟨i1, i2⟩ := inner X hX w c hw hc (w + 1) 4 (by omega)
      obtain ⟨o1, o2⟩ := ih (c + 1) 3 (by omega) (by omega) (by omega)
      by_cases hj : ∃ j', 4 ≤ j' ∧ c ^ j' = w
      · refine ⟨fun _ => ?_, fun hn => absurd ⟨c, _, Nat.le_refl _, by omega, hj.choose_spec.2⟩ hn⟩
        obtain ⟨A, hA, r3⟩ := i1 hj
        exact ⟨A, hA, r.trans (r2.trans r3)⟩
      · have r3 := r.trans (r2.trans (i2 hj))
        refine ⟨fun ⟨c', k, hc', hk, e⟩ => ?_, fun hn => ?_⟩
        · rcases Nat.eq_or_lt_of_le hc' with rfl | hlt
          · rcases Nat.eq_or_lt_of_le hk with rfl | hk4
            · omega
            · exact absurd ⟨k, by omega, e⟩ hj
          · obtain ⟨A, hA, r4⟩ := o1 ⟨c', k, by omega, hk, e⟩
            exact ⟨A, hA, r3.trans r4⟩
        · obtain ⟨A, hA, r4⟩ := o2 fun ⟨c', k, hc', hk, e⟩ => hn ⟨c', k, by omega, hk, e⟩
          exact ⟨A, hA, r3.trans r4⟩
    · refine ⟨fun _ => ?_, fun hn => absurd ⟨c, 3, Nat.le_refl _, Nat.le_refl _, h⟩ hn⟩
      obtain ⟨A, hA, r2⟩ := cmpEQ X hX w 2 c (by omega) hw
      rw [h] at r
      exact ⟨A, hA, r.trans r2⟩
    · refine ⟨fun ⟨c', k, hc', hk, e⟩ => ?_, fun _ => ?_⟩
      · have h1 := Nat.pow_le_pow_left hc' k
        have h2 := Nat.pow_le_pow_right (n := c) (by omega) hk
        omega
      · obtain ⟨A, hA, r2⟩ := cmpGTf X hX w c _ hw h
        exact ⟨A, hA, r.trans r2⟩

/-- `w` is a perfect power with exponent at least 3. -/
def IsPow (w : Nat) : Prop := ∃ c k, 2 ≤ c ∧ 3 ≤ k ∧ c ^ k = w

/-- `is_power w`, from `AI0` left of `V M w M`, to `TD` or `FD4` on the cell left of `w`'s `M`. -/
theorem isPow (X V : List Nat) (hX : W0123 X) (hV : W123 V) (w : Nat) (hw : 1 ≤ w) :
    (IsPow w → ∃ A, W123 A ∧ LL.Reach (hdR QBeal.«AI0» X (V ++ 1 :: (List.replicate w 3 ++ [1])))
      (hd QBeal.«TD» (X ++ V) (1 :: (List.replicate w 3 ++ 1 :: A)))) ∧
    (¬ IsPow w → ∃ A, W123 A ∧ LL.Reach (hdR QBeal.«AI0» X (V ++ 1 :: (List.replicate w 3 ++ [1])))
      (hd QBeal.«FD4» (X ++ V) (1 :: (List.replicate w 3 ++ 1 :: A)))) := by
  have hXV : W0123 (X ++ V) := by simp [hX, W123.w0 hV]
  have r : LL.Reach (hdR QBeal.«AI0» X (V ++ 1 :: (List.replicate w 3 ++ [1]))) (CPc (X ++ V) w 2 2 2) := by
    have h := aiStart X V w hX hV
    unfold CPc; cnorm; exact h
  obtain ⟨o1, o2⟩ := outer (X ++ V) hXV w hw (w + 1) 2 2 (by omega) (Nat.le_refl _) (by omega)
  refine ⟨fun ⟨c, k, hc, hk, e⟩ => ?_, fun hn => ?_⟩
  · obtain ⟨A, hA, r2⟩ := o1 ⟨c, k, hc, hk, e⟩
    exact ⟨A, hA, r.trans r2⟩
  · obtain ⟨A, hA, r2⟩ := o2 fun ⟨c, k, hc, hk, e⟩ => hn ⟨c, k, hc, hk, e⟩
    exact ⟨A, hA, r.trans r2⟩

/-! ## The list of powers -/

/-- The powers, unmarked. -/
def blocks (Ls : List Nat) : List Nat := Ls.flatMap fun p => List.replicate p 3 ++ [1]

/-- The powers, used up. -/
def mblocks (Ls : List Nat) : List Nat := Ls.flatMap fun p => List.replicate p 2 ++ [1]

@[simp] theorem blocks_nil : blocks [] = [] := rfl
@[simp] theorem blocks_cons (p : Nat) (Ls : List Nat) :
    blocks (p :: Ls) = List.replicate p 3 ++ 1 :: blocks Ls := by simp [blocks]
@[simp] theorem blocks_append (A B : List Nat) : blocks (A ++ B) = blocks A ++ blocks B := by
  simp [blocks]
@[simp] theorem mblocks_nil : mblocks [] = [] := rfl
@[simp] theorem mblocks_cons (p : Nat) (Ls : List Nat) :
    mblocks (p :: Ls) = List.replicate p 2 ++ 1 :: mblocks Ls := by simp [mblocks]
@[simp] theorem mblocks_append (A B : List Nat) : mblocks (A ++ B) = mblocks A ++ mblocks B := by
  simp [mblocks]

@[simp] theorem w3_blocks (Ls : List Nat) : W13 (blocks Ls) := by
  induction Ls with
  | nil => simp
  | cons p Ls ih => simp [ih]
@[simp] theorem w1_blocks (Ls : List Nat) : W123 (blocks Ls) := W13.w (w3_blocks Ls)
@[simp] theorem w0_blocks (Ls : List Nat) : W0123 (blocks Ls) := W123.w0 (w1_blocks Ls)
@[simp] theorem w1_mblocks (Ls : List Nat) : W123 (mblocks Ls) := by
  induction Ls with
  | nil => simp
  | cons p Ls ih => simp [ih]
@[simp] theorem w0_mblocks (Ls : List Nat) : W0123 (mblocks Ls) := W123.w0 (w1_mblocks Ls)

@[simp] theorem um1 : um 1 = 1 := rfl
@[simp] theorem um2 : um 2 = 3 := rfl
@[simp] theorem um3 : um 3 = 3 := rfl
@[simp] theorem um_rep3 (n : Nat) : (List.replicate n 3).map um = List.replicate n 3 := by
  simp [List.map_replicate]
@[simp] theorem um_rep2 (n : Nat) : (List.replicate n 2).map um = List.replicate n 3 := by
  simp [List.map_replicate]
@[simp] theorem um_blocks (Ls : List Nat) : (blocks Ls).map um = blocks Ls := by
  induction Ls with
  | nil => rfl
  | cons p Ls ih => simp [ih]
@[simp] theorem um_mblocks (Ls : List Nat) : (mblocks Ls).map um = blocks Ls := by
  induction Ls with
  | nil => rfl
  | cons p Ls ih => simp [ih]

theorem w1_um {Z : List Nat} (h : W123 Z) : W123 (Z.map um) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have := h b hb
  simp [S123] at this ⊢
  simp [um]; split <;> omega

theorem last_one (Ls : List Nat) : ∃ Y, 1 :: blocks Ls = Y ++ [1] := by
  induction Ls with
  | nil => exact ⟨[], rfl⟩
  | cons p Ls ih =>
    obtain ⟨Y, hY⟩ := ih
    exact ⟨1 :: List.replicate p 3 ++ Y, by simp [hY]⟩

/-- `N` under test, the powers `Ls` below it: `CNb` on `N`'s first unit. -/
def Top (N : Nat) (Ls : List Nat) : ZC :=
  hdR QBeal.«CNb» [] (List.replicate N 3 ++ 1 :: (blocks Ls ++ [1]))

/-- To the pairs: `U` used, `T` to come, `w = N` at the end. -/
def PLc (N : Nat) (U T : List Nat) : ZC :=
  hd QBeal.«PL0» (List.replicate N 3 ++ 1 :: (mblocks U ++ blocks T ++ 1 :: List.replicate N 3)) [1]

theorem cnLoop (S : List Nat) (hS : W123 S) (N : Nat) : ∀ i, i ≤ N →
    LL.Reach (hdR QBeal.«CNb» [] (List.replicate N 3 ++ 1 :: S))
      (hdR QBeal.«CNb» (List.replicate i 2) (List.replicate (N - i) 3 ++ 1 :: (S ++ List.replicate i 3))) := by
  intro i
  induction i with
  | zero => intro _; simpa using LTM.Reach.refl LL _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj⟩ : ∃ j, N - i = j + 1 := ⟨N - i - 1, by omega⟩
    rw [hj, show N - (i + 1) = j by omega]
    have h := cnStep S i j i hS
    cnorm; exact h

theorem maTop (Z R : List Nat) (hZ : W123 Z) (hR : W0123 R) :
    LL.Reach (hd QBeal.«MA» (3 :: Z) R) (hdR QBeal.«CNb» [] (3 :: 3 :: (Z.map um ++ R))) := by
  have h1 := maWalk Z [3] R hZ (by simp) hR
  exact h1.trans (maEnd _ (W0123.app (W123.w0 (w1_um hZ)) hR))

theorem toAI (N : Nat) (Ls : List Nat) :
    LL.Reach (Top N Ls) (hdR QBeal.«AI0» (List.replicate N 3 ++ 1 :: blocks Ls) (1 :: (List.replicate N 3 ++ [1]))) := by
  have h1 := cnLoop (blocks Ls ++ [1]) (by simp) N N (Nat.le_refl _)
  rw [Nat.sub_self] at h1
  unfold Top
  refine h1.trans ?_
  rcases List.eq_nil_or_concat Ls with rfl | ⟨L', p, rfl⟩
  · have h := cnEndN0 N N; cnorm; exact h
  · have h := cnEndN1 (blocks L' ++ List.replicate p 3) N N (by simp)
    simp only [List.concat_eq_append, blocks_append, blocks_cons, blocks_nil] at *
    cnorm; exact h

theorem tdNw (X A : List Nat) (hX : ∃ Y, X = Y ++ [1]) (hX0 : W0123 X) (hA : W123 A) (N : Nat) (hN : 1 ≤ N) :
    LL.Reach (hd QBeal.«TD» X (1 :: (List.replicate N 3 ++ 1 :: A)))
      (hd QBeal.«PL0» (X ++ 1 :: List.replicate N 3) [1]) := by
  obtain ⟨Y, rfl⟩ := hX
  obtain ⟨w, rfl⟩ : ∃ w, N = w + 1 := ⟨N - 1, by omega⟩
  have h := tdN Y A w (w0_app.1 hX0).1 hA
  cnorm; exact h

theorem faNw (X A : List Nat) (hX : ∃ Y, X = Y ++ [1]) (hX0 : W0123 X) (hA : W123 A) (w : Nat) :
    LL.Reach (hd QBeal.«FD4» X (1 :: (List.replicate w 3 ++ 1 :: A))) (hd QBeal.«MA» X [1]) := by
  obtain ⟨Y, rfl⟩ := hX
  exact faN Y A w (w0_app.1 hX0).1 hA

/-- After the copy: `is_power N`. -/
def AIc (N : Nat) (Ls : List Nat) : ZC :=
  hdR QBeal.«AI0» (List.replicate N 3 ++ 1 :: blocks Ls) (1 :: (List.replicate N 3 ++ [1]))

/-- `is_power N`: to the pairs, or to `N + 1`. -/
theorem testN (N : Nat) (hN : 1 ≤ N) (Ls : List Nat) :
    (IsPow N → LL.Reach (AIc N Ls) (PLc N [] Ls)) ∧ (¬ IsPow N → LL.Reach (AIc N Ls) (Top (N + 1) Ls)) := by
  have r1 : LL.Reach (AIc N Ls) (AIc N Ls) := LTM.Reach.refl LL _
  unfold AIc at r1
  have hX : W0123 (List.replicate N 3 ++ 1 :: blocks Ls) := by simp
  obtain ⟨i1, i2⟩ := isPow (List.replicate N 3 ++ 1 :: blocks Ls) [] hX (by simp) N hN
  simp only [List.nil_append, List.append_nil] at i1 i2
  obtain ⟨Y, hY⟩ := last_one Ls
  have hXY : ∃ Y', List.replicate N 3 ++ 1 :: blocks Ls = Y' ++ [1] :=
    ⟨List.replicate N 3 ++ Y, by rw [hY, List.append_assoc]⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨A, hA, r2⟩ := i1 h
    have r3 := tdNw _ A hXY hX hA N hN
    have e : PLc N [] Ls = hd QBeal.«PL0» ((List.replicate N 3 ++ 1 :: blocks Ls) ++ 1 :: List.replicate N 3) [1] := by
      unfold PLc; simp only [mblocks_nil, List.nil_append]; cnorm
    rw [e]; exact r1.trans (r2.trans r3)
  · obtain ⟨A, hA, r2⟩ := i2 h
    have r3 := faNw _ A hXY hX hA N
    refine r1.trans (r2.trans (r3.trans ?_))
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have r4 := maTop (List.replicate n 3 ++ 1 :: blocks Ls) [1] (by simp) (by simp)
    simp only [List.map_append, List.map_cons, um_rep3, um1, um_blocks] at r4
    unfold Top; cnorm; exact r4

theorem plSkipAll (R : List Nat) (hR : W0123 R) : ∀ U X, W0123 X → (∀ p ∈ U, 1 ≤ p) →
    LL.Reach (hdR QBeal.«PL2» X (mblocks U ++ R)) (hdR QBeal.«PL2» (X ++ mblocks U) R) := by
  intro U
  induction U with
  | nil => intro X _ _; simpa using LTM.Reach.refl LL _
  | cons p U ih =>
    intro X hX hU
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hU p List.mem_cons_self; omega⟩
    subst hk
    have h1 := plSkip X (mblocks U ++ R) k hX (by simp [hR])
    have h2 := ih (X ++ (2 :: (List.replicate k 2 ++ [1]))) (by simp [hX]) fun q hq => hU q (List.mem_cons_of_mem _ hq)
    simp only [mblocks_cons]
    cnorm; exact h1.trans h2

/-- From the pairs to the first unused power. -/
theorem toPL2 (n : Nat) (U T : List Nat) (hU : ∀ p ∈ U, 1 ≤ p) :
    LL.Reach (PLc (n + 1) U T)
      (hdR QBeal.«PL2» (List.replicate (n + 1) 3 ++ 1 :: mblocks U)
        (blocks T ++ 1 :: (List.replicate (n + 1) 3 ++ [1]))) := by
  have h1 := plStart (mblocks U ++ blocks T ++ 1 :: List.replicate n 3) [1] (n + 1) (by simp) (by simp)
  have h2 := plSkipAll (blocks T ++ 1 :: (List.replicate (n + 1) 3 ++ [1])) (by simp) U
    (List.replicate (n + 1) 3 ++ [1]) (by simp) hU
  unfold PLc
  cnorm; exact h1.trans h2

/-- The powers used up: `N` joins them, `N + 1`. -/
theorem pairEnd (n : Nat) (U : List Nat) (hU : ∀ p ∈ U, 1 ≤ p) :
    LL.Reach (PLc (n + 1) U []) (Top (n + 1 + 1) (U ++ [n + 1])) := by
  have h1 := toPL2 n U [] hU
  have h3 := pzEnd (List.replicate (n + 1) 3 ++ 1 :: mblocks U) n (by simp)
  have h4 := maTop (List.replicate n 3 ++ 1 :: (mblocks U ++ 3 :: List.replicate n 3)) [1, 1] (by simp) (by simp)
  simp only [List.map_append, List.map_cons, um_rep3, um1, um3, um_mblocks] at h4
  unfold Top
  simp only [blocks_append, blocks_cons, blocks_nil, blocks_nil] at *
  cnorm
  exact h1.trans (h3.trans h4)

theorem pdLoop (X U : List Nat) (hX : W0123 X) (hU : W13 U) (j : Nat) : ∀ i, i ≤ j →
    LL.Reach (hdR QBeal.«PD» (X ++ [2]) (List.replicate j 3 ++ 1 :: (U ++ [1, 3])))
      (hdR QBeal.«PD» (X ++ List.replicate (i + 1) 2)
        (List.replicate (j - i) 3 ++ 1 :: (U ++ 1 :: List.replicate (i + 1) 3))) := by
  intro i
  induction i with
  | zero => intro _; simpa using LTM.Reach.refl LL _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans ?_
    obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
    rw [hk, show j - (i + 1) = k by omega]
    have h := pdStep (X ++ List.replicate (i + 1) 2) U k (i + 1) (by simp [hX]) hU
    cnorm; exact h

theorem kLoop (X : List Nat) (hX : W0123 X) (P N : Nat) (hPN : P < N) : ∀ k, k ≤ P →
    LL.Reach (hdR QBeal.«KU» (X ++ [1]) (List.replicate P 3 ++ 1 :: (List.replicate N 3 ++ [1])))
      (hdR QBeal.«KU» (X ++ 1 :: List.replicate k 2)
        (List.replicate (P - k) 3 ++ 1 :: (List.replicate (N - k) 3 ++ [1]))) := by
  intro k
  induction k with
  | zero => intro _; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj⟩ : ∃ j, P - k = j + 1 := ⟨P - k - 1, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, N - k = n + 1 := ⟨N - k - 1, by omega⟩
    rw [hj, hn, show P - (k + 1) = j by omega, show N - (k + 1) = n by omega]
    have h := kStep X k j n hX
    cnorm; exact h

/-- A pair `(N, P)` that halts: `Q = N - P` a power, coprime to `P`. -/
def GP (N P : Nat) : Prop := IsPow (N - P) ∧ Nat.gcd P (N - P) = 1

/-- From the pairs, the next power `P` (`j + 1`): copy it, `Q = N - P`, `is_power Q`, the gcd. -/
theorem pairStep (n j : Nat) (U T : List Nat) (hU : ∀ p ∈ U, 1 ≤ p) (hPN : j < n) :
    (GP (n + 1) (j + 1) → Halt3 (PLc (n + 1) U ((j + 1) :: T))) ∧
    (¬ GP (n + 1) (j + 1) → LL.Reach (PLc (n + 1) U ((j + 1) :: T)) (PLc (n + 1) (U ++ [j + 1]) T)) := by
  have h1 := toPL2 n U ((j + 1) :: T) hU
  have h2 := plCopy (List.replicate (n + 1) 3 ++ 1 :: mblocks U)
    (blocks T ++ 1 :: List.replicate (n + 1) 3) j (by simp) (by simp)
  have h3 := pdLoop (List.replicate (n + 1) 3 ++ 1 :: mblocks U)
    (blocks T ++ 1 :: List.replicate (n + 1) 3) (by simp) (by simp) j j (Nat.le_refl _)
  have h4 := pdEnd (List.replicate (n + 1) 3 ++ 1 :: mblocks U ++ List.replicate (j + 1) 2)
    (blocks T ++ 1 :: List.replicate (n + 1) 3) (j + 1) (by simp) (by simp)
  have h5 := cnLoop (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++ 1 :: List.replicate (n + 1) 3 ++
    1 :: (List.replicate (j + 1) 3 ++ [1]))) (by simp) (n + 1) (n + 1) (Nat.le_refl _)
  have h6 := cnEndP (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++ 1 :: List.replicate (n + 1) 3))
    (n + 1) j (n + 1) (by simp)
  have h7 := kLoop (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
    1 :: List.replicate (n + 1) 3))) (by simp) (j + 1) (n + 1) (by omega) (j + 1) (Nat.le_refl _)
  obtain ⟨q, hq⟩ : ∃ q, n - j = q + 1 := ⟨n - j - 1, by omega⟩
  rw [Nat.sub_self, show n + 1 - (j + 1) = q + 1 by omega] at h7
  have h8 := kEnd (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
    1 :: List.replicate (n + 1) 3))) (j + 1) (q + 1) (by simp)
  rw [Nat.sub_self] at h3 h5
  have pre : LL.Reach (PLc (n + 1) U ((j + 1) :: T))
      (hdR QBeal.«AI0» (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
        1 :: List.replicate (n + 1) 3)) ++ [1]) (List.replicate (j + 1) 3 ++ 1 :: (List.replicate (q + 1) 3 ++ [1]))) := by
    simp only [blocks_cons] at h1
    cnorm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))
  -- the left part, `W ++ [3]`
  have hW : W0123 (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
      1 :: List.replicate n 3))) := by simp
  have eW : List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
      1 :: List.replicate (n + 1) 3)) = List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++
      1 :: (blocks T ++ 1 :: List.replicate n 3)) ++ [3] := by cnorm
  have ePL : PLc (n + 1) (U ++ [j + 1]) T = hd QBeal.«PL0» (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++
      List.replicate (j + 1) 2 ++ 1 :: (blocks T ++ 1 :: List.replicate n 3)) ++ [3]) [1] := by
    unfold PLc; simp only [mblocks_append, mblocks_cons, mblocks_nil]; cnorm
  obtain ⟨i1, i2⟩ := isPow (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
      1 :: List.replicate (n + 1) 3)) ++ [1]) (List.replicate (j + 1) 3) (by simp) (by simp) (q + 1) (by omega)
  rw [eW] at pre i1 i2
  have eQ : n + 1 - (j + 1) = q + 1 := by omega
  obtain ⟨e1, e2⟩ := euclid _ hW (j + 1 + (q + 1)) 0 (j + 1) 0 (q + 1) (Nat.le_refl _) (by omega) (by omega)
  have toE : ∀ A, W123 A → LL.Reach (hd QBeal.«TD» (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++
      List.replicate (j + 1) 2 ++ 1 :: (blocks T ++ 1 :: List.replicate n 3)) ++ [3] ++ [1] ++
      List.replicate (j + 1) 3) (1 :: (List.replicate (q + 1) 3 ++ 1 :: A))) (Em (List.replicate (n + 1) 3 ++
      1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++ 1 :: List.replicate n 3))) 0 0 (j + 1) 0 (q + 1)) := by
    intro A hA
    have h := tdQ (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
      1 :: List.replicate n 3)) ++ [3]) A j q (by simp) hA
    unfold Em; cnorm; exact h
  refine ⟨fun ⟨hq1, hq2⟩ => ?_, fun hn => ?_⟩
  · rw [eQ] at hq1 hq2
    obtain ⟨A, hA, r⟩ := i1 hq1
    obtain ⟨A', R', r'⟩ := e1 hq2
    exact ⟨A', R', pre.trans (r.trans ((toE A hA).trans r'))⟩
  · rw [ePL]
    by_cases hp : IsPow (q + 1)
    · obtain ⟨A, hA, r⟩ := i1 hp
      have hg : Nat.gcd (j + 1) (q + 1) ≠ 1 := fun hg => hn ⟨eQ ▸ hp, eQ ▸ hg⟩
      exact pre.trans (r.trans ((toE A hA).trans (e2 hg)))
    · obtain ⟨A, hA, r⟩ := i2 hp
      have h := fbQ (List.replicate (n + 1) 3 ++ 1 :: (mblocks U ++ List.replicate (j + 1) 2 ++ 1 :: (blocks T ++
        1 :: List.replicate n 3))) (List.replicate (q + 1) 3 ++ 1 :: A) j hW (by simp [hA])
      refine pre.trans (r.trans ?_)
      cnorm; exact h

theorem pairLoop (n : Nat) : ∀ T U, (∀ p ∈ U, 1 ≤ p) → (∀ p ∈ T, 1 ≤ p ∧ p < n + 1) →
    ((∃ P ∈ T, GP (n + 1) P) → Halt3 (PLc (n + 1) U T)) ∧
    ((¬ ∃ P ∈ T, GP (n + 1) P) → LL.Reach (PLc (n + 1) U T) (Top (n + 1 + 1) (U ++ T ++ [n + 1]))) := by
  intro T
  induction T with
  | nil =>
    intro U hU _
    refine ⟨fun ⟨P, hP, _⟩ => absurd hP List.not_mem_nil, fun _ => ?_⟩
    simpa using pairEnd n U hU
  | cons P T ih =>
    intro U hU hT
    obtain ⟨hP1, hP2⟩ := hT P List.mem_cons_self
    obtain ⟨j, rfl⟩ : ∃ j, P = j + 1 := ⟨P - 1, by omega⟩
    obtain ⟨s1, s2⟩ := pairStep n j U T hU (by omega)
    have hU' : ∀ p ∈ U ++ [j + 1], 1 ≤ p := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hU p hp
      · rw [List.mem_singleton.1 hp]; omega
    obtain ⟨t1, t2⟩ := ih (U ++ [j + 1]) hU' fun p hp => hT p (List.mem_cons_of_mem _ hp)
    refine ⟨fun ⟨P, hP, hg⟩ => ?_, fun hn => ?_⟩
    · by_cases h : GP (n + 1) (j + 1)
      · exact s1 h
      · rcases List.mem_cons.1 hP with rfl | hP
        · exact absurd hg h
        · obtain ⟨A, R, r⟩ := t1 ⟨P, hP, hg⟩
          exact ⟨A, R, (s2 h).trans r⟩
    · have h : ¬ GP (n + 1) (j + 1) := fun h => hn ⟨j + 1, List.mem_cons_self, h⟩
      have r := (s2 h).trans (t2 fun ⟨P, hP, hg⟩ => hn ⟨P, List.mem_cons_of_mem _ hP, hg⟩)
      simpa using r

/-! ## The numbers `N = 2, 3, ..` -/

theorem isPow_ge {p : Nat} (h : IsPow p) : 8 ≤ p := by
  obtain ⟨c, k, hc, hk, rfl⟩ := h
  have h1 := Nat.pow_le_pow_left hc k
  have h2 := Nat.pow_le_pow_right (n := 2) (by omega) hk
  simp at h2
  omega

open Classical in
/-- The powers below `N`, in order. -/
noncomputable def pw : Nat → List Nat
  | 0 => []
  | n + 1 => pw n ++ if IsPow n then [n] else []

theorem mem_pw : ∀ N p, p ∈ pw N ↔ p < N ∧ IsPow p := by
  intro N
  induction N with
  | zero => intro p; simp [pw]
  | succ n ih =>
    intro p
    by_cases h : IsPow n
    · simp only [pw, h, ite_true, List.mem_append, ih, List.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, h⟩
      · rintro ⟨h1, h2⟩
        by_cases e : p = n
        · exact Or.inr e
        · exact Or.inl ⟨by omega, h2⟩
    · simp only [pw, h, ite_false, List.append_nil, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_cases e : p = n
        · subst e; exact absurd h2 h
        · omega

/-- `N` halts the machine: a power with a good pair. -/
def Good (N : Nat) : Prop := IsPow N ∧ ∃ P, P < N ∧ IsPow P ∧ GP N P

/-- A run of at least one step. -/
def Reach1 (c c' : ZC) : Prop := ∃ k, 0 < k ∧ LL.zrun k c = some c'

theorem Reach1.of {a b c : ZC} (h1 : LL.Reach a b) (hq : a.q ≠ b.q) (h2 : LL.Reach b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := reach_pos h1 hq
  obtain ⟨m, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

open Classical in
theorem stepN (N : Nat) (hN : 2 ≤ N) :
    (Good N → Halt3 (Top N (pw N))) ∧ (¬ Good N → Reach1 (Top N (pw N)) (Top (N + 1) (pw (N + 1)))) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have r0 := toAI (n + 1) (pw (n + 1))
  obtain ⟨t1, t2⟩ := testN (n + 1) (by omega) (pw (n + 1))
  have hpw : ∀ p ∈ pw (n + 1), 1 ≤ p ∧ p < n + 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := (mem_pw _ p).1 hp
    exact ⟨by have := isPow_ge h2; omega, h1⟩
  obtain ⟨l1, l2⟩ := pairLoop n (pw (n + 1)) [] (fun _ h => absurd h List.not_mem_nil) hpw
  have hq : (Top (n + 1) (pw (n + 1))).q ≠ (AIc (n + 1) (pw (n + 1))).q := by
    show QBeal.«CNb» ≠ QBeal.«AI0»; decide
  refine ⟨fun ⟨hp, P, hPN, hP, hg⟩ => ?_, fun hn => ?_⟩
  · obtain ⟨A, R, r⟩ := l1 ⟨P, (mem_pw _ P).2 ⟨hPN, hP⟩, hg⟩
    exact ⟨A, R, r0.trans ((t1 hp).trans r)⟩
  · have e : pw (n + 1 + 1) = pw (n + 1) ++ if IsPow (n + 1) then [n + 1] else [] := rfl
    by_cases hp : IsPow (n + 1)
    · have r := (t1 hp).trans (l2 fun ⟨P, hP, hg⟩ =>
        hn ⟨hp, P, ((mem_pw _ P).1 hP).1, ((mem_pw _ P).1 hP).2, hg⟩)
      rw [e]
      simp only [hp, ↓reduceIte, List.nil_append] at r ⊢
      exact Reach1.of r0 hq r
    · rw [e]
      simp only [hp, ↓reduceIte, List.append_nil]
      exact Reach1.of r0 hq (t2 hp)

open Classical in
theorem pw2 : pw 2 = [] := by
  have h0 : ¬ IsPow 0 := fun h => by have := isPow_ge h; omega
  have h1 : ¬ IsPow 1 := fun h => by have := isPow_ge h; omega
  simp [pw, h0, h1]

theorem start : LL.Reach (hdR QBeal.«I0» [] []) (Top 2 (pw 2)) := by
  rw [pw2]
  have h1 := init
  have h2 := maM [3] [1] (by simp) (by simp)
  have h3 := maEnd (1 :: [1]) (by simp)
  unfold Top
  simp only [List.cons_append, List.nil_append, blocks_nil] at *
  exact h1.trans (h2.trans h3)

/-- With no good `n < k + 2`, the machine reaches `N = k + 2`. -/
theorem reachTop : ∀ k, (∀ n, 2 ≤ n → n < k + 2 → ¬ Good n) →
    ∃ t, k ≤ t ∧ LL.zconf t = some (Top (k + 2) (pw (k + 2))) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ := start
    exact ⟨0 + m, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ k ih =>
    intro hg
    obtain ⟨t, ht, h⟩ := ih fun n h1 h2 => hg n h1 (by omega)
    obtain ⟨m, hm, e⟩ := (stepN (k + 2) (by omega)).2 (hg (k + 2) (by omega) (by omega))
    exact ⟨t + m, by omega, (zconf_add LL t m h e).1⟩

theorem haltOr : ∀ k, Halt3 (hdR QBeal.«I0» [] []) ∨ LL.Reach (hdR QBeal.«I0» [] []) (Top (k + 2) (pw (k + 2))) := by
  intro k
  induction k with
  | zero => exact Or.inr start
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inl h
    · by_cases hg : Good (k + 2)
      · obtain ⟨A, R, r⟩ := (stepN (k + 2) (by omega)).1 hg
        exact Or.inl ⟨A, R, h.trans r⟩
      · obtain ⟨m, -, e⟩ := (stepN (k + 2) (by omega)).2 hg
        exact Or.inr (h.trans ⟨m, e⟩)

theorem halt_of_good (N : Nat) (hN : 2 ≤ N) (hg : Good N) : Halt3 (hdR QBeal.«I0» [] []) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  rcases haltOr k with h | h
  · exact h
  · obtain ⟨A, R, r⟩ := (stepN (k + 2) (by omega)).1 hg
    exact ⟨A, R, h.trans r⟩

theorem hd_R0 (q : Nat) (A R : List Nat) (x : Nat) : (hd q (A ++ [x]) R).R 0 = x := by
  simp [hd, atL, SC.den, dL, Item.den, List.reverse_append]
  rfl

theorem haltCfg (h : Halt3 (hdR QBeal.«I0» [] [])) :
    ∃ t c, bealLogic.conf t = some c ∧ (c.q, c.tape c.head) ∈ bealHalt := by
  obtain ⟨A, R, m, hm⟩ := h
  obtain ⟨c', hc', hrel⟩ := zconf_rel LL (0 + m) _ (zconf_add LL 0 m rfl hm).1
  refine ⟨0 + m, c', hc', ?_⟩
  have h1 : c'.q = QBeal.«EQ3» := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = 1 := by
    have := hrel.R 0
    simp at this
    rw [this]
    exact hd_R0 _ A R 1
  rw [h1, h2]
  decide

/-! ## Beal's conjecture -/

theorem good_of_not_beal (h : ¬ ZC.Beal) : ∃ N, 2 ≤ N ∧ Good N := by
  refine Classical.byContradiction fun hn => h fun A B C x y z hA hB hx hy hz e hg => hn ?_
  have hPa : 8 ≤ A ^ x := isPow_ge ⟨A, x, hA, hx, rfl⟩
  have hQb : 8 ≤ B ^ y := isPow_ge ⟨B, y, hB, hy, rfl⟩
  have hC : 2 ≤ C := by
    rcases C with _ | _ | C
    · rw [Nat.zero_pow (by omega)] at e; omega
    · rw [Nat.one_pow] at e; omega
    · omega
  refine ⟨C ^ z, by omega, ⟨C, z, hC, hz, rfl⟩, A ^ x, by omega, ⟨A, x, hA, hx, rfl⟩, ?_, ?_⟩
  · rw [← e, Nat.add_sub_cancel_left]; exact ⟨B, y, hB, hy, rfl⟩
  · rw [← e, Nat.add_sub_cancel_left]; exact Nat.Coprime.pow x y hg

theorem not_beal_of_good (N : Nat) (hg : Good N) : ¬ ZC.Beal := by
  obtain ⟨⟨C, z, hC, hz, rfl⟩, P, hPN, ⟨A, x, hA, hx, rfl⟩, ⟨B, y, hB, hy, hQ⟩, hgcd⟩ := hg
  intro hb
  apply hb A B C x y z hA hB hx hy hz (by omega)
  rw [← hQ] at hgcd
  have dA : A ∣ A ^ x := by have := Nat.pow_dvd_pow A (show 1 ≤ x by omega); rwa [Nat.pow_one] at this
  have dB : B ∣ B ^ y := by have := Nat.pow_dvd_pow B (show 1 ≤ y by omega); rwa [Nat.pow_one] at this
  exact Nat.Coprime.coprime_dvd_left dA (Nat.Coprime.coprime_dvd_right dB hgcd)

end ZP.BL

/-- The Beal machine halts iff Beal's conjecture fails. -/
theorem ZC.bealHalts_iff : ZC.Halts ZC.bealMachine ↔ ¬ ZC.Beal := by
  refine ZP.beal_halts_iff ZC.Beal (fun hB k => ?_) (fun hB => ?_)
  · obtain ⟨t, hk, h⟩ := ZP.BL.reachTop k fun n _ _ hg => ZP.BL.not_beal_of_good n hg hB
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (t - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · obtain ⟨N, hN, hg⟩ := ZP.BL.good_of_not_beal hB
    exact ZP.BL.haltCfg (ZP.BL.halt_of_good N hN hg)
