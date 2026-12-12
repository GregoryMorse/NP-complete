module

public import ZP.Cryptid.AllDefs
public import ZP.PrimeNum

@[expose] public section

/-!
# The radical, as the abc machine computes it

`ZC.rad n` is the product of the primes dividing `n`. The machine divides `x` by `d` while
`d² | x`, for `d = 2, 3, …`, until `d > x`; what is left has the primes of `x` and no square
factor, so it is `rad x` (`rad_eq`).
-/

namespace ZP.AB

open ZC


/-- `f 0 * f 1 * … * f (N - 1)`. -/
def pr (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | N + 1 => pr f N * f N

theorem foldl_mul (l : List Nat) (a : Nat) : l.foldl (· * ·) a = a * l.foldl (· * ·) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, ih (1 * x)]; simp [Nat.mul_assoc]

theorem foldl_pr (f : Nat → Nat) : ∀ N, ((List.range N).map f).foldl (· * ·) 1 = pr f N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_mul, foldl_pr f N]
    simp [pr]

theorem pr_mul (f g : Nat → Nat) : ∀ N, pr (fun p => f p * g p) N = pr f N * pr g N
  | 0 => rfl
  | N + 1 => by simp only [pr, pr_mul f g N]; exact Nat.mul_mul_mul_comm _ _ _ _

theorem pr_congr {f g : Nat → Nat} : ∀ N, (∀ p, p < N → f p = g p) → pr f N = pr g N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [pr]; rw [pr_congr N (fun p hp => h p (by omega)), h N (by omega)]

theorem pr_tail (f : Nat → Nat) (N : Nat) : ∀ M, (∀ p, N ≤ p → p < N + M → f p = 1) →
    pr f (N + M) = pr f N
  | 0, _ => rfl
  | M + 1, h => by
    rw [show N + (M + 1) = N + M + 1 by omega]
    simp only [pr]
    rw [pr_tail f N M (fun p h1 h2 => h p h1 (by omega)), h (N + M) (by omega) (by omega), Nat.mul_one]

theorem pr_one (f : Nat → Nat) (N : Nat) (h : ∀ p, p < N → f p = 1) : pr f N = 1 := by
  have := pr_tail f 0 N (fun p _ h2 => h p (by omega))
  simpa [pr] using this

theorem pr_single (q : Nat) : ∀ N, q < N → pr (fun p => if p = q then q else 1) N = q
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    simp only [pr]
    by_cases e : N = q
    · subst e
      rw [pr_one _ _ (fun p hp => by simp; omega)]; simp
    · rw [pr_single q N (by omega)]; simp [e]

theorem isPrime_iff_isP (p : Nat) : IsPrime p ↔ IsP p := by
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hdl := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge d 2 with l | l
    · have : d ≠ 0 := by rintro rfl; have := Nat.eq_zero_of_zero_dvd hd; omega
      omega
    · rcases Nat.lt_or_ge d p with l' | l'
      · exact absurd (Nat.mod_eq_zero_of_dvd hd) (h d l' l)
      · exact Or.inr (by omega)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d h1 h3 h4 => ?_⟩
    rcases h d (Nat.dvd_of_mod_eq_zero h4) with e | e <;> omega

open Classical in
/-- The factor of `p` in `rad n`. -/
noncomputable def fx (n p : Nat) : Nat := if IsPrime p ∧ n % p = 0 then p else 1

theorem rad_pr (n : Nat) : rad n = pr (fx n) (n + 1) := by
  unfold rad; rw [← foldl_pr]; rfl

open Classical in
theorem fx_big (n p : Nat) (hn : 1 ≤ n) (hp : n < p) : fx n p = 1 := by
  unfold fx; rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]; rw [Nat.mod_eq_of_lt hp]; omega

theorem rad_ext (n N : Nat) (hn : 1 ≤ n) (hN : n + 1 ≤ N) : pr (fx n) N = rad n := by
  rw [rad_pr, show N = n + 1 + (N - (n + 1)) by omega, pr_tail]
  intro p h1 _; exact fx_big n p hn (by omega)

/-- The primes of `x` are those of `r`. -/
def PD (x r : Nat) : Prop := ∀ p, IsP p → (p ∣ x ↔ p ∣ r)

/-- No square factor. -/
def SqF (r : Nat) : Prop := ∀ m, 2 ≤ m → ¬ m * m ∣ r

open Classical in
theorem fx_congr {x r : Nat} (h : PD x r) (p : Nat) : fx x p = fx r p := by
  unfold fx
  by_cases hp : IsPrime p
  · have := h p ((isPrime_iff_isP p).1 hp)
    simp only [hp, true_and, ← Nat.dvd_iff_mod_eq_zero, this]
  · simp [hp]

open Classical in
theorem pr_sqf : ∀ r, 1 ≤ r → SqF r → ∀ N, r + 1 ≤ N → pr (fx r) N = r := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr hs N hN
    rcases Nat.lt_or_ge r 2 with l | l
    · obtain rfl : r = 1 := by omega
      exact pr_one _ _ (fun p _ => by
        unfold fx; rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]; rintro ⟨⟨h2, -⟩, h⟩; rw [Nat.mod_eq_of_lt (by omega)] at h; omega)
    · obtain ⟨q, hq, ⟨m, rfl⟩⟩ := exists_isP_dvd l
      have hq2 := hq.1
      have hm : 1 ≤ m := by rcases m with _ | m; simp at hr; omega
      have hqm : ¬ q ∣ m := fun ⟨c, hc⟩ => hs q hq2 ⟨c, by rw [hc, Nat.mul_assoc]⟩
      have hml : m < q * m := by
        have := Nat.mul_le_mul_right m hq2; omega
      have hsm : SqF m := fun k hk hd => hs k hk (Nat.dvd_trans hd (Nat.dvd_mul_left m q))
      have e : ∀ p, p < N → fx (q * m) p = (if p = q then q else 1) * fx m p := by
        intro p _
        unfold fx
        by_cases hp : IsPrime p
        · have hp' := (isPrime_iff_isP p).1 hp
          simp only [hp, true_and, ← Nat.dvd_iff_mod_eq_zero]
          by_cases e : p = q
          · subst e; simp [hqm, Nat.dvd_mul_right]
          · have : p ∣ q * m ↔ p ∣ m := by
              constructor
              · intro h
                rcases hp'.dvd_mul h with h | h
                · exact absurd (hq.eq_of_dvd hp' h) e
                · exact h
              · exact fun h => Nat.dvd_trans h (Nat.dvd_mul_left m q)
            simp [e, this]
        · simp only [hp, false_and, ite_false]
          by_cases e : p = q
          · subst e; exact absurd ((isPrime_iff_isP p).2 hq) hp
          · simp [e]
      rw [pr_congr N e, pr_mul, pr_single q N (by have := Nat.le_mul_of_pos_right q hm; omega),
        ih m hml hm hsm N (by omega)]

/-- What the machine leaves is the radical. -/
theorem rad_eq {x r : Nat} (hx : 1 ≤ x) (hr : 1 ≤ r) (h : PD x r) (hs : SqF r) : rad x = r := by
  rw [← rad_ext x (x + r + 1) hx (by omega), pr_congr _ (fun p _ => fx_congr h p)]
  exact pr_sqf r hr hs _ (by omega)

theorem sq_iff (x d : Nat) (hd : 0 < d) : d * d ∣ x ↔ x % d = 0 ∧ x / d % d = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Nat.mul_assoc, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hd, Nat.mul_mod_right]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 := Nat.div_add_mod x d
    have e2 := Nat.div_add_mod (x / d) d
    rw [h1, Nat.add_zero] at e1; rw [h2, Nat.add_zero] at e2
    exact ⟨x / d / d, by rw [Nat.mul_assoc, e2, e1]⟩

/-- `x := x / d` keeps the primes when `d² | x`. -/
theorem pd_div (x d : Nat) (hd : 0 < d) (h : d * d ∣ x) : PD x (x / d) := by
  intro p hp
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  constructor
  · intro h
    rcases hp.dvd_mul h with h | h
    · exact Nat.dvd_trans h (Nat.dvd_mul_right d c)
    · exact h
  · exact fun h => Nat.dvd_trans h (Nat.dvd_mul_left _ d)

theorem pd_trans {x y z : Nat} (h1 : PD x y) (h2 : PD y z) : PD x z :=
  fun p hp => (h1 p hp).trans (h2 p hp)

theorem pd_refl (x : Nat) : PD x x := fun _ _ => Iff.rfl

/-! ## The power loop ends -/

theorem bern (r : Nat) : ∀ N, r ^ N * (r + N) ≤ (r + 1) ^ N * r
  | 0 => by simp
  | N + 1 => by
    have ih := bern r N
    have hp : r ^ N ≤ (r + 1) ^ N := Nat.pow_le_pow_left (Nat.le_succ r) N
    calc r ^ (N + 1) * (r + (N + 1)) = r * (r ^ N * (r + N)) + r ^ N * r := by
          rw [Nat.pow_succ]; simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
      _ ≤ r * ((r + 1) ^ N * r) + (r + 1) ^ N * r :=
          Nat.add_le_add (Nat.mul_le_mul_left r ih) (Nat.mul_le_mul_right r hp)
      _ = (r + 1) ^ (N + 1) * r := by
          rw [Nat.pow_succ]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; ac_rfl

/-- For `r < c` some `c^n` beats `r^(n+1)`. -/
theorem exists_gt (c r : Nat) (hr : 1 ≤ r) (hrc : r < c) : ∃ n, r ^ (n + 1) < c ^ n := by
  refine ⟨r * r + 1, ?_⟩
  have b := bern r (r * r + 1)
  have hp : 0 < r ^ (r * r + 1) := Nat.pow_pos hr
  have h1 : r ^ (r * r + 1) * (r * r) < r ^ (r * r + 1) * (r + (r * r + 1)) :=
    (Nat.mul_lt_mul_left hp).2 (by omega)
  have h2 : (r + 1) ^ (r * r + 1) * r ≤ c ^ (r * r + 1) * r :=
    Nat.mul_le_mul_right r (Nat.pow_le_pow_left hrc _)
  have h3 : r ^ (r * r + 1 + 1) * r = r ^ (r * r + 1) * (r * r) := by
    rw [Nat.pow_succ]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_right (a := r) (by omega)

theorem gt_succ (c r m : Nat) (hr : 1 ≤ r) (hrc : r < c) (h : r ^ (m + 1) < c ^ m) :
    r ^ (m + 1 + 1) < c ^ (m + 1) := by
  rw [Nat.pow_succ, Nat.pow_succ c]
  calc r ^ (m + 1) * r < c ^ m * r := (Nat.mul_lt_mul_right hr).2 h
    _ ≤ c ^ m * c := Nat.mul_le_mul_left _ (Nat.le_of_lt hrc)

theorem gt_mono (c r : Nat) (hr : 1 ≤ r) (hrc : r < c) (j : Nat) (h : r ^ (j + 1) < c ^ j) :
    ∀ k, r ^ (j + k + 1) < c ^ (j + k)
  | 0 => h
  | k + 1 => gt_succ c r (j + k) hr hrc (gt_mono c r hr hrc j h k)

theorem pr_pos (f : Nat → Nat) (h : ∀ p, 1 ≤ f p) : ∀ N, 1 ≤ pr f N
  | 0 => Nat.le_refl _
  | N + 1 => by simp only [pr]; exact Nat.mul_le_mul (pr_pos f h N) (h N)

open Classical in
theorem rad_pos (n : Nat) : 1 ≤ rad n := by
  rw [rad_pr]
  refine pr_pos _ (fun p => ?_) _
  unfold fx; split
  · rename_i h; have := h.1.1; omega
  · exact Nat.le_refl _

/-- What a round with the composition `a + b` outputs: nothing, or the index `v` of the first
compare `c^(v-1)` against `rad(abc)^v` that `c` wins. -/
def Out (a b : Nat) : Option Nat → Prop
  | none => ¬ (Nat.gcd a b = 1 ∧ rad (a * b * (a + b)) < a + b)
  | some v => Nat.gcd a b = 1 ∧ 1 ≤ v ∧ rad (a * b * (a + b)) ^ v < (a + b) ^ (v - 1) ∧
      ∀ j, j + 1 < v → (a + b) ^ j ≤ rad (a * b * (a + b)) ^ (j + 1)

/-! ## The compositions in order -/

/-- The composition after `(a, b)`. -/
def nxt (a b : Nat) : Nat × Nat := if 2 ≤ b then (a + 1, b - 1) else (1, a + 1)

/-- The `m`-th composition: `(1, 1), (1, 2), (2, 1), (1, 3), …`. -/
def pp : Nat → Nat × Nat
  | 0 => (1, 1)
  | m + 1 => nxt (pp m).1 (pp m).2

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n + 1

/-- The index of `(a, b)`. -/
def idx (a b : Nat) : Nat := tri (a + b - 2) + a - 1

theorem pp_pos : ∀ m, 1 ≤ (pp m).1 ∧ 1 ≤ (pp m).2
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | m + 1 => by
    have := pp_pos m
    simp only [pp, nxt]; split <;> simp <;> omega

theorem idx_pp : ∀ m, idx (pp m).1 (pp m).2 = m
  | 0 => rfl
  | m + 1 => by
    have ih := idx_pp m
    have hp := pp_pos m
    simp only [pp, nxt]
    generalize (pp m).1 = a, (pp m).2 = b at ih hp
    unfold idx at ih ⊢
    split
    · simp only
      rw [show a + 1 + (b - 1) - 2 = a + b - 2 by omega]; omega
    · simp only
      rw [show 1 + (a + 1) - 2 = (a + b - 2) + 1 by omega, tri]; omega

theorem tri_zero : ∀ n, tri n = 0 → n = 0
  | 0, _ => rfl
  | n + 1, h => by simp [tri] at h

theorem pp_idx : ∀ n a b, 1 ≤ a → 1 ≤ b → idx a b = n → pp n = (a, b)
  | 0, a, b, ha, hb, h => by
    unfold idx at h
    have h1 : a = 1 := by omega
    have h2 := tri_zero (a + b - 2) (by omega)
    simp [pp]; omega
  | n + 1, a, b, ha, hb, h => by
    unfold idx at h
    rcases Nat.lt_or_ge 1 a with l | l
    · have := pp_idx n (a - 1) (b + 1) (by omega) (by omega)
        (by unfold idx; rw [show a - 1 + (b + 1) - 2 = a + b - 2 by omega]; omega)
      simp only [pp, this, nxt]
      rw [ite_eq_left (by omega)]; congr 1 <;> omega
    · obtain rfl : a = 1 := by omega
      obtain ⟨k, hk⟩ : ∃ k, 1 + b - 2 = k + 1 := by
        rcases Nat.lt_or_ge 1 b with l' | l'
        · exact ⟨b - 2, by omega⟩
        · rw [show 1 + b - 2 = 0 by omega] at h; simp [tri] at h
      rw [hk, tri] at h
      have := pp_idx n (b - 1) 1 (by omega) (Nat.le_refl _)
        (by unfold idx; rw [show b - 1 + 1 - 2 = k by omega]; omega)
      simp only [pp, this, nxt]
      rw [ite_eq_right (by omega)]; congr 1; omega

theorem tri_mono : ∀ {m n}, m ≤ n → tri m ≤ tri n := by
  intro m n h
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with e | l
    · exact e ▸ Nat.le_refl _
    · have := ih (by omega); simp only [tri]; omega

theorem tri_ge : ∀ n, n ≤ tri n
  | 0 => Nat.le_refl _
  | n + 1 => by have := tri_ge n; simp only [tri]; omega

/-- A late composition is a big one. -/
theorem pp_big (m : Nat) : m ≤ tri ((pp m).1 + (pp m).2) := by
  have h := idx_pp m
  have hp := pp_pos m
  unfold idx at h
  have := tri_mono (show (pp m).1 + (pp m).2 - 2 + 1 ≤ (pp m).1 + (pp m).2 by omega)
  simp only [tri] at this
  omega

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem le_sumTo (f : Nat → Nat) : ∀ k v, v < k → f v ≤ sumTo f k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, v, h => by
    simp only [sumTo]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
    · subst e; omega
    · have := le_sumTo f k v l; omega

theorem out_lt {a b v : Nat} (h : Out a b (some v)) : rad (a * b * (a + b)) < a + b := by
  obtain ⟨-, h1, h2, -⟩ := h
  have hr := rad_pos (a * b * (a + b))
  apply Classical.byContradiction
  intro c
  have : (a + b) ^ (v - 1) ≤ rad (a * b * (a + b)) ^ v :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- abc fails iff some round output recurs forever. -/
theorem abc_iff (o : Nat → Option Nat) (ho : ∀ m, Out (pp m).1 (pp m).2 (o m)) :
    ¬ ABC ↔ ∃ v, ∀ N, ∃ m, N ≤ m ∧ o m = some v := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hc
    apply hn
    intro n hn1
    have hb : ∀ v, ∃ N, ∀ m, N ≤ m → o m ≠ some v := fun v =>
      Classical.byContradiction fun c => hc ⟨v, fun N => Classical.byContradiction fun c' =>
        c ⟨N, fun m hm e => c' ⟨m, hm, e⟩⟩⟩
    refine ⟨sumTo (fun v => Classical.choose (hb v)) (n + 2) + 2, fun a b ha hb' hg hlt => Classical.byContradiction fun hC => ?_⟩
    have hi := pp_idx (idx a b) a b ha hb' rfl
    have hge : sumTo (fun v => Classical.choose (hb v)) (n + 2) < idx a b := by
      have := tri_ge (a + b - 2); unfold idx; omega
    have hm := ho (idx a b)
    rw [hi] at hm
    dsimp only at hm
    cases e : o (idx a b) with
    | none =>
      rw [e] at hm
      apply hm ⟨hg, ?_⟩
      apply Classical.byContradiction
      intro c
      have : (a + b) ^ n ≤ rad (a * b * (a + b)) ^ (n + 1) :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right (by have := rad_pos (a * b * (a + b)); omega) (by omega))
      omega
    | some v =>
      rw [e] at hm
      obtain ⟨-, hv1, -, hv3⟩ := hm
      have hvn : v < n + 2 := Classical.byContradiction fun c => by
        have := hv3 n (by omega); omega
      have := Classical.choose_spec (hb v) (idx a b)
        (by have := le_sumTo (fun v => Classical.choose (hb v)) (n + 2) v hvn; omega)
      exact this e
  · rintro ⟨v, hv⟩ habc
    obtain ⟨m0, -, e0⟩ := hv 0
    have h0 := ho m0
    rw [e0] at h0
    obtain ⟨-, hv1, hv2, -⟩ := h0
    have hv2' : 2 ≤ v := by
      have := rad_pos ((pp m0).1 * (pp m0).2 * ((pp m0).1 + (pp m0).2))
      rcases Nat.lt_or_ge v 2 with l | l
      · obtain rfl : v = 1 := by omega
        simp at hv2; omega
      · exact l
    obtain ⟨C, hC⟩ := habc (v - 1) (by omega)
    obtain ⟨m, hm, e⟩ := hv (tri C + 1)
    have h := ho m
    rw [e] at h
    obtain ⟨hg, -, h2, -⟩ := h
    have hp := pp_pos m
    have c1 := hC _ _ hp.1 hp.2 hg (by rw [show v - 1 + 1 = v by omega]; exact h2)
    have c2 := pp_big m
    have c3 := tri_mono c1
    omega

end ZP.AB
