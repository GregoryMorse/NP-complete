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

end ZP.AB
