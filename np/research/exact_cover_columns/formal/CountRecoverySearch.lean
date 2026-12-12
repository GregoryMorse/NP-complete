import OrdinalBits

/- The bounded residue search shared by the one-constraint rank encoders. -/

namespace NPFormal.CountRecoverySearch

def splitTwos (n : Nat) : Nat × Nat :=
  if cut : 0 < n ∧ n % 2 = 0 then
    let tail := splitTwos (n / 2)
    (tail.1 + 1, tail.2)
  else (0, n)
termination_by n
decreasing_by exact Nat.div_lt_self cut.1 (by decide)

theorem splitTwos_spec (n : Nat) (positive : 0 < n) :
    n = 2^(splitTwos n).1 * (splitTwos n).2 ∧ (splitTwos n).2 % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [splitTwos]
    split
    · rename_i cut
      have lower := Nat.div_lt_self cut.1 (by decide : 1 < 2)
      have tailPositive : 0 < n / 2 := by omega
      obtain ⟨decomp, odd⟩ := ih (n / 2) lower tailPositive
      refine ⟨?_, odd⟩
      change n = 2^((splitTwos (n/2)).1 + 1) * (splitTwos (n/2)).2
      calc
        n = 2 * (n/2) := by omega
        _ = 2 * (2^(splitTwos (n/2)).1 * (splitTwos (n/2)).2) := congrArg (2 * ·) decomp
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm (2^_) 2, Nat.mul_assoc]
    · rename_i odd
      have parity : n % 2 = 1 := by omega
      exact ⟨by simp, parity⟩

def mersenne (odd : Nat) : Bool := 2^(odd+1).log2 == odd+1

theorem mersenne_power (h : Nat) : mersenne (2^h-1) = true := by
  have size := Nat.two_pow_pos h
  have eq : 2^h - 1 + 1 = 2^h := by omega
  simp [mersenne, eq, Nat.log2_two_pow]

def scan (modulus : Nat) : (steps start residue : Nat) → Option Nat
  | 0, _, _ => none
  | steps+1, start, residue =>
    let next := (2 * residue) % modulus
    if next = 1 then some (start+1) else scan modulus steps (start+1) next

def scanSpec (d start budget : Nat) : Option Nat → Prop
  | none => ∀ h, start < h → h ≤ start+budget → 2^h % d ≠ 1
  | some h => start < h ∧ h ≤ start+budget ∧ 2^h % d = 1 ∧
      ∀ j, start < j → j < h → 2^j % d ≠ 1

private theorem next_residue (d start : Nat) : (2 * (2^start % d)) % d = 2^(start+1) % d := by
  calc
    _ = ((2 % d) * (2^start % d)) % d := by rw [Nat.mul_mod, Nat.mod_mod]
    _ = (2 * 2^start) % d := by rw [← Nat.mul_mod]
    _ = _ := by rw [Nat.pow_succ, Nat.mul_comm 2 (2^start)]

theorem scan_correct (d budget start : Nat) :
    scanSpec d start budget (scan d budget start (2^start % d)) := by
  induction budget generalizing start with
  | zero =>
    intro h greater covered
    omega
  | succ budget ih =>
    rw [scan, next_residue]
    by_cases hit : 2^(start+1) % d = 1
    · rw [ite_eq_left hit]
      refine ⟨by omega, by omega, hit, ?_⟩
      intro j rises before
      omega
    · rw [ite_eq_right hit]
      have rest := ih (start+1)
      cases next : scan d budget (start+1) (2^(start+1) % d) with
      | none =>
        rw [next] at rest
        intro h greater covered
        by_cases first : h = start+1
        · simpa only [first] using hit
        · exact rest h (by omega) (by omega)
      | some found =>
        rw [next] at rest
        obtain ⟨greater, covered, valid, earlier⟩ := rest
        refine ⟨by omega, by omega, valid, ?_⟩
        intro j above before
        by_cases first : j = start+1
        · simpa only [first] using hit
        · exact earlier j (by omega) before

def firstWidth (d budget : Nat) : Option Nat := scan d budget 0 1

theorem firstWidth_correct {d : Nat} (large : 1 < d) (budget : Nat) :
    scanSpec d 0 budget (firstWidth d budget) := by
  simpa [firstWidth, Nat.mod_eq_of_lt large] using scan_correct d budget 0

theorem mersenne_divisor {d h : Nat} (positive : 0 < d) (residue : 2^h % d = 1) :
    d * ((2^h - 1) / d) = 2^h - 1 := by
  have division := Nat.mod_add_div (2^h) d
  rw [residue] at division
  have eq : 2^h-1 = d * (2^h/d) := by omega
  conv => lhs; rw [eq, Nat.mul_comm d (2^h / d), Nat.mul_div_cancel _ positive]
  exact eq.symm

structure Multiple (count : Nat) where
  free : Nat
  odd : Nat
  active : Nat
  factor : Nat
  odd_part : count = 2^free * odd ∧ odd % 2 = 1
  residue : 2^active % odd = 1
  earlier : ∀ h, 0 < h → h < active → 2^h % odd ≠ 1
  strict : 1 < factor
  models : count * factor = 2^free * (2^active - 1)

def choose (count budget : Nat) : Option (Multiple count) := by
  if small : count ≤ 1 then exact none
  else
    let pair := splitTwos count
    have parts : count = 2^pair.1 * pair.2 ∧ pair.2%2 = 1 := splitTwos_spec count (by omega)
    if skip : mersenne pair.2 = true then exact none
    else
      have large : 1 < pair.2 := by
        have nonone : pair.2 ≠ 1 := fun same => skip (same ▸ (show mersenne 1 = true by decide))
        have odd := parts.2
        omega
      match found : firstWidth pair.2 budget with
      | none => exact none
      | some h =>
        have spec := firstWidth_correct large budget
        rw [found] at spec
        have positive : 0 < h := spec.1
        have divides := mersenne_divisor (by omega : 0 < pair.2) spec.2.2.1
        let q := (2^h - 1) / pair.2
        have strict : 1 < q := by
          have power : 2 ≤ 2^h := Nat.pow_le_pow_right (by decide : 1 <= (2 : Nat)) positive
          have nonzero : q ≠ 0 := by
            intro same
            change pair.2 * q = 2^h - 1 at divides
            rw [same, Nat.mul_zero] at divides
            omega
          have nonone : q ≠ 1 := by
            intro same
            change pair.2 * q = 2^h - 1 at divides
            rw [same, Nat.mul_one] at divides
            exact skip (divides ▸ mersenne_power h)
          exact Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero nonzero) (Ne.symm nonone)
        exact some {
          free := pair.1, odd := pair.2, active := h, factor := q
          odd_part := parts, residue := spec.2.2.1, earlier := spec.2.2.2
          strict := strict
          models := by
            calc
              count * q = (2^pair.1 * pair.2) * q := congrArg (· * q) parts.1
              _ = 2^pair.1 * (2^h - 1) := by rw [Nat.mul_assoc, divides] }

end NPFormal.CountRecoverySearch
