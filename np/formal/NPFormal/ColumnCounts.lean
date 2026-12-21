import Std

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ColumnCounts

/-- Two certified column compressors. The second consumes the first low
bit. Carries have the same weight even when the cells differ in arity. -/
theorem linked (left rest mid lo a b : Nat)
    (first : left = mid + 2 * a) (second : mid + rest = lo + 2 * b)
    (low : lo ≤ 1) (ca : a ≤ 1) (cb : b ≤ 1) :
    let total := left + rest
    total % 2 = lo ∧
    total / 2 % 2 = (a + b) % 2 ∧
    total / 4 = (a + b) / 2 ∧
    total = lo + 2 * ((a + b) % 2) + 4 * ((a + b) / 2) ∧ total < 8 := by
  dsimp
  omega

/-- Both output pins and all three inputs are complemented together.
An inverted half-adder does not satisfy this identity. -/
theorem complementFull (x y z s c : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hs : s ≤ 1) (hc : c ≤ 1)
    (add : x + y + z = s + 2 * c) :
    (1 - x) + (1 - y) + (1 - z) = (1 - s) + 2 * (1 - c) := by
  omega

/-- Equal input totals give equal low bits and equal compressed carries.
No correspondence between individual carry outputs is necessary. -/
theorem regroup (s a b t d e : Nat) (hs : s ≤ 1) (ht : t ≤ 1)
    (same : s + 2 * (a + b) = t + 2 * (d + e)) :
    s = t ∧ (a + b) % 2 = (d + e) % 2 ∧ (a + b) / 2 = (d + e) / 2 := by
  omega

/-- Checking a separate formula with a disagreement selector tests
the local links. It does not assert inconsistency of the base input. -/
theorem rejectChallenge {I : Type} (x ref pick : I → Prop)
    (forward : ∀ i, x i → ref i) (back : ∀ i, ref i → x i)
    (somePick : ∃ i, pick i)
    (pos : ∀ i, pick i → x i ∨ ref i)
    (neg : ∀ i, pick i → ¬x i ∨ ¬ref i) : False := by
  obtain ⟨i, hi⟩ := somePick
  have hx : x i := (pos i hi).elim id (back i)
  exact (neg i hi).elim (fun no => no hx) (fun no => no (forward i hx))

end NPFormal.ColumnCounts
