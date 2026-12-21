import NPFormal.ColumnCounts

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ColumnTransport

/-- A threshold port t is true exactly when the prefix reaches t.
Specializing on the control bit selects one predecessor port. -/
theorem step (n t x : Nat) (bit : x ≤ 1) :
    t ≤ n + x ↔ if x = 0 then t ≤ n else t - 1 ≤ n := by
  split <;> omega

theorem swap (n t x y : Nat) :
    t ≤ n + x + y ↔ t ≤ n + y + x := by omega

theorem compress (n t input s c : Nat) (cell : input = s + 2*c) :
    t ≤ 2*n + input ↔ t ≤ 2*(n+c) + s := by omega

theorem double (t n : Nat) : t ≤ 2*n ↔ (t+1)/2 ≤ n := by omega

/-- A correction can be removed from each side and a different suffix
appended. Only equality of the two changes is required. -/
theorem exchange (a b g f x y : Nat) (old : a+g = b+f)
    (delta : f+x = g+y) : a+x = b+y := by omega

theorem fromPorts (a b width : Nat) (ha : a ≤ width) (hb : b ≤ width)
    (ports : ∀ t, 0 < t → t ≤ width → (t ≤ a ↔ t ≤ b)) : a = b := by
  by_cases h : a = b
  · exact h
  by_cases hg : a < b
  · have := ports b (by omega) hb
    omega
  · have := ports a (by omega) ha
    omega

/-- The selected low bits agree, and the next column starts with equal
counts. These counts can include the two sides' different correction terms. -/
theorem boundary (s t u v : Nat) (hs : s ≤ 1) (ht : t ≤ 1)
    (same : s + 2*u = t + 2*v) : s = t ∧ u = v := by
  have low := (ColumnCounts.regroup s u 0 t v 0 hs ht same).1
  omega

/-- A pair of adjacent multiplier bits and the overlap from the previous
pair. The magnitude selects zero, the current bit or its predecessor.
The high multiplier bit complements the selected bit. -/
def digit (l m n a b : Bool) : Bool :=
  let mag := if l != m then a else if m != n then b else false
  xor mag n

def transfer (l m n a : Bool) : Nat :=
  if 2 ≤ l.toNat + m.toNat + n.toNat then a.toNat else 0

/-- b is the preceding multiplicand bit. Its product with n is W.
In the first position b is zero and n occurs as an added bit instead
of a prior correction. The same equation covers both placements. -/
theorem radix4 (l m n a b : Bool) :
    transfer l m n b + (a && l).toNat +
      ((a && m).toNat + (b && n).toNat + 2*n.toNat) =
    n.toNat + ((digit l m n a b).toNat +
      2*(transfer l m n a + (b && n).toNat)) := by
  cases l <;> cases m <;> cases n <;> cases a <;> cases b <;> decide

theorem retireTwo (a b : Bool) :
    2 = a.toNat + b.toNat + ((!a).toNat + (!b).toNat) := by
  cases a <;> cases b <;> decide

theorem retireOne (a : Bool) :
    2 = 1 + a.toNat + (!a).toNat := by cases a <;> decide

end NPFormal.ColumnTransport
