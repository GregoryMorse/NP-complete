import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WindowHall

/-- Two nonnegative offsets in the same window are too close to coexist. -/
theorem apart {x y h : Nat} (pos : 0 < h) (le : x+h ≤ y) : x/h < y/h := by
  calc
    x/h < x/h + 1 := Nat.lt_succ_self _
    _ = (x+h)/h := (Nat.add_div_right x pos).symm
    _ ≤ y/h := Nat.div_le_div_right le

/-- Relative to one occupied bin, the other k+1 offsets are in the
closed interval [h,b-h]. Only k windows of width h are needed there.
This argument needs no particular choice of the origin on the circle. -/
theorem anchored {k b h : Nat} (pos : 0 < h) (short : b < (k+2)*h)
    (r : Fin (k+1) → Nat) (left : ∀ i, h ≤ r i)
    (right : ∀ i, r i+h ≤ b)
    (gap : ∀ i j, i ≠ j → r i+h ≤ r j ∨ r j+h ≤ r i) : False := by
  let f (i : Fin (k+1)) : Fin k :=
    ⟨(r i-h)/h, by
      rw [Nat.div_lt_iff_lt_mul pos]
      have := right i
      have := left i
      rw [Nat.add_mul, Nat.two_mul] at short
      omega⟩
  apply HallPrefix.deficit k f
  intro i j heq
  have eq : (r i-h)/h = (r j-h)/h := congrArg Fin.val heq
  by_cases ij : i = j
  · exact ij
  have := left i
  have := left j
  rcases gap i j ij with g | g
  · have := apart (x:=r i-h) (y:=r j-h) pos (by omega)
    omega
  · have := apart (x:=r j-h) (y:=r i-h) pos (by omega)
    omega

/-- If every possible anchor implies the smaller guarded rectangle,
the original anchor disjunction gives a refutation. -/
theorem guarded {k : Nat} {A : Type} (anchor : A → Prop)
    (cells : A → Fin (k+1) → Fin k → Prop) (someAnchor : ∃ a, anchor a)
    (cover : ∀ a, anchor a → ∀ i, ∃ j, cells a i j)
    (mutex : ∀ a i r j, cells a i j → cells a r j → i = r) : False := by
  obtain ⟨a,ha⟩ := someAnchor
  exact HallPrefix.rectangle (cells a) (cover a ha) (mutex a)

/-- Cutting a common positive coefficient from a lower bound needs
ceiling division, including a nonzero remainder. -/
theorem divide {d n x : Nat} (pos : d > 0) :
    n ≤ d*x ↔ (n+d-1)/d ≤ x := by
  have cv : (n+d-1)/d < x.succ ↔ (n+d-1)/d ≤ x := Nat.lt_succ_iff
  rw [← cv, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul, Nat.mul_comm x d]
  omega

/-- No reverse implication is needed. A true input sees a first
missing threshold, even if some larger flags are spuriously true. -/
theorem firstGap (p : Nat → Prop) (zero : p 0) (u : Nat) (stop : ¬ p u) :
    ∃ j, j < u ∧ p j ∧ ¬ p (j+1) := by
  induction u with
  | zero => exact False.elim (stop zero)
  | succ u ih =>
    by_cases h : p u
    · exact ⟨u, Nat.lt_succ_self u, h, stop⟩
    obtain ⟨j,hj,hp,hn⟩ := ih h
    exact ⟨j, by omega, hp, hn⟩

/-- Taking rank j forces threshold j+1 at every later input. -/
theorem rankMutex (p : Nat → Nat → Prop) (x : Nat → Prop)
    (carry : ∀ i j, p i j → p (i+1) j)
    (step : ∀ i j, x i → p i j → p (i+1) (j+1))
    {i r j : Nat} (early : i < r) (hit : x i)
    (prev : p i j) (gap : ¬ p r (j+1)) : False := by
  apply gap
  clear gap
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases eq : i = r
    · subst r
      exact step i j hit prev
    exact carry r _ (ih (by omega))

/-- Rank and occurrence give each demand one of d*u slots.
Distinct choices cannot use the same rank, and two occurrences of the
same choice are assigned different tags. -/
theorem slots {d u : Nat} (pos : d > 0)
    (pick rank tag : Fin (u*d+1) → Nat)
    (hr : ∀ i, rank i < u) (ht : ∀ i, tag i < d)
    (unique : ∀ i j, rank i = rank j → pick i = pick j)
    (separate : ∀ i j, pick i = pick j → tag i = tag j → i = j) : False := by
  let f (i : Fin (u*d+1)) : Fin (u*d) :=
    ⟨rank i*d+tag i, by
      have h := Nat.mul_le_mul_right d (hr i)
      rw [Nat.succ_mul] at h
      have := ht i
      omega⟩
  apply HallPrefix.deficit _ f
  intro i j h
  have eq : rank i*d+tag i = rank j*d+tag j := congrArg Fin.val h
  have recover (a : Fin (u*d+1)) : (rank a*d+tag a)/d = rank a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt (ht a), Nat.zero_add]
  have same : rank i = rank j := by rw [← recover i, eq, recover j]
  apply separate i j (unique i j same)
  rw [same] at eq
  omega

/-- k rows, b bins of g leaves per row, h bins per window.
Each guarded contraction emits the same number of steps as an
unguarded one. The final unit of each is used to discharge the anchor. -/
def additions (k b g h : Nat) :=
  k*b*(g+1)+k + (k*(k-1)/2)*b*(2*h-1)*(g+1) +
  (k-1)*b*(h+1) + ((k-1)*(k-2)/2)*b*(h+1) +
  b*(k-1+HallPrefix.additions (k-2)) + 1

example : additions 12 35 12 3 = 286348 := by decide
example : HallPrefix.additions 11 = 4631 := by decide

end NPFormal.WindowHall
