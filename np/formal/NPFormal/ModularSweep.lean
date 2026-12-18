import Std

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ModularSweep

/-- An exact-one row gives a carry-free prefix update. -/
theorem prefix_or (old hit : Bool) (mutex : old = true → hit = false) :
    (old || hit).toNat = old.toNat + hit.toNat := by
  cases old <;> cases hit <;> simp_all

/-- A residue flag need only propagate forward on the actual prefix.
We never assume uniqueness or totality on other states. -/
def Step (a b : Nat → Prop) (p : Nat) : Prop :=
  ∀ r, a r → b (r + p)

/-- The input cut has been rotated by d. The output cut is rotated by
d plus the increment h of this row. This is the local shift argument. -/
theorem shifted {a b a' b' : Nat → Prop} {p d h : Nat}
    (old : Step a b p) (back : ∀ r, a' (r+d) → a r)
    (forth : ∀ r, b r → b' (r+(d+h))) :
    ∀ r, a' (r+d) → b' ((r+d)+(p+h)) := by
  intro r hr
  rw [show r+d+(p+h) = r+p+(d+h) by omega]
  exact forth _ (old r (back r hr))

theorem rotate_surjective (q d s : Nat) (hq : q > 0) :
    ∃ r, (r+d)%q = s%q := by
  have le : d ≤ d*q := by
    simpa using Nat.mul_le_mul_left d hq
  refine ⟨s+d*q-d, ?_⟩
  rw [Nat.sub_add_cancel (by omega), Nat.add_mul_mod_self_right]

/-- Wrap the local step around the residue cycle. The two directions
used here are precisely the outgoing and incoming mux implications. -/
theorem transport (q p d h : Nat) (hq : 0 < q)
    (a b a' b' : Nat → Prop)
    (prior : ∀ r, a (r%q) → b ((r+p)%q))
    (back : ∀ r, a' ((r+d)%q) → a (r%q))
    (forth : ∀ r, b (r%q) → b' ((r+(d+h))%q)) :
    ∀ s, a' (s%q) → b' ((s+(p+h))%q) := by
  intro s hs
  obtain ⟨r, hr⟩ := rotate_surjective q d s hq
  have arrival := prior r (back r (hr.symm ▸ hs))
  have eq : (r+p+(d+h))%q = (s+(p+h))%q := by
    rw [show r+p+(d+h) = r+d+(p+h) by omega]
    rw [Nat.add_mod (r+d), hr, ← Nat.add_mod]
  rw [← eq]
  exact forth _ arrival

/-- A multiple of q incidences makes the last rotation the identity,
so all later cuts retain their original variables. -/
theorem tail (q d x r : Nat) (multiple : q ∣ d) :
    (r + d*x) % q = r % q := by
  obtain ⟨k, rfl⟩ := multiple
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Beginning with residue 0, the row clauses force residue n mod q
after n true prefixes. No assignment can then satisfy the blocked end. -/
theorem blocked (q n : Nat) (flag : Nat → Nat → Prop)
    (start : flag 0 0)
    (trans : ∀ i, i < n → ∀ r, flag i (r%q) → flag (i+1) ((r+1)%q))
    (stop : ¬ flag n (n%q)) : False := by
  have reached : ∀ i, i ≤ n → flag i (i%q) := by
    intro i
    induction i with
    | zero => intro _; simpa using start
    | succ i ih =>
      intro hi
      exact trans i hi i (ih (by omega))
  exact stop (reached n (Nat.le_refl n))

-- All sums use natural arithmetic, including over composite moduli.
def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem distribute {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem transpose {α β : Type} (rs : List α) (es : List β) (f : α → β → Nat) :
    total rs (fun i => total es (f i)) =
    total es (fun x => total rs (fun i => f i x)) := by
  induction rs with
  | nil =>
    induction es with
    | nil => rfl
    | cons x es ih =>
      change 0 = 0 + total es (fun _ => 0)
      rw [Nat.zero_add]
      exact ih
  | cons a rs ih =>
    change total es (f a) + total rs (fun i => total es (f i)) =
      total es (fun x => f a x + total rs (fun i => f i x))
    rw [ih, distribute]

/-- Semantic obstruction, independent of the chosen row and edge order.
An entry is the contribution of the selected literal to a row. -/
theorem impossible {α β : Type} (rs : List α) (es : List β) (q : Nat)
    (f : α → β → Nat) (one : ∀ i, total es (f i) = 1)
    (div : ∀ x, q ∣ total rs (fun i => f i x))
    (bad : ¬ q ∣ rs.length) : False := by
  apply bad
  have left : total rs (fun i => total es (f i)) = rs.length := by
    clear div bad
    induction rs with
    | nil => rfl
    | cons i rs ih =>
      change total es (f i) + total rs (fun j => total es (f j)) = rs.length+1
      rw [one, ih, Nat.add_comm]
  rw [← left, transpose]
  clear one left
  induction es with
  | nil => exact Nat.dvd_zero q
  | cons x es ih => exact Nat.dvd_add (div x) ih

end NPFormal.ModularSweep
