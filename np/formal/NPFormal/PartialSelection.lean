import NPFormal.LexSelection

set_option autoImplicit false
set_option warningAsError true

/-! Partial selection of interchangeable blocks. The key can forget an
arbitrary part of each block. The permutation still moves complete rows. -/
namespace NPFormal.LexSelection

/-- Each of the first p keys is a minimum of its suffix. -/
def minima : Nat → List Key → Prop
  | 0, _ | _, [] => True
  | p+1, x :: xs => (∀ y ∈ xs, x ≤ y) ∧ minima p xs

/-- Retain adjacent links up to the last selected key, then a star from
that key to the remaining rows. No comparisons within the tail. -/
def retained : Nat → List Key → Prop
  | 0, _ | _, [] | _, [_] => True
  | 1, x :: y :: ys => ∀ z ∈ y :: ys, x ≤ z
  | p+2, x :: y :: ys => x ≤ y ∧ retained (p+1) (y :: ys)

theorem retained_iff (p : Nat) (xs : List Key) : retained p xs ↔ minima p xs := by
  induction p generalizing xs with
  | zero => simp [retained, minima]
  | succ p ih =>
    match xs with
    | [] => simp [retained, minima]
    | [x] => cases p <;> simp [retained, minima]
    | x :: y :: ys =>
      cases p with
      | zero => simp [retained, minima]
      | succ p =>
        rw [retained, ih]
        change _ ↔ (∀ z ∈ y :: ys, x ≤ z) ∧ minima (p+1) (y :: ys)
        constructor
        · rintro ⟨le, tail⟩
          refine ⟨?_, tail⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le
          · rw [minima] at tail
            exact List.le_trans le (tail.1 z hz)
        · rintro ⟨le, tail⟩
          exact ⟨le y (by simp), tail⟩

theorem partial_selection (p : Nat) (xs : List Key) :
    (selectRows p xs).Perm xs ∧ retained p (selectRows p xs) := by
  rw [retained_iff]
  induction p generalizing xs with
  | zero => exact ⟨List.Perm.refl _, trivial⟩
  | succ p ih =>
    cases xs with
    | nil => exact ⟨List.Perm.refl _, trivial⟩
    | cons x xs =>
      have s := sweep_perm x xs
      obtain ⟨perm, tail⟩ := ih (sweep x xs).2
      refine ⟨(perm.cons _).trans s, ?_⟩
      rw [selectRows, minima]
      refine ⟨?_, tail⟩
      intro z hz
      exact sweep_le x xs z (s.mem_iff.mp (List.mem_cons_of_mem _ (perm.mem_iff.mp hz)))

/-- Permutations of keys lift to permutations of the full payload even
when keys coincide. No injectivity or uniqueness hypothesis. -/
theorem lift_keys {α : Type} (f : α → Key) {u v : List Key} (h : u.Perm v)
    (xs : List α) (e : xs.map f = u) : ∃ ys, xs.Perm ys ∧ ys.map f = v := by
  induction h generalizing xs with
  | nil => exact ⟨xs, List.Perm.refl _, e⟩
  | cons x _ ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨ha, he⟩ := List.cons.inj e
      obtain ⟨ys, hp, hm⟩ := ih xs he
      exact ⟨a :: ys, hp.cons a, by simp only [List.map_cons, ha, hm]⟩
  | swap x y l =>
    match xs with
    | [] | [_] => simp at e
    | a :: b :: xs =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact ⟨b :: a :: xs, .swap _ _ _, by simp only [List.map_cons, e.1, e.2.1, e.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ys, h₁, e₁⟩ := ih₁ xs e
    obtain ⟨zs, h₂, e₂⟩ := ih₂ ys e₁
    exact ⟨zs, h₁.trans h₂, e₂⟩

theorem partial_sat {α : Type} (p : Nat) (f : α → Key) (F : List α → Prop)
    (symmetry : ∀ x y, List.Perm x y → F x → F y) :
    (∃ x, F x) ↔ ∃ y, F y ∧ retained p (y.map f) := by
  constructor
  · rintro ⟨xs, sat⟩
    obtain ⟨perm, ordered⟩ := partial_selection p (xs.map f)
    obtain ⟨ys, h, e⟩ := lift_keys f perm.symm xs rfl
    exact ⟨ys, symmetry _ _ h sat, e.symm ▸ ordered⟩
  · rintro ⟨ys, sat, _⟩
    exact ⟨ys, sat⟩

def exchanges : Nat → Nat → Nat
  | 0, _ => 0
  | p+1, k => k-1 + exchanges p (k-1)

theorem exchange_count (p k : Nat) (bound : p ≤ k) :
    2 * exchanges p k + p * (p+1) = 2 * (p*k) := by
  induction p generalizing k with
  | zero => simp [exchanges]
  | succ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h := ih k (Nat.le_of_succ_le_succ bound)
      rw [exchanges, Nat.succ_sub_one, Nat.mul_add, Nat.succ_mul p (p+1+1),
        Nat.mul_succ p (p+1), Nat.succ_mul p (k+1), Nat.mul_succ p k]
      omega

end NPFormal.LexSelection
