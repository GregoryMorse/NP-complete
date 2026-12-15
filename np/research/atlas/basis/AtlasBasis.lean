import NPFormal.GraphSubset.LocalTupleClauses
import NPFormal.Numeric.NumericRoutes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasBasis

variable {α : Type}

/-- The new row either has a witness of redundancy, or replaces every
    weaker retained row. Input order and ties are immaterial. -/
def insert (le : α → α → Bool) (x : α) (ys : List α) : List α :=
  if ys.any (fun y => le y x) then ys else x :: ys.filter (fun y => !le x y)

def basis (le : α → α → Bool) (rows : List α) : List α :=
  rows.foldr (insert le) []

def Separated (le : α → α → Bool) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => le a b ≠ true ∧ le b a ≠ true)

def Justifies (le : α → α → Bool) (xs ys : List α) : Prop :=
  ∀ y ∈ ys, ∃ x ∈ xs, le x y = true

structure OrderLaws (le : α → α → Bool) : Prop where
  refl : ∀ a, le a a = true
  trans : ∀ {a b c}, le a b = true → le b c = true → le a c = true

theorem computed {le : α → α → Bool} (laws : OrderLaws le) (rows : List α) :
    basis le rows ⊆ rows ∧ Justifies le (basis le rows) rows ∧ Separated le (basis le rows) := by
  induction rows with
  | nil => simp [basis, Justifies, Separated]
  | cons x xs ih =>
    obtain ⟨sub, covers, apart⟩ := ih
    change insert le x (basis le xs) ⊆ _ ∧ Justifies le (insert le x (basis le xs)) _ ∧
      Separated le (insert le x (basis le xs))
    unfold insert
    split
    next old =>
      refine ⟨fun _ h => List.mem_cons_of_mem _ (sub h), ?_, apart⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | rest
      · exact List.any_eq_true.mp old
      · exact covers b rest
    next fresh =>
      refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, List.Pairwise.filter _ apart⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | rest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub (List.mem_filter.mp rest).1)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | rest
        · exact ⟨_, List.mem_cons_self, laws.refl _⟩
        obtain ⟨a, ha, rel⟩ := covers b rest
        by_cases hit : le x a = true
        · exact ⟨x, List.mem_cons_self, laws.trans hit rel⟩
        · exact ⟨a, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, by simpa using hit⟩), rel⟩
      · intro b hb
        obtain ⟨mem, weak⟩ := List.mem_filter.mp hb
        exact ⟨by simpa using weak, fun h => fresh (List.any_eq_true.mpr ⟨b,mem,h⟩)⟩

theorem distinct {le : α → α → Bool} {xs : List α} (sep : Separated le xs)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (rel : le a b = true) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
    · rfl
    · exact False.elim ((first _ right).1 rel)
    · exact False.elim ((first _ left).2 rel)
    · exact ih rest left right

/-- A competitor may permute or repeat records and use other representatives
    of the same equivalence classes. Only the two one-row implications matter. -/
theorem match_cost {le : α → α → Bool} (laws : OrderLaws le) (price : α → Nat)
    (xs ys : List α) (sep : Separated le xs)
    (matchable : ∀ x ∈ xs, ∃ y ∈ ys, le x y = true ∧ le y x = true ∧ price x ≤ price y) :
    (xs.map price).sum ≤ (ys.map price).sum := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨b, hb, ab, _, cheap⟩ := matchable a List.mem_cons_self
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sep
    have remain := ih (ys.erase b) tail (by
      intro x hx
      obtain ⟨y, hy, xy, yx, cost⟩ := matchable x (List.mem_cons_of_mem _ hx)
      have ne : y ≠ b := by
        intro same
        subst y
        exact (first _ hx).1 (laws.trans ab yx)
      exact ⟨y, (List.mem_erase_of_ne ne).mpr hy, xy, yx, cost⟩)
    have sums : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
      intro l r e
      induction e with
      | nil => rfl
      | cons _ _ h => simp [h]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ h k => exact h.trans k
    rw [sums ((List.perm_cons_erase hb).map price)]
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add cheap remain

theorem minimum {le : α → α → Bool} (laws : OrderLaws le) (rows other : List α)
    (justified : Justifies le rows other) (complete : Justifies le other rows)
    (price : α → Nat) (cost : ∀ x ∈ rows, ∀ y, le x y = true → le y x = true → price x ≤ price y) :
    ((basis le rows).map price).sum ≤ (other.map price).sum := by
  obtain ⟨sub, covers, sep⟩ := computed laws rows
  apply match_cost laws price _ _ sep
  intro x hx
  obtain ⟨y, hy, yx⟩ := complete x (sub hx)
  obtain ⟨z, hz, zy⟩ := justified y hy
  obtain ⟨a, ha, az⟩ := covers z hz
  have ay := laws.trans az zy
  have same := distinct sep ha hx (laws.trans ay yx)
  subst a
  exact ⟨y, hy, ay, yx, cost x (sub hx) y ay yx⟩

end NPFormal.AtlasBasis
