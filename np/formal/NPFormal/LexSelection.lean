import Std

set_option autoImplicit false
set_option warningAsError true

/-! Row ordering in the signed selection compiler. Keys list the truth values
of the signed block coordinates in significance order. The action on a CNF is
a hypothesis. The parser and certificate emitter are checked independently. -/

namespace NPFormal.LexSelection

abbrev Key := List Nat
def key (a : List Bool) : Key := a.map Bool.toNat

def maj (a b h : Bool) := (a && b) || (a && h) || (b && h)

def gt : List Bool → List Bool → Bool
  | a :: xs, b :: ys => maj a (!b) (gt xs ys)
  | _, _ => false

theorem gt_iff (xs ys : List Bool) (width : xs.length = ys.length) :
    gt xs ys = false ↔ key xs ≤ key ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true rfl (List.le_refl _)
    | cons => simp at width
  | cons a xs ih =>
    cases ys with
    | nil => simp at width
    | cons b ys =>
      have tail := ih ys (Nat.succ.inj width)
      change gt (a :: xs) (b :: ys) = false ↔
        (a.toNat :: key xs) ≤ (b.toNat :: key ys)
      rw [List.cons_le_cons_iff, ← tail]
      cases a <;> cases b <;> cases h : gt xs ys <;> simp [gt, maj, h, Bool.toNat]

/-- The three implications encoded at a bit. Use a true terminal
continuation to cover the last bit with just the first clause. -/
abbrev step (p x y q : Bool) : Prop :=
  p = true → (x = false ∨ y = true) ∧ (x = false ∨ q = true) ∧ (y = true ∨ q = true)

theorem transitive_step (p a b c q s t : Bool)
    (ab : step p a b s) (bc : step q b c t) : step (p && q) a c (s && t) := by
  intro h
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
  specialize ab hp
  specialize bc hq
  cases b <;> simp at ab bc ⊢ <;> grind

theorem selector_step (a b h : Bool) :
    step (!(maj a (!b) h)) a b (!h) ∧ step (maj a (!b) h) b a h := by
  cases a <;> cases b <;> cases h <;> decide

def encoded : Bool → List Bool → List Bool → Prop
  | _, [], [] => True
  | p, a :: xs, b :: ys => ∃ q, step p a b q ∧ encoded q xs ys
  | _, _, _ => False

theorem encoded_iff (p : Bool) (xs ys : List Bool) (width : xs.length = ys.length) :
    encoded p xs ys ↔ (p = true → key xs ≤ key ys) := by
  induction xs generalizing p ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true trivial (fun _ => List.le_refl _)
    | cons => simp at width
  | cons a xs ih =>
    cases ys with
    | nil => simp at width
    | cons b ys =>
      change encoded p (a :: xs) (b :: ys) ↔
        (p = true → (a.toNat :: key xs) ≤ (b.toNat :: key ys))
      simp only [encoded, ih _ ys (Nat.succ.inj width), List.cons_le_cons_iff, Bool.exists_bool]
      cases p <;> cases a <;> cases b <;> simp [step, Bool.toNat]

/-- One complete pass of the min-extraction network. The head competes
against each later position in turn, placing the larger key at that position. -/
def sweep : Key → List Key → Key × List Key
  | x, [] => (x, [])
  | x, y :: ys =>
    if x ≤ y then
      let z := sweep x ys
      (z.1, y :: z.2)
    else
      let z := sweep y ys
      (z.1, x :: z.2)

theorem sweep_perm (x : Key) (xs : List Key) :
    ((sweep x xs).1 :: (sweep x xs).2).Perm (x :: xs) := by
  induction xs generalizing x with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [sweep]
    split
    · exact (List.Perm.swap _ _ _).trans (((ih x).cons y).trans (List.Perm.swap _ _ _))
    · exact (List.Perm.swap _ _ _).trans ((ih y).cons x)

theorem sweep_le (x : Key) (xs : List Key) :
    ∀ z ∈ x :: xs, (sweep x xs).1 ≤ z := by
  induction xs generalizing x with
  | nil => simp [sweep]
  | cons y ys ih =>
    simp only [sweep]
    split
    · rename_i h
      have lo := ih x x (by simp)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact lo
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.le_trans lo h
      · exact ih x z (List.mem_cons_of_mem _ hz)
    · rename_i h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.le_trans (ih y y (by simp)) ((List.le_total _ _).resolve_left h)
      · exact ih y z hz

/-- At most one pass per row. -/
def selectRows : Nat → List Key → List Key
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, x :: xs => (sweep x xs).1 :: selectRows n (sweep x xs).2

theorem canonical (n : Nat) (xs : List Key) (enough : xs.length ≤ n) :
    (selectRows n xs).Perm xs ∧ (selectRows n xs).Pairwise (· ≤ ·) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨List.Perm.refl _, .nil⟩
    | cons => simp at enough
  | succ n ih =>
    cases xs with
    | nil => exact ⟨List.Perm.refl _, .nil⟩
    | cons x xs =>
      have p := sweep_perm x xs
      have len := Nat.succ.inj p.length_eq
      have bound : (sweep x xs).2.length ≤ n := by
        rw [len]
        exact Nat.le_of_succ_le_succ enough
      obtain ⟨perm, sorted⟩ := ih _ bound
      refine ⟨(perm.cons _).trans p, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
      intro z hz
      exact sweep_le x xs z (p.mem_iff.mp (List.mem_cons_of_mem _ (perm.mem_iff.mp hz)))

theorem unique (xs ys : List Key) (p : ys.Perm xs) (ordered : ys.Pairwise (· ≤ ·)) :
    selectRows xs.length xs = ys := by
  obtain ⟨perm, sorted⟩ := canonical xs.length xs (Nat.le_refl _)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => List.le_antisymm)
    sorted ordered (perm.trans p.symm)

theorem satisfiable (F : List Key → Prop)
    (symmetry : ∀ x y, List.Perm x y → F x → F y) :
    (∃ x, F x) ↔ ∃ y, F y ∧ y.Pairwise (· ≤ ·) := by
  constructor
  · rintro ⟨x, sat⟩
    obtain ⟨p, sorted⟩ := canonical x.length x (Nat.le_refl _)
    exact ⟨_, symmetry _ _ p.symm sat, sorted⟩
  · rintro ⟨y, sat, _⟩
    exact ⟨y, sat⟩

/-- Only adjacent comparisons survive the final proof deletion. -/
def adjacent : List Key → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x ≤ y ∧ adjacent (y :: ys)

theorem adjacent_iff (xs : List Key) : adjacent xs ↔ xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact iff_of_true trivial .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjacent]
    | cons y ys =>
      rw [adjacent, List.pairwise_cons, ih]
      constructor
      · rintro ⟨le, tail⟩
        refine ⟨?_, tail⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le
        · exact List.le_trans le ((List.pairwise_cons.mp tail).1 z hz)
      · rintro ⟨le, tail⟩
        exact ⟨le y (by simp), tail⟩

/-- A pass with j+1 remaining rows uses j comparators. -/
def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

theorem twice_triangular (n : Nat) : 2 * triangular n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangular, Nat.mul_add, ih, Nat.succ_mul n (n+1+1), Nat.mul_succ n (n+1)]
    omega

/-- At width n+2 blocks the backward pass uses n output compositions
and n-1 links to earlier minima, then recurses on the suffix. -/
def links : Nat → Nat
  | 0 => 0
  | n+1 => links n + (n+1) + n

theorem links_square (n : Nat) : links n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [links, ih, Nat.succ_mul, Nat.mul_succ]
    omega

end NPFormal.LexSelection
