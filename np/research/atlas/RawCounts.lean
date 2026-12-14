import NPFormal.ColorObstruction

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RawCounts

/-- Pair the elements of any duplicate-free list closed under a free involution. -/
theorem paired {α : Type} (f : α → α) (inv : ∀ a, f (f a) = a)
    (xs : List α) (unique : xs.Nodup) (closed : ∀ x ∈ xs, f x ∈ xs)
    (free : ∀ x ∈ xs, f x ≠ x) : xs.length % 2 = 0 := by
  classical
  cases xs with
  | nil => rfl
  | cons a xs =>
    have no := (List.nodup_cons.mp unique).1
    have ne := free a (by simp)
    have mem : f a ∈ xs := (List.mem_cons.mp (closed a (by simp))).resolve_left ne
    have sub : ∀ x ∈ xs.erase (f a), x ∈ a :: xs :=
      fun x h => List.mem_cons_of_mem _ (List.mem_of_mem_erase h)
    have next : ∀ x ∈ xs.erase (f a), f x ∈ xs.erase (f a) := by
      intro x hx
      have nx : x ≠ a := fun e => no (e ▸ List.mem_of_mem_erase hx)
      have nf : f x ≠ f a := by
        intro e
        have h := congrArg f e
        simp only [inv] at h
        exact nx h
      have na : f x ≠ a := by
        intro e
        have h : x = f a := (inv x).symm.trans (congrArg f e)
        exact (List.nodup_cons.mp unique).2.not_mem_erase (h ▸ hx)
      exact (List.mem_erase_of_ne nf).mpr ((List.mem_cons.mp (closed _ (sub x hx))).resolve_left na)
    have ih := paired f inv _ ((List.nodup_cons.mp unique).2.erase _) next
      (fun x hx => free x (sub x hx))
    have len := (List.perm_cons_erase mem).length_eq
    simp only [List.length_cons] at len ⊢
    omega
termination_by xs.length
decreasing_by
  classical
  subst_vars
  have len := (List.perm_cons_erase mem).length_eq
  simp only [List.length_cons] at len ⊢
  omega

abbrev Lit (V : Type) := V × Bool

def read {V : Type} (x : V → Bool) (a : Lit V) := x a.1 == a.2

def accepts {V : Type} (rows : List (Lit V × Lit V × Lit V)) (x : V → Bool) : Prop :=
  ∀ r ∈ rows, ¬(read x r.1 = read x r.2.1 ∧ read x r.1 = read x r.2.2)

theorem nae_even {V : Type} (v : V) (rows : List (Lit V × Lit V × Lit V))
    (xs : List (V → Bool)) (unique : xs.Nodup) (spec : ∀ x, x ∈ xs ↔ accepts rows x) :
    xs.length % 2 = 0 := by
  let f (x : V → Bool) := fun j => !x j
  have inv : ∀ x, f (f x) = x := by intro x; funext j; simp [f]
  apply paired f inv xs unique
  · intro x hx
    have flip (a : Lit V) : read (f x) a = !read x a := by
      unfold read f
      cases x a.1 <;> cases a.2 <;> decide
    apply (spec _).mpr
    intro r hr
    simp only [flip]
    exact fun h => (spec x).mp hx r hr ⟨Bool.not_inj h.1, Bool.not_inj h.2⟩
  · intro x _ h
    have bad : (!x v) = x v := congrFun h v
    cases hv : x v <;> simp [hv] at bad

/-- Reverse a finite palette. At most one color is fixed. With any edge
    the proper colorings therefore form pairs, including for odd palettes. -/
def mirror {k : Nat} (c : Fin k) : Fin k := ⟨k-1-c.val, by omega⟩

theorem mirror_inv {k : Nat} (c : Fin k) : mirror (mirror c) = c := by
  apply Fin.ext
  simp only [mirror]
  omega

theorem edge_even {V : Type} {k : Nat} (edges : List (V × V))
    (e : V × V) (he : e ∈ edges) (xs : List (V → Fin k)) (unique : xs.Nodup)
    (spec : ∀ x, x ∈ xs ↔ ∀ a ∈ edges, x a.1 ≠ x a.2) : xs.length % 2 = 0 := by
  let f (x : V → Fin k) := fun v => mirror (x v)
  have inv : ∀ x, f (f x) = x := fun x => funext fun _ => mirror_inv _
  apply paired f inv xs unique
  · intro x hx
    apply (spec _).mpr
    intro a ha same
    have h := congrArg mirror same
    apply (spec _).mp hx a ha
    simpa only [f,mirror_inv] using h
  · intro x hx same
    apply (spec _).mp hx e he
    have left := congrArg Fin.val (congrFun same e.1)
    have right := congrArg Fin.val (congrFun same e.2)
    simp only [f,mirror] at left right
    apply Fin.ext
    omega

theorem odd_readout (models k n : Nat) (edgeless : k^n = 1+2*models) :
    (k^n-1)/2 = models := by omega

theorem phase_test (models : Nat) : 2*(1+2*models) = 2 ↔ models = 0 := by omega

end NPFormal.RawCounts
