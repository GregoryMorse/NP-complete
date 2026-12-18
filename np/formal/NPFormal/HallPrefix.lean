import Std

set_option autoImplicit false
set_option warningAsError true

/-! Semantics and costs of the dense Hall prefix compiler.
The recognizer supplies rows and explicit exclusions. LRAT checks their IDs. -/
namespace NPFormal.HallPrefix

/-- Removing the last pigeon and moving its image into the vacated
position cannot give an injection of n+1 objects into n holes. -/
theorem deficit (n : Nat) (f : Fin (n+1) → Fin n)
    (injective : ∀ i j, f i = f j → i = j) : False := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    let last : Fin (n+2) := ⟨n+1, by omega⟩
    let up : Fin (n+1) → Fin (n+2) := fun i => ⟨i.val, by omega⟩
    let c := f last
    have away (i : Fin (n+1)) : (f (up i)).val ≠ c.val := by
      intro h
      have e := injective (up i) last (Fin.ext h)
      have := congrArg Fin.val e
      simp only [up,last] at this
      omega
    let g (i : Fin (n+1)) : Fin n :=
      ⟨if (f (up i)).val = n then c.val else (f (up i)).val, by
        have := away i
        split <;> omega⟩
    apply ih g
    intro i j eq
    have vi := away i
    have vj := away j
    have he := congrArg Fin.val eq
    simp only [g] at he
    have same : (f (up i)).val = (f (up j)).val := by split at he <;> split at he <;> omega
    have e := injective (up i) (up j) (Fin.ext same)
    exact Fin.ext (congrArg (@Fin.val (n+2)) e)

theorem rectangle {n : Nat} (x : Fin (n+1) → Fin n → Prop)
    (row : ∀ i, ∃ j, x i j)
    (mutex : ∀ i r j, x i j → x r j → i = r) : False := by
  let f := fun i => Classical.choose (row i)
  have pick (i) : x i (f i) := Classical.choose_spec (row i)
  apply deficit n f
  intro i r h
  exact mutex i r (f r) (h ▸ pick i) (pick r)

/-- A graph edge is forced by distinct selected positions and
forbidden by sharing a colour. No unique colour assumption is needed. -/
theorem projected {n : Nat} {V : Type} (pick : Fin (n+1) → V → Prop)
    (paint : V → Fin n → Prop) (edge : V → V → Prop)
    (choose : ∀ i, ∃ v, pick i v) (colour : ∀ v, ∃ j, paint v j)
    (distinct : ∀ i r v, pick i v → pick r v → i = r)
    (adjacent : ∀ i r v w, i ≠ r → v ≠ w → pick i v → pick r w → edge v w)
    (excluded : ∀ v w j, paint v j → paint w j → ¬edge v w) : False := by
  apply rectangle (n := n) (fun i j => ∃ v, pick i v ∧ paint v j)
  · intro i
    obtain ⟨v,hv⟩ := choose i
    obtain ⟨j,hj⟩ := colour v
    exact ⟨j,v,hv,hj⟩
  · intro i r j hi hr
    obtain ⟨v,hv,hj⟩ := hi
    obtain ⟨w,hw,hk⟩ := hr
    by_cases h : i = r
    · exact h
    by_cases eq : v = w
    · subst w
      exact distinct i r v hv hw
    exact False.elim (excluded v w j hj hk (adjacent i r v w h eq hv hw))

/-- If every slot is already occupied by an earlier selection, these
occupants and one new selection violate the capacity. -/
theorem full {V : Type} {b : Nat} (chosen : V → Prop)
    (bound : ∀ f : Fin (b+1) → V, (∀ i, chosen (f i)) →
      (∀ i j, f i = f j → i = j) → False)
    (a : V) (ha : chosen a) (prev : Fin b → V)
    (used : ∀ i, chosen (prev i)) (older : ∀ i, prev i ≠ a)
    (once : ∀ i j, prev i = prev j → i = j) : False := by
  let f (i : Fin (b+1)) := if h : i.val < b then prev ⟨i.val,h⟩ else a
  apply bound f
  · intro i
    unfold f
    split
    · exact used _
    · exact ha
  · intro i j h
    unfold f at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (@Fin.val b) (once _ _ h))
    · exact False.elim (older _ h)
    · exact False.elim (older _ h.symm)
    · omega

def cell (a b c : Prop) := a ∨ (b ∧ c)
def summary (q a b c : Prop) := (q → a ∨ b) ∧ (q → a ∨ c)

/-- Propagate the two summaries from a prefix to the next prefix. -/
theorem extend (a b c A B Q : Prop) (h : summary Q A B c) :
    summary (Q ∨ cell a b c) (A ∨ a) (B ∨ b) c := by
  unfold cell summary at *
  grind

/-- The two RAT resolvents for excluding the new cell from the old prefix. -/
theorem exclude (a b c A B Q : Prop) (h : summary Q A B c)
    (aa : a → ¬A) (bb : b → ¬B) (ac : c → ¬A) (ca : a → ¬c) :
    cell a b c → ¬Q := by
  unfold cell summary at *
  grind

theorem row_transfer {I : Type} (a c : I → Prop) (b d : Prop)
    (left : (∃ i, a i) ∨ b) (last : (∃ i, c i) ∨ d)
    (h : b → ¬d) : ∃ i, cell (a i) b (c i) := by
  rcases left with ⟨i,hx⟩ | hb
  · exact ⟨i,Or.inl hx⟩
  rcases last with ⟨i,hx⟩ | hd
  · exact ⟨i,Or.inr ⟨hb,hx⟩⟩
  exact False.elim (h hb hd)

/-- n+1 rows by n columns. Start with one final contradiction. Each
new order k adds 4(k-1) initialization lines for its new column and
4(k-1) more for extending the old columns. The contraction charges
k-1 last-column exclusions, k row lines, and k-1 uses of reduce. -/
def reduceCost (k : Nat) : Nat :=
  (k-1) + 2*k + (k-1) + 2*(k-1) + 5*(k-2)

def additions : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => additions (n+1) + 8*(n+1) + (n+1) + (n+2) + (n+1)*reduceCost (n+2)

def fresh : Nat → Nat
  | 0 => 0
  | n+1 => fresh n + 2*n + 2*n*n

theorem exact_steps (k : Nat) :
    3*additions k + 6*k^2 + 2*k = 11*k^3 := by
  induction k with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [show n+1+1 = n+2 from rfl, additions]
      simp only [reduceCost, Nat.add_sub_cancel, Nat.succ_sub_one]
      grind

theorem exact_fresh (k : Nat) : 3*fresh k + 2*k = 2*k^3 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [fresh]
    grind

end NPFormal.HallPrefix
