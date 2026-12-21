import NPFormal.SharedRanks

set_option autoImplicit false
set_option warningAsError true

/-! Compile cliques, case splits and sums to one rank obstruction.
A slot assignment may depend on the complete selection. -/
namespace NPFormal.BranchSlots

abbrev Domain := Nat → Prop
abbrev Edge := Nat → Nat → Prop

inductive Plan (edge : Edge) : Domain → Nat → Prop where
  | leaf {s h} (g : Nat → Nat)
      (bound : ∀ i, s i → g i < h)
      (cliques : ∀ i j, s i → s j → i ≠ j → g i = g j → edge i j) :
      Plan edge s h
  | branch {s h} (v : Nat)
      (yes : Plan edge (fun i => s i ∧ i ≠ v ∧ ¬ edge v i) h)
      (no : Plan edge (fun i => s i ∧ i ≠ v) (h+1)) :
      Plan edge s (h+1)
  | plus {s t a b} (left : Plan edge s a) (right : Plan edge t b) :
      Plan edge (fun i => s i ∨ t i) (a+b)

def Routed (s take : Domain) (h : Nat) (g : Nat → Nat) : Prop :=
  (∀ i, s i → take i → g i < h) ∧
  (∀ i j, s i → s j → take i → take j → g i = g j → i = j)

/-- In the positive child the pivot reserves the last slot. In the
negative child all slots are available. No alignment assumption is
needed across children. -/
theorem realize {edge : Edge} {s : Domain} {h : Nat} (plan : Plan edge s h)
    (take : Domain) (independent : ∀ i j, edge i j → take i → take j → False) :
    ∃ g, Routed s take h g := by
  classical
  induction plan with
  | leaf g bound cliques =>
    refine ⟨g, fun i hi _ => bound i hi, ?_⟩
    intro i j hi hj ti tj eq
    exact Classical.byContradiction fun ne => independent i j (cliques i j hi hj ne eq) ti tj
  | @branch s h v _ _ yes no =>
    by_cases active : take v
    · obtain ⟨g, bound, mutex⟩ := yes
      have inside (i : Nat) (hi : s i) (ti : take i) (ne : i ≠ v) :
          s i ∧ i ≠ v ∧ ¬ edge v i :=
        ⟨hi,ne,fun e => independent v i e active ti⟩
      refine ⟨fun i => if i = v then h else g i, ?_, ?_⟩
      · intro i hi ti
        change (if i = v then h else g i) < h+1
        split
        · omega
        · exact Nat.lt_succ_of_lt (bound i (inside i hi ti (by assumption)) ti)
      · intro i j hi hj ti tj eq
        by_cases iv : i = v <;> by_cases jv : j = v
        · exact iv.trans jv.symm
        · simp only [ite_eq_left iv, ite_eq_right jv] at eq
          have := bound j (inside j hj tj jv) tj
          omega
        · simp only [ite_eq_right iv, ite_eq_left jv] at eq
          have := bound i (inside i hi ti iv) ti
          omega
        · simp only [ite_eq_right iv, ite_eq_right jv] at eq
          exact mutex i j (inside i hi ti iv) (inside j hj tj jv) ti tj eq
    · obtain ⟨g, bound, mutex⟩ := no
      have ne (i : Nat) (ti : take i) : i ≠ v := fun eq => active (eq ▸ ti)
      exact ⟨g, fun i hi ti => bound i ⟨hi,ne i ti⟩ ti,
        fun i j hi hj ti tj => mutex i j ⟨hi,ne i ti⟩ ⟨hj,ne j tj⟩ ti tj⟩
  | @plus s t a b _ _ left right =>
    obtain ⟨l, lb, lm⟩ := left
    obtain ⟨r, rb, rm⟩ := right
    refine ⟨fun i => if s i then l i else a + r i, ?_, ?_⟩
    · intro i hi ti
      change (if s i then l i else a + r i) < a + b
      split
      · have := lb i (by assumption) ti
        omega
      · have := rb i (hi.resolve_left (by assumption)) ti
        omega
    · intro i j hi hj ti tj eq
      by_cases si : s i <;> by_cases sj : s j
      · simp only [ite_eq_left si, ite_eq_left sj] at eq
        exact lm i j si sj ti tj eq
      · simp only [ite_eq_left si, ite_eq_right sj] at eq
        have := lb i si ti
        omega
      · simp only [ite_eq_right si, ite_eq_left sj] at eq
        have := lb j sj tj
        omega
      · simp only [ite_eq_right si, ite_eq_right sj] at eq
        exact rm i j (hi.resolve_left si) (hj.resolve_left sj) ti tj (by omega)

/-- Choose the routing once, before taking any rank witnesses. -/
theorem obstruction {edge : Edge} {n k h : Nat}
    (plan : Plan edge (fun i => i < n) (h+1))
    (state : Nat → Nat → Prop) (take : Domain)
    (independent : ∀ i j, edge i j → take i → take j → False)
    (start : ∀ t, ¬ state 0 (t+1))
    (back : ∀ i t, i < n → state (i+1) (t+1) →
      state i (t+1) ∨ (take i ∧ state i t))
    (mutex : ∀ i r s, i < n → state (i+1) (r+1) → state (i+1) (s+1) → r = s)
    (goal : state n k) (small : h+1 < k) : False := by
  classical
  obtain ⟨g, bound, inject⟩ := realize plan take independent
  let f (i : Nat) : Fin (h+1) :=
    if e : i < n ∧ take i then ⟨g i, bound i e.1 e.2⟩ else 0
  apply PrefixRanks.obstruction state take f start back mutex _ goal small
  intro i j hi hj ti tj eq
  have same := congrArg Fin.val eq
  simp only [f, dite_eq_left (And.intro hi ti), dite_eq_left (And.intro hj tj)] at same
  exact inject i j hi hj ti tj same

/-- Conditional occupants of one slot inherit both child exclusions,
even if the candidates for that slot differ between children. -/
theorem conditionalMutex {V : Type} (pivot : Prop) (a b : V → Prop)
    (yes : ∀ i j, a i → a j → i = j)
    (no : ∀ i j, b i → b j → i = j)
    (i j : V) (left : (pivot ∧ a i) ∨ (¬pivot ∧ b i))
    (right : (pivot ∧ a j) ∨ (¬pivot ∧ b j)) : i = j := by
  rcases left with ⟨p,u⟩ | ⟨p,u⟩ <;> rcases right with ⟨q,v⟩ | ⟨q,v⟩
  · exact yes i j u v
  · exact False.elim (q p)
  · exact False.elim (p q)
  · exact no i j u v

/-- Schedule after the join. The number of root roles, live writers
and join clauses are supplied by the checked native trace schedule. -/
def additions (n k h roles writes joins : Nat) : Nat :=
  let p := h+1
  joins + writes + p*roles + h*(h*p/2) + (h*p+p+h) +
    2*k*(n-k+1) + 2*p + HallPrefix.additions h

theorem staticSchedule (n k h : Nat) :
    additions n k h n ((h+1)*(n-k+1)) 0 = SharedRanks.additions n k h := by
  simp only [additions, SharedRanks.additions, Nat.zero_add]

set_option maxRecDepth 4096
example : additions 256 64 63 658 33904 103666 = 1244540 := by decide +kernel
example : additions 256 55 54 950 43507 201886 = 974742 := by decide +kernel

end NPFormal.BranchSlots
