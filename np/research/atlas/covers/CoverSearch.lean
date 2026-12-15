import NPFormal.PermutationMatrix
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverSearch
open PermutationMatrix

abbrev Adj (n : Nat) := Fin n → Fin n → Bool
variable {n : Nat}

def Fits (r : Adj n) (p : Permutation n) : Prop := ∀ i, r i (p.val i) = true

/-- All rows except one already meet their constraints. -/
def Hole (r : Adj n) (p : Permutation n) (a : Fin n) : Prop :=
  ∀ i, i ≠ a → r i (p.val i) = true

def switch (a b i : Fin n) : Fin n := if i = a then b else if i = b then a else i

theorem twice (a b i : Fin n) : switch a b (switch a b i) = i := by
  by_cases x : i = a
  · subst i
    by_cases h : b = a <;> simp [switch,h]
  by_cases y : i = b
  · subst i
    simp [switch,x]
  simp [switch,x,y]

def exchange (p : Permutation n) (a b : Fin n) : Permutation n :=
  ⟨fun i => p.val (switch a b i), by
    constructor
    · intro i j h
      have same := congrArg (switch a b) (p.property.1 _ _ h)
      simpa only [twice] using same
    · intro y
      obtain ⟨i,rfl⟩ := p.property.2 y
      exact ⟨switch a b i,congrArg p.val (twice _ _ _)⟩⟩

/-- Each visited row holds its own alternating reassignment. The hole
    always carries the column freed by the original root. -/
abbrev Visit (n : Nat) := Fin n × Permutation n
abbrev Rows (n : Nat) := List (Visit n)
def seen (s : Rows n) := s.map Prod.fst

structure Good (r : Adj n) (m : Permutation n) (a : Fin n) (s : Rows n) : Prop where
  unique : (seen s).Nodup
  root : a ∈ seen s
  legal : ∀ t ∈ s, Hole r t.2 t.1
  free : ∀ t ∈ s, t.2.val t.1 = m.val a
  same : ∀ t ∈ s, ∀ j, j ∉ seen s → t.2.val j = m.val j

theorem start (r : Adj n) (m : Permutation n) (a : Fin n) (h : Hole r m a) :
    Good r m a [(a,m)] := by
  constructor <;> simp [seen,h]

def Closed (r : Adj n) (m : Permutation n) (s : Rows n) : Prop :=
  ∀ i ∈ seen s, ∀ j, r i (m.val j) = true → j ∈ seen s

def choices (r : Adj n) (m : Permutation n) (s : Rows n) : List (Visit n × Fin n) :=
  s.flatMap fun t =>
    ((List.finRange n).filter fun j => !((seen s).contains j) && r t.1 (m.val j)).map
      (fun j => (t,j))

theorem choice_iff (r : Adj n) (m : Permutation n) (s : Rows n) (t : Visit n) (j : Fin n) :
    (t,j) ∈ choices r m s ↔ t ∈ s ∧ j ∉ seen s ∧ r t.1 (m.val j) = true := by
  simp [choices,List.mem_flatMap]

theorem closed (r : Adj n) (m : Permutation n) (s : Rows n) (done : choices r m s = []) :
    Closed r m s := by
  intro i hi j edge
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  by_cases hit : j ∈ seen s
  · exact hit
  have bad := (choice_iff r m s t j).mpr ⟨ht,hit,edge⟩
  rw [done] at bad
  contradiction

def push (s : Rows n) (t : Visit n) (j : Fin n) : Rows n :=
  (j,exchange t.2 t.1 j)::s

theorem advance (r : Adj n) (m : Permutation n) (a : Fin n) (s : Rows n)
    (ok : Good r m a s) (t : Visit n) (j : Fin n) (h : (t,j) ∈ choices r m s) :
    Good r m a (push s t j) := by
  obtain ⟨member,fresh,edge⟩ := (choice_iff r m s t j).mp h
  have prev := ok.same _ member j fresh
  have diff : j ≠ t.1 := fun e => fresh (List.mem_map.mpr ⟨t,member,e.symm⟩)
  constructor
  · exact List.nodup_cons.mpr ⟨fresh,ok.unique⟩
  · exact List.mem_cons_of_mem _ ok.root
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · intro i ne
      change i ≠ j at ne
      change r i (t.2.val (switch t.1 j i)) = true
      by_cases it : i = t.1
      · subst i
        simpa [switch,prev] using edge
      · simpa [switch,it,ne] using ok.legal _ member i it
    · exact ok.legal x old
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · change t.2.val (switch t.1 j j) = m.val a
      simpa [switch,diff] using ok.free _ member
    · exact ok.free x old
  · intro x hx i outside
    have old : i ∉ seen s := fun hit => outside (List.mem_cons_of_mem _ hit)
    rcases List.mem_cons.mp hx with rfl|earlier
    · have ij : i ≠ j := fun e => outside (List.mem_cons.mpr (.inl e))
      have it : i ≠ t.1 := fun e => old (List.mem_map.mpr ⟨t,member,e.symm⟩)
      change t.2.val (switch t.1 j i) = m.val i
      simpa [switch,it,ij] using ok.same _ member i old
    · exact ok.same x earlier i old

def grow (r : Adj n) (m : Permutation n) : Nat → Rows n → Rows n
  | 0, s => s
  | k+1, s =>
    match choices r m s with
    | [] => s
    | (t,j)::_ => grow r m k (push s t j)

theorem grow_correct (r : Adj n) (m : Permutation n) (a : Fin n) (k : Nat)
    (s : Rows n) (ok : Good r m a s) (fuel : n < s.length+k) :
    Good r m a (grow r m k s) ∧ Closed r m (grow r m k s) := by
  induction k generalizing s with
  | zero =>
    have cap : (seen s).length ≤ n := by
      simpa using ok.unique.length_le_of_subset
        (show seen s ⊆ List.finRange n from fun i _ => List.mem_finRange i)
    simp [seen] at cap
    omega
  | succ k ih =>
    rw [grow]
    cases eq : choices r m s with
    | nil => exact ⟨ok,closed _ _ _ eq⟩
    | cons h tail =>
      obtain ⟨t,j⟩ := h
      apply ih
      · exact advance _ _ _ _ ok t j (by rw [eq]; exact List.mem_cons_self)
      · simp only [push,List.length_cons]
        omega

def explore (r : Adj n) (m : Permutation n) (a : Fin n) : Rows n :=
  grow r m n [(a,m)]

theorem explore_correct (r : Adj n) (m : Permutation n) (a : Fin n) (h : Hole r m a) :
    Good r m a (explore r m a) ∧ Closed r m (explore r m a) :=
  grow_correct _ _ _ n _ (start r m a h) (by simp)

end NPFormal.CoverSearch
