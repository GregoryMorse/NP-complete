import CoverSearch
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverMatching
open PermutationMatrix CoverSearch
variable {n : Nat}

/-- Every perfect matching must respect an alternating closed set in both
    directions. Otherwise it maps one more row into the same columns. -/
theorem forced (r : Adj n) (m : Permutation n) (a : Fin n) (s : Rows n)
    (ok : Good r m a s) (done : Closed r m s)
    (p : Permutation n) (valid : Fits r p) (x : Fin n) (hit : p.val x = m.val a) :
    x ∈ seen s := by
  by_cases h : x ∈ seen s
  · exact h
  have unique : (x::seen s).Nodup := List.nodup_cons.mpr ⟨h,ok.unique⟩
  have sub : ((x::seen s).map p.val) ⊆ (seen s).map m.val := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp hi with rfl|visit
    · exact List.mem_map.mpr ⟨a,ok.root,hit.symm⟩
    obtain ⟨j,hj⟩ := m.property.2 (p.val i)
    exact List.mem_map.mpr ⟨j,done _ visit j (by rw [hj]; exact valid i),hj⟩
  have inject : ((x::seen s).map p.val).Nodup :=
    unique.map p.val (fun i j ne e => ne (p.property.1 i j e))
  have bound := inject.length_le_of_subset sub
  simp at bound
  omega

def finish (r : Adj n) (m : Permutation n) (a : Fin n) : Option (Permutation n) :=
  ((explore r m a).find? fun t => r t.1 (m.val a)).map Prod.snd

theorem finish_sound (r : Adj n) (m : Permutation n) (a : Fin n) (h : Hole r m a)
    (p : Permutation n) (result : finish r m a = some p) : Fits r p := by
  have ok := (explore_correct r m a h).1
  obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp result
  have member := List.mem_of_find?_eq_some found
  intro i
  by_cases eq : i = t.1
  · subst i
    rw [ok.free t member]
    have yes := List.find?_some found
    exact yes
  exact ok.legal t member _ eq

theorem finish_failure (r : Adj n) (m : Permutation n) (a : Fin n) (h : Hole r m a)
    (failure : finish r m a = none) (p : Permutation n) (valid : Fits r p) : False := by
  obtain ⟨ok,done⟩ := explore_correct r m a h
  obtain ⟨x,hx⟩ := p.property.2 (m.val a)
  have visited := forced _ _ _ _ ok done _ valid x hx
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp visited
  have miss : ((explore r m a).find? fun t => r t.1 (m.val a)) = none :=
    Option.map_eq_none_iff.mp failure
  have neg := List.find?_eq_none.mp miss t mem
  have yes := valid t.1
  rw [hx] at yes
  exact neg yes

def restrictRows (r : Adj n) (xs : List (Fin n)) : Adj n :=
  fun i j => !(xs.contains i) || r i j

theorem restrict_iff (r : Adj n) (xs : List (Fin n)) (p : Permutation n) :
    Fits (restrictRows r xs) p ↔ ∀ i ∈ xs, r i (p.val i) = true := by
  simp [Fits,restrictRows]
  constructor
  · intro h i hi
    exact (h i).resolve_left (fun f => f hi)
  · intro h i
    by_cases hi : i ∈ xs
    · exact .inr (h i hi)
    exact .inl hi

theorem relax (r : Adj n) (xs : List (Fin n)) (a : Fin n) (p : Permutation n)
    (ok : Fits (restrictRows r xs) p) : Hole (restrictRows r (a::xs)) p a := by
  intro i ne
  simpa [restrictRows,ne] using ok i

def assign (r : Adj n) : List (Fin n) → Option (Permutation n)
  | [] => some ⟨id,⟨fun _ _ h => h,fun i => ⟨i,rfl⟩⟩⟩
  | a::xs => (assign r xs).bind fun m => finish (restrictRows r (a::xs)) m a

theorem assign_sound (r : Adj n) (xs : List (Fin n)) (p : Permutation n)
    (h : assign r xs = some p) : Fits (restrictRows r xs) p := by
  induction xs generalizing p with
  | nil => simp [restrict_iff]
  | cons a xs ih =>
    rw [assign] at h
    obtain ⟨m,hm,step⟩ := Option.bind_eq_some_iff.mp h
    exact finish_sound _ _ a (relax _ _ _ m (ih _ hm)) p step

theorem assign_failure (r : Adj n) (xs : List (Fin n)) (failure : assign r xs = none)
    (p : Permutation n) (valid : Fits r p) : False := by
  induction xs with
  | nil => simp [assign] at failure
  | cons a xs ih =>
    rw [assign] at failure
    cases eq : assign r xs with
    | none => exact ih eq
    | some m =>
      rw [eq] at failure
      exact finish_failure _ _ a (relax _ _ _ m (assign_sound _ _ _ eq)) failure p
        ((restrict_iff _ _ _).mpr fun i _ => valid i)

def solve (r : Adj n) := assign r (List.finRange n)

theorem sound (r : Adj n) (p : Permutation n) (ok : solve r = some p) : Fits r p :=
  fun i => (restrict_iff _ _ _).mp (assign_sound r (List.finRange n) p ok) i (List.mem_finRange _)

theorem complete (r : Adj n) : solve r = none ↔ ¬∃ p, Fits r p := by
  constructor
  · rintro failure ⟨p,hp⟩
    exact assign_failure _ _ failure p hp
  · intro no
    cases eq : solve r with
    | none => rfl
    | some p => exact False.elim (no ⟨p,sound r p eq⟩)

end NPFormal.CoverMatching
