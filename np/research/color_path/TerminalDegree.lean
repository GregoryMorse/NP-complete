import TerminalDelete
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

variable {vs : List Nat} {es : Graph} {bad : Row}
def Dense (vs : List Nat) (es : Graph) := ∀ v ∈ vs, 3 ≤ degree es v

theorem full_port (ok : Decision vs es bad) (v : Nat) (r : Row)
    (diff : r ≠ bad) (away : ∀ i, i ≠ v → base r i = base bad i) :
    0 < degree es v := by
  obtain ⟨f,free,good⟩ := (exists_color _ _ _).mp ((ok r).mpr diff)
  apply Classical.byContradiction
  intro small
  have zero := List.countP_eq_zero.mp (Nat.eq_zero_of_not_pos small : es.countP (touch v)=0)
  apply (ok bad).mp _ rfl
  apply (exists_color _ _ _).mpr
  refine ⟨put f v (base bad v),?_,?_⟩
  · intro i hi
    by_cases e : i=v
    · simp [put,e]
    · simp [put,e,free i hi,away i e]
  · intro e he
    have ne := zero _ he
    simp [touch] at ne
    simpa [put,Ne.symm ne.1,Ne.symm ne.2] using good _ he

def opposite (r : Row) : Row := (!r.1,!r.2.1,!r.2.2)
def invert (c : Color) : Color := if c=0 then 1 else if c=1 then 0 else 2

theorem pinned (h : Fits vs es) (ok : Decision vs es bad) :
    0 < degree es 0 + degree es 1 := by
  have diff : opposite bad ≠ bad := (by rintro ⟨a,b,c⟩; revert a b c; decide : ∀ r, opposite r ≠ r) _
  obtain ⟨f,free,good⟩ := (exists_color _ _ _).mp ((ok _).mpr diff)
  apply Classical.byContradiction
  intro small
  have missing (e : Nat × Nat) (he : e ∈ es) : e.1 ≥ 2 ∧ e.2 ≥ 2 := by
    have miss (i : Nat) (a : i ≤ 1) : i ≠ e.1 ∧ i ≠ e.2 := by
      have z : degree es i=0 := by
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
      have m := List.countP_eq_zero.mp z _ he
      simpa [touch] using m
    have := miss 0 (by decide)
    have := miss 1 (by decide)
    omega
  apply (ok bad).mp _ rfl
  apply (exists_color _ _ _).mpr
  let g : Word := fun i => if i ∈ vs then invert (f i) else base bad i
  have value (i : Nat) (ge : 2 ≤ i) (fit : i < 6 ∨ i ∈ vs) : g i = invert (f i) := by
    by_cases m : i ∈ vs
    · simp [g,m]
    have hi := fit.resolve_right m
    have law (r : Row) : base r i = invert (base (opposite r) i) := by
      rcases (show i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl <;>
        rcases r with ⟨a,b,c⟩ <;> revert a b c <;> decide
    simp [g,m,free i m,law bad]
  refine ⟨g,by intro i hi; simp [g,hi],?_⟩
  intro e he
  have points := (h.2.2 e he).2
  rw [value _ (missing _ he).1 points.1,value _ (missing _ he).2 points.2]
  exact (by decide : ∀ c d, c ≠ d → invert c ≠ invert d) _ _ (good e he)

theorem port_bound (h : Fits vs es) (ok : Decision vs es bad) :
    4 ≤ degree es 0 + degree es 1 + degree es 3 + degree es 4 + degree es 5 := by
  have a := full_port ok 3 (!bad.1,bad.2) ((by rintro ⟨a,b,c⟩; revert a b c; decide : ∀ r : Row, (!r.1,r.2) ≠ r) _) (by
    intro i ne; match i with
    | 3 => contradiction
    | 0|1|2|4|5|_+6 => rfl)
  have b := full_port ok 4 (bad.1,!bad.2.1,bad.2.2)
    ((by rintro ⟨a,b,c⟩; revert a b c; decide : ∀ r : Row, (r.1,!r.2.1,r.2.2) ≠ r) _) (by
    intro i ne; match i with
    | 4 => contradiction
    | 0|1|2|3|5|_+6 => rfl)
  have c := full_port ok 5 (bad.1,bad.2.1,!bad.2.2)
    ((by rintro ⟨a,b,c⟩; revert a b c; decide : ∀ r : Row, (r.1,r.2.1,!r.2.2) ≠ r) _) (by
    intro i ne; match i with
    | 5 => contradiction
    | 0|1|2|3|4|_+6 => rfl)
  have := pinned h ok
  omega

theorem mass_step (vs : List Nat) (es : Graph) (e : Nat × Nat) :
    (vs.map (degree (e::es))).sum = (vs.map (degree es)).sum +
      vs.countP (fun i => touch i e) := by
  induction vs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.countP_cons]
    simp only [degree,List.countP_cons]
    omega

theorem touch_bound (nd : vs.Nodup) (e : Nat × Nat) :
    vs.countP (fun i => touch i e) ≤ 2 := by
  have one (i : Nat) (xs : List Nat) (d : xs.Nodup) : xs.countP (fun j => j == i) ≤ 1 := by
    induction xs with
    | nil => simp
    | cons a ts ih =>
      obtain ⟨out,n⟩ := List.nodup_cons.mp d
      by_cases eq : a = i
      · subst i
        have z : ts.countP (fun j => j == a) = 0 := List.countP_eq_zero.mpr (by
          intro j hj same
          exact out ((eq_of_beq same) ▸ hj))
        simp [List.countP_cons,z]
      · simpa [List.countP_cons,eq] using ih n
  have sub : vs.countP (fun i => touch i e) ≤
      vs.countP (fun i => i == e.1) + vs.countP (fun i => i == e.2) := by
    clear nd
    induction vs with
    | nil => simp
    | cons a xs ih =>
      simp only [touch,List.countP_cons] at *
      simp only [Bool.or_eq_true]; split <;> split <;> split <;> first | omega | grind
  have := one e.1 vs nd
  have := one e.2 vs nd
  omega

theorem degree_bound (vs : List Nat) (nd : vs.Nodup) (es : Graph) :
    (vs.map (degree es)).sum ≤ 2*es.length := by
  induction es with
  | nil => clear nd; induction vs <;> simp_all [degree]
  | cons e es ih =>
    rw [mass_step,List.length_cons]
    have := touch_bound nd e
    omega

theorem dense_cost (h : Fits vs es) (ok : Decision vs es bad) (large : Dense vs es) :
    3*vs.length + 4 ≤ 2*es.length := by
  have nd : (0::1::3::4::5::vs).Nodup := by
    have absent (i : Nat) (lt : i < 6) : i ∉ vs := fun m => (Nat.not_le.mpr lt) (h.2.1 _ m)
    simp [h.1,absent 0 (by decide),absent 1 (by decide),absent 3 (by decide),
      absent 4 (by decide),absent 5 (by decide)]
  have sum := degree_bound _ nd es
  simp only [List.map_cons,List.sum_cons] at sum
  have lower (xs : List Nat) (d : Dense xs es) : 3*xs.length ≤ (xs.map (degree es)).sum := by
    induction xs with
    | nil => simp
    | cons a ts ih =>
      have := d a (by simp)
      have := ih (fun i hi => d i (by simp [hi]))
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := lower vs large
  have := port_bound h ok
  omega

end TernaryColor
