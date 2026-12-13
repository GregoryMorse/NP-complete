import TerminalDegree
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

def Lower : Prop := ∀ vs es bad, Fits vs es → Decision vs es bad →
  4 ≤ vs.length ∧ 9 ≤ es.length ∧
  ∀ d, Uniform vs es bad d → 11 ≤ es.length ∧ (1 < d → 5 ≤ vs.length)

variable {vs : List Nat} {es : Graph} {bad : Row} {d : Nat}

theorem fresh (h : Fits vs es) :
    ∃ v, Fits (v::vs) es ∧ ∀ r, count (v::vs) es r = 3 * count vs es r := by
  let v := vs.sum + 6
  have bound (i : Nat) (mem : i ∈ vs) : i < v := by
    have le (xs : List Nat) (m : i ∈ xs) : i ≤ xs.sum := by
      induction xs with
      | nil => simp at m
      | cons a xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp m with rfl|e
        · omega
        · have := ih e; omega
    exact Nat.lt_of_le_of_lt (le vs mem) (by unfold v; omega)
  have f : Fits (v::vs) es := by
    refine ⟨List.nodup_cons.mpr ⟨fun m => (Nat.lt_irrefl _ (bound v m)),h.1⟩,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · unfold v; omega
      · exact h.2.1 _ m
    · intro e he
      obtain ⟨ne,a,b⟩ := h.2.2 _ he
      exact ⟨ne,a.imp_right (List.mem_cons_of_mem _),b.imp_right (List.mem_cons_of_mem _)⟩
  have miss (e : Nat × Nat) (m : e ∈ es) : touch v e = false := by
    have ne (i : Nat) (t : i < 6 ∨ i ∈ vs) : v ≠ i := by
      rcases t with t|t
      · unfold v; omega
      · exact Ne.symm (Nat.ne_of_lt (bound _ t))
    obtain ⟨_,x,y⟩ := h.2.2 _ m
    simp [touch,ne _ x,ne _ y]
  have z : degree es v = 0 := List.countP_eq_zero.mpr (by intro e he; simp [miss _ he])
  have same : trim es v = es := List.filter_eq_self.mpr (by intro e he; simp [miss _ he])
  refine ⟨v,f,?_⟩
  intro r
  simpa [same,z] using factor f (List.mem_cons_self (a:=v) (l:=vs)) (by omega) r

theorem sparse_or_dense (vs : List Nat) (es : Graph) :
    (∃ v ∈ vs, degree es v ≤ 2) ∨ Dense vs es := by
  by_cases a : ∃ v ∈ vs, degree es v ≤ 2
  · exact Or.inl a
  exact Or.inr (fun v mem => Nat.lt_of_not_ge (fun small => a ⟨v,mem,small⟩))

theorem Uniform.shrink (u : Uniform vs es bad d) (h : Fits vs es) (v : Nat) (m : v ∈ vs)
    (low : degree es v ≤ 1) : ∃ k, Uniform (vs.erase v) (trim es v) bad k ∧
      d = (3 - degree es v) * k := by
  let k := count (vs.erase v) (trim es v) (opposite bad)
  have diff : opposite bad ≠ bad := (by rintro ⟨a,b,c⟩; revert a b c; decide : ∀ r, opposite r ≠ r) _
  have eq : d = (3 - degree es v)*k := by
    simpa [u.2,diff,k] using factor h m low (opposite bad)
  refine ⟨k,⟨(u.decision.peel h m (by omega) _).mpr diff,?_⟩,eq⟩
  intro r
  apply Nat.mul_left_cancel (show 0 < 3 - degree es v by omega)
  rw [← factor h m low,u.2]
  split <;> simp [eq]

end TernaryColor
