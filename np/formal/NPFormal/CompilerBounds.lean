import NPFormal.FlatCompiler
set_option linter.unusedSimpArgs false

namespace NPFormal.FlatCompiler
open Complexity.SAT

def literals (cs : Complexity.SAT.CNF) : Nat := (cs.map List.length).sum

theorem clause_sizes (start : Nat) (xs : Complexity.SAT.Clause) :
    (∀ c ∈ clause start xs, c.length ≤ 3) ∧
    (clause start xs).length = 1+3*extra xs ∧
    literals (clause start xs) = xs.length+6*extra xs := by
  have claim : ∀ k, ∀ ys : Complexity.SAT.Clause, ys.length = k → ∀ s,
      (∀ c ∈ clause s ys, c.length ≤ 3) ∧
      (clause s ys).length = 1+3*extra ys ∧
      literals (clause s ys) = ys.length+6*extra ys := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro ys hlen s
      match ys with
      | [] => simp [clause,extra,literals]
      | [p] => simp [clause,extra,literals]
      | [p,q] => simp [clause,extra,literals]
      | [p,q,r] => simp [clause,extra,literals]
      | p::q::r::t::tail =>
        have hi := ih _ (by simp only [List.length_cons] at hlen ⊢; omega)
          (positive s::r::t::tail) rfl (s+1)
        rw [clause]
        refine ⟨?_,?_,?_⟩
        · intro row hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | rfl | hr
          · simp
          · simp
          · simp
          · exact hi.1 row hr
        · simp only [List.length_cons,extra] at hi ⊢
          omega
        · simp only [literals,List.map_cons,List.sum_cons,List.length_cons,
            List.length_nil,extra] at hi ⊢
          omega
  exact claim xs.length xs rfl start

theorem formula_sizes (start : Nat) (cs : Complexity.SAT.CNF) :
    (∀ c ∈ formula start cs, c.length ≤ 3) ∧
    (formula start cs).length = cs.length+3*auxiliaries cs ∧
    literals (formula start cs) = literals cs+6*auxiliaries cs := by
  induction cs generalizing start with
  | nil => simp [formula,auxiliaries,literals]
  | cons c cs ih =>
    have hc := clause_sizes start c
    have hr := ih (start+extra c)
    refine ⟨?_,?_,?_⟩
    · intro row hrow
      rcases List.mem_append.mp hrow with hl | ht
      · exact hc.1 row hl
      · exact hr.1 row ht
    · simp only [formula,List.length_append,hc.2.1,hr.2.1,auxiliaries,
        List.map_cons,List.sum_cons,List.length_cons] at *
      omega
    · simp only [formula,literals,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
      simp only [auxiliaries,List.map_cons,List.sum_cons] at *
      omega

theorem clause_below (start : Nat) (xs : Complexity.SAT.Clause)
    (h : ∀ l ∈ xs, l.var < start) : Below (start+extra xs) (clause start xs) := by
  have claim : ∀ k, ∀ ys : Complexity.SAT.Clause, ys.length = k → ∀ s,
      (∀ l ∈ ys, l.var < s) → Below (s+extra ys) (clause s ys) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro ys hlen s hs
      match ys with
      | [] => simp [clause,Below,extra]
      | [p] => simpa [clause,Below,extra] using hs
      | [p,q] => simpa [clause,Below,extra] using hs
      | [p,q,r] => simpa [clause,Below,extra] using hs
      | p::q::r::t::tail =>
        have hp := hs p (by simp)
        have hq := hs q (by simp)
        have ht : ∀ l ∈ positive s::r::t::tail, l.var < s+1 := by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · simp [positive]
          · have old := hs l (by simp [hl])
            omega
        have hi := ih _ (by simp only [List.length_cons] at hlen ⊢; omega)
          (positive s::r::t::tail) rfl (s+1) ht
        have he : s+extra (p::q::r::t::tail) = s+1+extra (positive s::r::t::tail) := by
          simp only [extra,List.length_cons]; omega
        intro row hrow l hl
        simp only [clause,List.mem_cons] at hrow
        rcases hrow with rfl | rfl | rfl | hr
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl | rfl | rfl <;>
            simp only [negative,positive,extra,List.length_cons] <;> omega
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl | rfl <;>
            simp only [negative,positive,extra,List.length_cons] <;> omega
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl | rfl <;>
            simp only [negative,positive,extra,List.length_cons] <;> omega
        · rw [he]
          exact hi row hr l hl
  exact claim xs.length xs rfl start h

theorem formula_below (start : Nat) (cs : Complexity.SAT.CNF) (h : Below start cs) :
    Below (start+auxiliaries cs) (formula start cs) := by
  induction cs generalizing start with
  | nil => simp [formula,Below]
  | cons c cs ih =>
    have hc := clause_below start c (h c (by simp))
    have ht : Below (start+extra c) cs := by
      intro row hr l hl
      have old := h row (by simp [hr]) l hl
      omega
    have hi := ih (start+extra c) ht
    intro row hr l hl
    rcases List.mem_append.mp hr with hm | hm
    · have old := hc row hm l hl
      simp only [auxiliaries,List.map_cons,List.sum_cons]
      omega
    · have old := hi row hm l hl
      simp only [auxiliaries,List.map_cons,List.sum_cons] at *
      omega

theorem auxiliaries_le_literals (cs : Complexity.SAT.CNF) : auxiliaries cs ≤ literals cs := by
  induction cs with
  | nil => simp [auxiliaries,literals]
  | cons c cs ih => simp only [auxiliaries,literals,List.map_cons,List.sum_cons,extra] at *; omega

/-- Full output parameter vector and validity of every fresh variable ID. -/
theorem output_parameters (f : NPFormal.CNF) :
    let cs := PalomarBridge.formula f
    (output f).1 = f.n+auxiliaries cs ∧
    (output f).2.length = cs.length+3*auxiliaries cs ∧
    literals (output f).2 = literals cs+6*auxiliaries cs ∧
    (∀ c ∈ (output f).2, c.length ≤ 3) ∧ Below (output f).1 (output f).2 := by
  dsimp only [output]
  have h := formula_sizes f.n (PalomarBridge.formula f)
  exact ⟨rfl,h.2.1,h.2.2,h.1,formula_below _ _ (input_below f)⟩

end NPFormal.FlatCompiler
