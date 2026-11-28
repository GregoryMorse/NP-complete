import NPFormal.CNFSlices
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.IsolatedModels
open GadgetSubstitution

def flip {n : Nat} (w : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j=i then !(w j) else w j

theorem critical_coordinate {n : Nat} (row : List (Signed (Fin n))) (w : Fin n → Bool)
    (i : Fin n) (l : Signed (Fin n)) (member : l∈row) (trueBefore : l.eval w=true)
    (falseAfter : row.any (fun r => r.eval (flip w i))=false) : l.var=i := by
  by_cases same : l.var=i
  · exact same
  · have unchanged : l.eval (flip w i)=true := by simpa [Signed.eval,flip,same] using trueBefore
    have accepted : row.any (fun r => r.eval (flip w i))=true := List.any_eq_true.mpr ⟨l,member,unchanged⟩
    rw [falseAfter] at accepted
    cases accepted

/-- Every isolated model of an n-variable CNF needs at least n clauses.
No width, normal-form, distinct-clause or distinct-literal premise is used. -/
theorem clause_lower {n : Nat} (rows : Formula (Fin n)) (w : Fin n → Bool)
    (accepted : evaluate .cnf rows w=true)
    (isolated : ∀ i,evaluate .cnf rows (flip w i)=false) : n≤rows.length := by
  classical
  have find (i : Fin n) : ∃ index : Fin rows.length,
      (rows.get index).any (fun l => l.eval (flip w i))=false := by
    have rejected := isolated i
    rw [CNFSlices.evaluate_eq] at rejected
    obtain ⟨row,member,falseRow⟩ := List.all_eq_false.mp rejected
    obtain ⟨index,same⟩ := List.mem_iff_get.mp member
    have isFalse : row.any (fun l => l.eval (flip w i))=false := by
      cases flag : row.any (fun l => l.eval (flip w i)) with
      | false => rfl
      | true => exact False.elim (falseRow flag)
    exact ⟨index,same ▸ isFalse⟩
  let index := fun i => Classical.choose (find i)
  have critical (i : Fin n) : (rows.get (index i)).any (fun l => l.eval (flip w i))=false :=
    Classical.choose_spec (find i)
  have injective (i j : Fin n) (same : index i=index j) : i=j := by
    have valid := List.all_eq_true.mp ((CNFSlices.evaluate_eq rows w) ▸ accepted)
      (rows.get (index i)) (List.get_mem _ _)
    obtain ⟨l,member,trueBefore⟩ := List.any_eq_true.mp valid
    have first := critical_coordinate _ w i l member trueBefore (critical i)
    have later := critical j
    rw [← same] at later
    have second := critical_coordinate _ w j l member trueBefore later
    exact first.symm.trans second
  have distinct : ((List.finRange n).map index).Nodup :=
    (List.nodup_finRange n).map index (fun i j different same => different (injective i j same))
  have bound := distinct.length_le_of_subset (l₂:=List.finRange rows.length) (fun i _ => List.mem_finRange i)
  simpa only [List.length_map,List.length_finRange] using bound

end NPFormal.IsolatedModels
