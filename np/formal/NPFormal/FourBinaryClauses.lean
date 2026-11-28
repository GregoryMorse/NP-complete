import NPFormal.FourSetCuts
import NPFormal.CNFComponentBounds
import NPFormal.ClauseSignatures
namespace NPFormal.FourBinaryClauses
open GadgetSubstitution CountCubes CNFCubes SupportCompression

theorem has_variable {n : Nat} (rows : Formula (Fin n)) (nonempty : rows≠[])
    (binary : ∀ row ∈ rows, row.length=2) : ∃ i, occurs rows i=true := by
  cases rows with
  | nil => exact (nonempty rfl).elim
  | cons row rows =>
    cases row with
    | nil => have h:=binary [] (by simp); simp at h
    | cons l row => exact ⟨l.var,all_used ((l::row)::rows) (l::row) (by simp) l (by simp)⟩

theorem proper_split_impossible
    (lower : CNFComponentBounds.ClauseLower 31 4 3)
    (n q : Nat) (qp : 0<q) (left right : Formula (Fin n))
    (ln : left≠[]) (rn : right≠[]) (lf : left.length<4) (rf : right.length<4)
    (lb : ∀ row ∈ left, row.length=2) (rb : ∀ row ∈ right, row.length=2)
    (disjoint : FiniteRegions.card (List.finRange n) (fun i => occurs left i && occurs right i)=0)
    (models : count (evaluate .cnf (left++right))=31*q) : False := by
  let p := occurs left
  obtain ⟨i,hi⟩ := has_variable left ln lb
  obtain ⟨j,hj⟩ := has_variable right rn rb
  have lp : 0<size p := CNFDisjoint.selected_positive p i hi
  have usedRight : ∀ row ∈ right, ∀ l ∈ row, (!p l.var)=true := by
    intro row hr l hl
    have empty := FiniteRegions.zero_at (List.finRange n) (fun i => occurs left i && occurs right i)
      disjoint l.var (List.mem_finRange _)
    have member := all_used right row hr l hl
    have no : p l.var=false := by simpa only [member,Bool.and_true] using empty
    simp [no]
  have rp : 0<size (fun i => !p i) := by
    apply CNFDisjoint.selected_positive _ j
    have empty := FiniteRegions.zero_at (List.finRange n) (fun i => occurs left i && occurs right i)
      disjoint j (List.mem_finRange _)
    have no : p j=false := by simpa only [hj,Bool.and_true] using empty
    simp [no]
  exact CNFComponentBounds.split_impossible CNFComponentBounds.thirtyOne 4 3 lower n q qp p lp rp left right
    (all_used left) usedRight (fun row hr => by rw [lb row hr]; decide)
    (fun row hr => by rw [rb row hr]; decide) lf rf models

/-- Four binary clauses cannot have a positive multiple of 31 models.
    The four-clause premise is a separately proved interface lower bound.
    Supports split symbolically; no eight-variable formula catalogue is assumed. -/
theorem impossible (lower : CNFComponentBounds.ClauseLower 31 4 3)
    (n q : Nat) (qp : 0<q) (a b c d : List (Signed (Fin n)))
    (wa : a.length=2) (wb : b.length=2) (wc : c.length=2) (wd : d.length=2)
    (models : count (evaluate .cnf [a,b,c,d])=31*q) : False := by
  have width : ∀ row ∈ [a,b,c,d], row.length≤3 := by simp; omega
  have support := SupportCompression.mersenne_support 5 n q (by decide) qp [a,b,c,d] width models
  let pa := ClauseSignatures.occurs a
  let pb := ClauseSignatures.occurs b
  let pc := ClauseSignatures.occurs c
  let pd := ClauseSignatures.occurs d
  have sa : FiniteRegions.card (List.finRange n) pa≤2 := by
    rw [← ClauseSignatures.support_card]
    have h:=support_le a; omega
  have sb : FiniteRegions.card (List.finRange n) pb≤2 := by
    rw [← ClauseSignatures.support_card]
    have h:=support_le b; omega
  have sc : FiniteRegions.card (List.finRange n) pc≤2 := by
    rw [← ClauseSignatures.support_card]
    have h:=support_le c; omega
  have sd : FiniteRegions.card (List.finRange n) pd≤2 := by
    rw [← ClauseSignatures.support_card]
    have h:=support_le d; omega
  have supportCard : FiniteRegions.card (List.finRange n) (fun i => pa i || pb i || pc i || pd i) =
      size (occurs [a,b,c,d]) := by
    simp only [size,selected,FiniteModels.filterEnumeration_length,finEnumeration,FiniteRegions.card]
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    simp [pa,pb,pc,pd,ClauseSignatures.occurs,occurs,variables,Bool.or_assoc]
  have large : 6≤FiniteRegions.card (List.finRange n) (fun i => pa i || pb i || pc i || pd i) := by
    rw [supportCard]
    exact support
  have split := FourSetCuts.disconnected (List.finRange n) pa pb pc pd sa sb sc sd large
  have reorder (rows : Formula (Fin n)) (same : ∀ row, row ∈ rows ↔ row ∈ [a,b,c,d]) :
      count (evaluate .cnf rows)=31*q := by
    rw [CNFDisjoint.evaluate_members .cnf rows [a,b,c,d] same]
    exact models
  rcases split with h | h | h | h | h | h | h
  · exact proper_split_impossible lower n q qp [a] [b,c,d] (by simp) (by simp) (by simp) (by simp)
      (by simpa using wa) (by simp; exact ⟨wb,wc,wd⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h) models
  · exact proper_split_impossible lower n q qp [b] [a,c,d] (by simp) (by simp) (by simp) (by simp)
      (by simpa using wb) (by simp; exact ⟨wa,wc,wd⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h)
      (by apply reorder; intro row; simp [or_comm,or_left_comm])

  · exact proper_split_impossible lower n q qp [c] [a,b,d] (by simp) (by simp) (by simp) (by simp)
      (by simpa using wc) (by simp; exact ⟨wa,wb,wd⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h)
      (by apply reorder; intro row; simp [or_comm,or_left_comm])
  · exact proper_split_impossible lower n q qp [d] [a,b,c] (by simp) (by simp) (by simp) (by simp)
      (by simpa using wd) (by simp; exact ⟨wa,wb,wc⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h)
      (by apply reorder; intro row; simp [or_comm,or_left_comm])
  · exact proper_split_impossible lower n q qp [a,b] [c,d] (by simp) (by simp) (by simp) (by simp)
      (by simp; exact ⟨wa,wb⟩) (by simp; exact ⟨wc,wd⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h) models
  · exact proper_split_impossible lower n q qp [a,c] [b,d] (by simp) (by simp) (by simp) (by simp)
      (by simp; exact ⟨wa,wc⟩) (by simp; exact ⟨wb,wd⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h)
      (by apply reorder; intro row; simp [or_comm,or_left_comm])
  · exact proper_split_impossible lower n q qp [a,d] [b,c] (by simp) (by simp) (by simp) (by simp)
      (by simp; exact ⟨wa,wd⟩) (by simp; exact ⟨wb,wc⟩)
      (by simpa [pa,pb,pc,pd,occurs,variables,ClauseSignatures.occurs,Bool.or_assoc] using h)
      (by apply reorder; intro row; simp [or_comm,or_left_comm])

theorem impossible_list (lower : CNFComponentBounds.ClauseLower 31 4 3)
    (n q : Nat) (qp : 0<q) (rows : Formula (Fin n)) (four : rows.length=4)
    (binary : ∀ row ∈ rows, row.length=2) (models : count (evaluate .cnf rows)=31*q) : False := by
  cases rows with
  | nil => simp at four
  | cons a rows =>
    cases rows with
    | nil => simp at four
    | cons b rows =>
      cases rows with
      | nil => simp at four
      | cons c rows =>
        cases rows with
        | nil => simp at four
        | cons d rows =>
          have zero : rows.length=0 := by simp only [List.length_cons] at four; omega
          have empty := List.eq_nil_of_length_eq_zero zero
          subst rows
          exact impossible lower n q qp a b c d (binary a (by simp)) (binary b (by simp))
            (binary c (by simp)) (binary d (by simp)) models

end NPFormal.FourBinaryClauses
