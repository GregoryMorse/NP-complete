import NPFormal.RetainedCores
set_option linter.unusedSimpArgs false
namespace NPFormal.OR4CoreGeometry
open GadgetSubstitution RetainedCores

theorem other_ports : ∀ j : Fin 4, ((List.finRange 4).filter (fun i => i != j)).length=3 := by decide +kernel

/-- Covering all four positive ports across two rows of width three, each
    of which uses a helper, forces each row to survive any single zero port. -/
theorem almost_row {H : Type} (a b : List (Signed (Sum (Fin 4) H)))
    (covers : ∀ i : Fin 4, ∃ lit, (lit ∈ a ∨ lit ∈ b) ∧ lit.var=Sum.inl i ∧ lit.positive=true)
    (helper : ∃ lit ∈ b, ∃ v : H, lit.var=Sum.inr v) (width : b.length≤3)
    (j : Fin 4) (y : H → Bool) : value a (fun i => i != j) y=true := by
  classical
  cases accepted : value a (fun i => i != j) y with
  | true => rfl
  | false =>
    have inOther : ∀ i : Fin 4, i≠j → (⟨Sum.inl i,true⟩ : Signed (Sum (Fin 4) H)) ∈ b := by
      intro i ne
      obtain ⟨lit,member,var,sign⟩ := covers i
      have eq : lit=⟨Sum.inl i,true⟩ := by cases lit; simp_all
      rcases member with ha | hb
      · have no := List.any_eq_false.mp accepted _ (List.mem_map.mpr ⟨lit,ha,rfl⟩)
        have yes : lit.eval (Sum.elim (fun i => i != j) y)=true := by simp [Signed.eval,var,sign,ne]
        simp [yes] at no
      · exact eq ▸ hb
    obtain ⟨lit,hl,v,var⟩ := helper
    let ps : List (Signed (Sum (Fin 4) H)) :=
      ((List.finRange 4).filter (fun i => i != j)).map (fun i => ⟨Sum.inl i,true⟩)
    have unique : ps.Nodup := ((List.nodup_finRange 4).filter _).map _ (by
      intro a b ne eq
      exact ne (Sum.inl.inj (congrArg Signed.var eq)))
    have absent : lit ∉ ps := by
      intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      have bad := congrArg Signed.var eq
      simp [var] at bad
    have whole : (lit::ps).Nodup := List.nodup_cons.mpr ⟨absent,unique⟩
    have members : ∀ l ∈ lit::ps, l ∈ b := by
      intro l hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hl
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
        exact inOther i (by simpa using (List.mem_filter.mp hi).2)
    have count := whole.length_le_of_subset members
    have size : ps.length=3 := by simpa [ps] using other_ports j
    simp only [List.length_cons,size] at count
    omega

theorem almost_full {H : Type} (rows : Formula (Sum (Fin 4) H))
    (minimal : MinimalCores.Minimal zeroHolds rows) (valid : ZeroHot rows) (two : rows.length=2)
    (width : ∀ row ∈ rows, row.length≤3) (j : Fin 4) (y : H → Bool) :
    evaluate .cnf rows (Sum.elim (fun i => i != j) y)=true := by
  cases rows with
  | nil => simp at two
  | cons a rows =>
    cases rows with
    | nil => simp at two
    | cons b rest =>
      have empty : rest=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at two; omega)
      subst rest
      have covers : ∀ i : Fin 4, ∃ lit, (lit ∈ a ∨ lit ∈ b) ∧ lit.var=Sum.inl i ∧ lit.positive=true := by
        intro i
        obtain ⟨row,hr,lit,hl,var,sign⟩ := ports [a,b] valid i
        have member : row=a ∨ row=b := by simpa using hr
        rcases member with rfl | rfl
        · exact ⟨lit,Or.inl hl,var,sign⟩
        · exact ⟨lit,Or.inr hl,var,sign⟩
      have hb := row_private [a,b] minimal (by simp) b (by simp)
      have ha := row_private [a,b] minimal (by simp) a (by simp)
      have av := almost_row a b covers hb (width b (by simp)) j y
      have bv := almost_row b a (fun i => by
        obtain ⟨lit,member,hv,hp⟩ := covers i
        exact ⟨lit,member.symm,hv,hp⟩) ha (width a (by simp)) j y
      simp only [evaluate,List.all_cons,List.all_nil,Bool.and_true]
      change (value a (fun i => i != j) y && value b (fun i => i != j) y)=true
      rw [av,bv]
      rfl

end NPFormal.OR4CoreGeometry
