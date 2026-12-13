import PackContacts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

variable {es : Graph} {b : Row} {v : Nat}

/-- Every private vertex must touch another private vertex. Otherwise
    any coloring with the vertex removed extends on every input. -/
theorem linked (h : Simple 4 es) (sat : Decision (slots 4) es b) (m : v ∈ slots 4) :
    0 < degree (core es) v := by
  apply Classical.byContradiction
  intro small
  have clear := List.countP_eq_zero.mp (Nat.eq_zero_of_not_pos small : (core es).countP (touch v)=0)
  have reduced : Decision ((slots 4).erase v) (trim es v) b := by
    intro r
    rw [exists_color]
    constructor
    · rintro ⟨f,free,good⟩
      obtain ⟨c,yes⟩ := open_color _ (allowed h sat m) r
      apply (sat r).mp
      apply (exists_color _ _ _).mpr
      refine ⟨put f v c,?_,?_⟩
      · intro i hi
        have ne : i≠v := fun eq => hi (eq.symm ▸ m)
        simp [put,ne,free i (by rw [List.mem_erase_of_ne ne]; assumption)]
      · intro e me
        have ends := h.2 _ me
        by_cases hit : touch v e = true
        · have external : e.1 < 6 := by
            apply Nat.lt_of_not_ge
            intro ge
            exact clear _ (List.mem_filter.mpr ⟨me,by simp [inside,ge]⟩) hit
          have ne : e.1 ≠ v := by have := slot_mem.mp m; omega
          have last : e.2 = v := by simp [touch,Ne.symm ne] at hit; exact hit.symm
          have attached : e.1 ∈ links es v :=
            mem_links.mpr ⟨external,by rw [← last]; exact me⟩
          have a := List.all_eq_true.mp yes _ attached
          have off := free e.1 (by rw [List.mem_erase_of_ne ne]; exact outside _ external)
          simpa [put,last,ne,off] using a
        · have ne : e.1 ≠ v ∧ e.2 ≠ v := by simpa [touch,ne_comm] using hit
          simpa [put,ne.1,ne.2] using good _ (mem_trim.mpr ⟨me,ne⟩)
    · intro diff
      obtain ⟨f,free,good⟩ := (exists_color _ _ _).mp ((sat r).mpr diff)
      refine ⟨put f v (base r v),?_,?_⟩
      · intro i hi
        by_cases same : i=v
        · simp [put,same]
        · rw [List.mem_erase_of_ne same] at hi
          simp [put,same,free i hi]
      · intro e me
        obtain ⟨a,n,l⟩ := mem_trim.mp me
        simpa [put,n,l] using good _ a
  exact impossible_three (h.fits.trimmed v) reduced (by rw [List.length_erase_of_mem m]; rfl)

theorem at_least_two (h : Simple 4 es) (sat : Decision (slots 4) es b) :
    2 ≤ (core es).length := by
  have a := linked h sat (v:=6) (by decide)
  have b := linked h sat (v:=7) (by decide)
  have c := linked h sat (v:=8) (by decide)
  have d := linked h sat (v:=9) (by decide)
  have cost := degree_bound [6,7,8,9] (by decide) (core es)
  simp only [List.map_cons,List.sum_cons,List.sum_nil] at cost
  omega

def Matches (es : Graph) (d : Pick) := ∀ i, i<4 → contact d i = links es (6+i)

theorem choose_contacts (h : Simple 4 es) (sat : Decision (slots 4) es b) :
    ∃ d, Matches es d := by
  have existsAt (i : Nat) : ∃ t : Fin ext.length, i<4 → ext[t] = links es (6+i) := by
    by_cases small : i<4
    · obtain ⟨t,mt⟩ := List.mem_iff_get.mp
        (allowed h sat (v:=6+i) (slot_mem.mpr (by omega)))
      exact ⟨t,fun _ => mt⟩
    exact ⟨⟨0,by decide⟩,fun u => False.elim (small u)⟩
  exact ⟨fun i => Classical.choose (existsAt i),fun i => Classical.choose_spec (existsAt i)⟩

def row (es : Graph) (v : Nat) := (links es v).map fun i => (i,v)

theorem row_mem {e : Nat × Nat} :
    e ∈ row es v ↔ e ∈ es ∧ e.1<6 ∧ e.2=v := by
  rcases e with ⟨i,j⟩
  simp [row,mem_links]
  grind

theorem row_clean (es : Graph) (v : Nat) : (row es v).Nodup := by
  have nd : (links es v).Nodup := List.nodup_range.sublist List.filter_sublist
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.fst eq)) nd

theorem link_cost (h : Simple 4 es) {d : Pick} (fit : Matches es d) :
    external 4 d + (core es).length = es.length := by
  let total := row es 6 ++ (row es 7 ++ (row es 8 ++ (row es 9 ++ core es)))
  have nd : total.Nodup := by
    have last : (es.filter inside).Nodup := h.1.sublist List.filter_sublist
    simp only [total,List.nodup_append,row_clean,last,List.mem_append,row_mem,core,
      List.mem_filter,inside,decide_eq_true_eq,true_and]
    grind
  have order : total.Perm es := by
    apply (List.perm_ext_iff_of_nodup nd h.1).mpr
    intro e
    simp only [total,List.mem_append,row_mem,core,List.mem_filter,inside,decide_eq_true_eq]
    by_cases m : e ∈ es
    · have := h.2 _ m
      grind
    · simp [m]
  have size := order.length_eq
  simp only [total,List.length_append,row,List.length_map] at size
  simp only [external,Nat.reduceAdd,fit _ (show 0<4 by decide),fit _ (show 1<4 by decide),
    fit _ (show 2<4 by decide),fit _ (show 3<4 by decide)]
  omega

end TernaryColor.Packed
