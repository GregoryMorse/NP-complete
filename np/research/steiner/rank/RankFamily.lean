import RankDecision
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

namespace Family

/-- Row zero covers the first d elements. Each remaining element has
a private singleton. When b < u, add element zero to row b+1. -/
abbrev table (u d b : Nat) : Cover := ⟨u,u+1,fun r e =>
  decide ((r.val=0 ∧ e.val<d) ∨ (r.val=e.val+1 ∧ d≤e.val) ∨
    (r.val=b+1 ∧ e.val=0))⟩

def owner {u : Nat} (d : Nat) (e : Fin u) : Fin (u+1) :=
  if e.val<d then 0 else ⟨e.val+1,by omega⟩

theorem mem {u d b : Nat} (r : Fin (u+1)) (e : Fin u) :
    (table u d b).has r e=true ↔ r=owner d e ∨ (r.val=b+1 ∧ e.val=0) := by
  simp [table,owner,Fin.ext_iff,-Fin.val_eq_zero_iff]
  split <;> simp <;> omega

theorem firstSize (u d b : Nat) (le : d≤u) :
    rowSize (table u d b) 0=d := by
  let f : Fin d → Fin u := fun i => ⟨i.val,by omega⟩
  let ys := (List.finRange u).filter ((table u d b).has 0)
  have nd : ys.Nodup := (List.nodup_finRange _).filter _
  have mapped : ((List.finRange d).map f).Nodup := (List.nodup_finRange _).map _
    (fun _ _ h eq => h (Fin.ext (congrArg (@Fin.val u) eq)))
  have perm := (List.perm_ext_iff_of_nodup nd mapped).mpr (by
    intro e
    simp [ys,table,f,Fin.ext_iff,-Fin.val_eq_zero_iff]
    exact ⟨fun h => ⟨⟨e.val,h⟩,rfl⟩,fun ⟨i,h⟩ => h ▸ i.isLt⟩)
  exact perm.length_eq.trans (by simp)

theorem tailBound {u d b : Nat} (pos : 0<d) (ok : b<d ∨ 2≤d ∨ u≤b)
    (r : Fin (u+1)) (ne : r≠0) : rowSize (table u d b) r≤d := by
  let xs := (List.finRange u).filter ((table u d b).has r)
  have nd : xs.Nodup := (List.nodup_finRange _).filter _
  have labels : (xs.map Fin.val).Nodup := nd.map Fin.val (fun _ _ h eq => h (Fin.ext eq))
  have sub : xs.map Fin.val ⊆ [r.val-1,0] := by
    intro j h
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp m).2
    simp [table,Fin.ext_iff,-Fin.val_eq_zero_iff] at this ne
    simp; omega
  by_cases large : 2≤d
  · have := labels.length_le_of_subset sub
    rw [List.length_map] at this
    exact Nat.le_trans this large
  let k := if r.val=b+1 then 0 else r.val-1
  have one : xs.map Fin.val ⊆ [k] := by
    intro j h
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp m).2
    simp [table,Fin.ext_iff,-Fin.val_eq_zero_iff] at this ne
    simp [k]; split <;> omega
  have := labels.length_le_of_subset one
  rw [List.length_map] at this
  exact Nat.le_trans this pos

theorem rankEq (u d b : Nat) (pos : 0<d) (le : d≤u) (ok : b<d ∨ 2≤d ∨ u≤b) :
    rank (table u d b)=d := by
  apply Nat.le_antisymm
  · apply (rankBound _ _).mpr
    intro r
    by_cases zero : r=0
    · subst r; exact Nat.le_of_eq (firstSize _ _ _ le)
    exact tailBound pos ok _ zero
  exact Nat.le_trans (Nat.le_of_eq (firstSize u d b le).symm) (sizeLe (table u d b) 0)

theorem one {n : Nat} (i : Fin n) : card (List.finRange n) (fun j => decide (j=i))=1 :=
  (IndexedExactCover.exact_column _).mpr ⟨⟨i,by simp⟩,fun a b ha hb =>
    (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm⟩

theorem partition (u d : Nat) (e : Fin u) (r : Fin (u+1)) :
    (table u d u).has r e=true ↔ r=owner d e := by
  rw [mem]
  omega

theorem yes (u d : Nat) : IndexedExactCover.valid (table u d u) (fun _ => true) := by
  intro e
  apply (IndexedExactCover.exact_column _).mpr
  exact ⟨⟨owner d e,Bool.and_eq_true_iff.mpr ⟨(partition u d e _).mpr rfl,rfl⟩⟩,
    fun a b ha hb => ((partition u d e a).mp (Bool.and_eq_true_iff.mp ha).1).trans
      ((partition u d e b).mp (Bool.and_eq_true_iff.mp hb).1).symm⟩

theorem allEdges (u d : Nat) (w : Edge (table u d u) → Bool) (join : connected w) :
    incidenceCount w=u ∧ u≤rootCost w := by
  have tight' : ∀ e : Fin u,elementDegree w e=1 := by
    intro e
    apply (IndexedExactCover.exact_column _).mpr
    constructor
    · cases join.1 e with
      | @toElement r _ _ h => exact ⟨r,h⟩
    exact fun a b ha hb => ((partition u d e a).mp (incidence_present ha)).trans
      ((partition u d e b).mp (incidence_present hb)).symm
  have eq : incidenceCount w=u := by
    change mass (List.finRange u) (elementDegree w)=u
    rw [mass_congr _ _ _ tight']
    simp [mass_const]
  refine ⟨eq,?_⟩
  rw [rootCost_mass]
  have h := mass_le (List.finRange u) (fun _ => 1) (IndexedExactCover.hits (table u d u) (decode w))
    (by
      intro e _
      cases join.1 e with
      | @toElement r _ _ on =>
        apply List.length_pos_of_mem (a:=r)
        exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
          ⟨incidence_present on,selected_root join tight' on⟩⟩)
  simpa [mass_const] using h

/-- The extra row touches zero and a new element. Both it and the
first row are forced by private elements, so zero must be overcovered. -/
theorem no (u d : Nat) (wide : 2≤d) (lt : d<u)
    (w : Fin (u+1) → Bool) (ok : IndexedExactCover.valid (table u d d) w) : False := by
  let i : Fin u := ⟨1,by omega⟩
  let j : Fin u := ⟨d,lt⟩
  let e : Fin u := ⟨0,by omega⟩
  let r : Fin (u+1) := ⟨d+1,by omega⟩
  have forced (a : Fin u) (pos : 0<a.val) : w (owner d a)=true := by
    obtain ⟨b,h⟩ := ((IndexedExactCover.exact_column _).mp (ok a)).1
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    rcases (mem b a).mp x with eq|hit
    · exact eq ▸ y
    omega
  have left : w 0=true := by simpa [owner,i,show 1<d from wide] using forced i (by simp [i])
  have right : w r=true := by simpa [owner,j,r] using forced j (by simp [j]; omega)
  have both := ((IndexedExactCover.exact_column _).mp (ok e)).2 0 r
    (Bool.and_eq_true_iff.mpr ⟨by simp [table,e]; omega,left⟩)
    (Bool.and_eq_true_iff.mpr ⟨by simp [table,r,e],right⟩)
  simp [r] at both

end Family
end CoverRank
