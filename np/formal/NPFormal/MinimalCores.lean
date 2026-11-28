import NPFormal.GadgetSubstitution
set_option linter.unusedSimpArgs false
namespace NPFormal.MinimalCores

def accepts {C W : Type} (holds : C → W → Bool) (rows : List C) (w : W) : Bool :=
  rows.all (fun c => holds c w)

def Sat {C W : Type} (holds : C → W → Bool) (rows : List C) : Prop :=
  ∃ w, accepts holds rows w=true

def Unsat {C W : Type} (holds : C → W → Bool) (rows : List C) : Prop :=
  ∀ w, accepts holds rows w=false

def Minimal {C W : Type} (holds : C → W → Bool) (rows : List C) : Prop :=
  Unsat holds rows ∧ ∀ smaller, smaller.Sublist rows → smaller.length<rows.length → Sat holds smaller

theorem unsat_iff_not_sat {C W : Type} (holds : C → W → Bool) (rows : List C) :
    Unsat holds rows ↔ ¬Sat holds rows := by
  simp only [Unsat,Sat,accepts,not_exists,Bool.not_eq_true]

theorem sat_sublist {C W : Type} (holds : C → W → Bool) {small large : List C}
    (sub : small.Sublist large) (sat : Sat holds large) : Sat holds small := by
  obtain ⟨w,hw⟩ := sat
  refine ⟨w,List.all_eq_true.mpr ?_⟩
  intro row hr
  exact List.all_eq_true.mp hw row (sub.subset hr)

/-- Every finite unsatisfiable constraint list contains a minimal sublist.
    This does not require a finite world domain or a trusted SAT oracle. -/
theorem extract {C W : Type} (holds : C → W → Bool) (rows : List C) (bad : Unsat holds rows) :
    ∃ core, core.Sublist rows ∧ Minimal holds core := by
  classical
  have find : ∀ k, ∀ xs : List C, xs.length=k → Unsat holds xs →
      ∃ core, core.Sublist xs ∧ Minimal holds core := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro xs size unsat
      by_cases smaller : ∃ ys, ys.Sublist xs ∧ ys.length<xs.length ∧ Unsat holds ys
      · obtain ⟨ys,sub,short,hy⟩ := smaller
        obtain ⟨core,hc,hm⟩ := ih ys.length (by omega) ys rfl hy
        exact ⟨core,hc.trans sub,hm⟩
      · refine ⟨xs,List.Sublist.refl _,unsat,?_⟩
        intro ys sub short
        apply Classical.byContradiction
        intro no
        exact smaller ⟨ys,sub,short,(unsat_iff_not_sat holds ys).mpr no⟩
  exact find rows.length rows rfl bad

theorem nonempty {C W : Type} [Nonempty W] (holds : C → W → Bool) (rows : List C)
    (bad : Unsat holds rows) : rows≠[] := by
  intro empty
  obtain ⟨w⟩ := ‹Nonempty W›
  have h := bad w
  simp [accepts,empty] at h

theorem filter_short {C : Type} (keep : C → Bool) (rows : List C)
    (removed : ∃ row ∈ rows, keep row=false) : (rows.filter keep).length<rows.length := by
  obtain ⟨row,hr,hk⟩ := removed
  have bound := List.length_filter_le keep rows
  have no : (rows.filter keep).length≠rows.length := by
    intro eq
    have all := List.length_filter_eq_length_iff.mp eq
    have h := all row hr
    simp [hk] at h
  omega

/-- A model of the retained constraints extends if an update satisfies all
    removed constraints and preserves every retained satisfied constraint. -/
theorem autarky_extension {C W : Type} (holds : C → W → Bool) (rows : List C)
    (keep : C → Bool) (update : W → W)
    (fixed : ∀ row ∈ rows, keep row=false → ∀ w, holds row (update w)=true)
    (preserved : ∀ row ∈ rows, keep row=true → ∀ w, holds row w=true → holds row (update w)=true)
    (sat : Sat holds (rows.filter keep)) : Sat holds rows := by
  obtain ⟨w,hw⟩ := sat
  refine ⟨update w,List.all_eq_true.mpr ?_⟩
  intro row hr
  cases hk : keep row with
  | false => exact fixed row hr hk w
  | true => exact preserved row hr hk w (List.all_eq_true.mp hw row (List.mem_filter.mpr ⟨hr,hk⟩))

/-- A minimal core has no nonempty satisfiable autarky. -/
theorem no_autarky {C W : Type} (holds : C → W → Bool) (rows : List C)
    (minimal : Minimal holds rows) (keep : C → Bool) (update : W → W)
    (removed : ∃ row ∈ rows, keep row=false)
    (fixed : ∀ row ∈ rows, keep row=false → ∀ w, holds row (update w)=true)
    (preserved : ∀ row ∈ rows, keep row=true → ∀ w, holds row w=true → holds row (update w)=true) : False := by
  have sat := minimal.2 (rows.filter keep) (List.filter_sublist) (filter_short keep rows removed)
  exact (unsat_iff_not_sat holds rows).mp minimal.1
    (autarky_extension holds rows keep update fixed preserved sat)

theorem no_universal_row {C W : Type} (holds : C → W → Bool) (rows : List C)
    (minimal : Minimal holds rows) (row : C) (member : row ∈ rows)
    (always : ∀ w, holds row w=true) : False := by
  classical
  apply no_autarky holds rows minimal (fun c => decide (c≠row)) id
  · exact ⟨row,member,by simp⟩
  · intro c _ hc w
    have eq : c=row := by simpa using hc
    simpa [eq] using always w
  · intro c _ _ w hw
    exact hw

/-- Delete exactly one constraint occurrence; equal rows remain distinct
    list occurrences. No equality decision on constraints is required. -/
def deletions {C : Type} : List C → List (List C)
  | [] => []
  | row::rows => rows :: (deletions rows).map (row :: ·)

theorem deletion_properties {C : Type} (rows : List C) (smaller : List C)
    (member : smaller ∈ deletions rows) : smaller.Sublist rows ∧ smaller.length+1=rows.length := by
  induction rows generalizing smaller with
  | nil => simp [deletions] at member
  | cons row rows ih =>
    simp only [deletions,List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨List.Sublist.cons _ (List.Sublist.refl _),by simp⟩
    · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp tail
      obtain ⟨sub,size⟩ := ih xs hx
      exact ⟨List.Sublist.cons_cons _ sub,by simp only [List.length_cons]; omega⟩

theorem proper_covered {C : Type} {small large : List C} (sub : small.Sublist large)
    (short : small.length<large.length) : ∃ deleted ∈ deletions large, small.Sublist deleted := by
  induction sub with
  | slnil => simp at short
  | cons row sub ih => exact ⟨_,by simp [deletions],sub⟩
  | cons_cons row sub ih =>
    obtain ⟨deleted,hd,covered⟩ := ih (by simpa using short)
    exact ⟨row::deleted,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨deleted,hd,rfl⟩)),
      List.Sublist.cons_cons _ covered⟩

theorem minimal_of_deletions {C W : Type} (holds : C → W → Bool) (rows : List C)
    (bad : Unsat holds rows) (deletions_sat : ∀ smaller ∈ deletions rows, Sat holds smaller) :
    Minimal holds rows := by
  refine ⟨bad,?_⟩
  intro smaller sub short
  obtain ⟨deleted,hd,cover⟩ := proper_covered sub short
  exact sat_sublist holds cover (deletions_sat deleted hd)

theorem minimal_deletions {C W : Type} (holds : C → W → Bool) (rows : List C)
    (minimal : Minimal holds rows) (smaller : List C) (member : smaller ∈ deletions rows) :
    Sat holds smaller := by
  obtain ⟨sub,size⟩ := deletion_properties rows smaller member
  exact minimal.2 smaller sub (by omega)

theorem one_extra {C : Type} {small large : List C} (sub : small.Sublist large)
    (size : large.length=small.length+1) :
    ∃ front row suffix, small=front++suffix ∧ large=front++row::suffix := by
  induction sub with
  | slnil => simp at size
  | @cons left right row sub ih =>
    have eq : left=right := sub.eq_of_length (by simpa using size.symm)
    subst left
    exact ⟨[],row,right,rfl,rfl⟩
  | cons_cons row sub ih =>
    obtain ⟨front,extra,suffix,hs,hl⟩ := ih (by simpa using size)
    exact ⟨row::front,extra,suffix,by simp [hs],by simp [hl]⟩

end NPFormal.MinimalCores
