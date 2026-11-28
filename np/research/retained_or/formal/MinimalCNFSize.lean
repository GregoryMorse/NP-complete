import NPFormal.MinimalCores
import NPFormal.UnitElimination
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MinimalCNFSize
open GadgetSubstitution MinimalCores UnitElimination

abbrev holds {V : Type} := @CNFCubes.clause V
def occurrences {V : Type} (rows : Formula V) : Nat := (rows.map List.length).sum

private theorem delete_occurrence {C W : Type} (check : C → W → Bool)
    (pre post : List C) (row : C) (core : Minimal check (pre++row::post)) :
    Sat check (pre++post) :=
  core.2 _ ((List.Sublist.cons row (List.Sublist.refl post)).append_left pre)
    (by simp only [List.length_append,List.length_cons]; omega)

private theorem retained_unit_makes_redundant {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (lit : Signed V) (pre post : Formula V) (row : List (Signed V))
    (minimal : Minimal holds (pre++row::post)) (keepUnit : [lit]∈pre++post)
    (covered : satisfied lit.var lit.positive row=true) : False := by
  obtain ⟨w,good⟩ := delete_occurrence holds pre post row minimal
  have forced := UnitElimination.forces lit (pre++post) keepUnit w good
  have fixed : overwrite w lit.var lit.positive=w := by rw [← forced,overwrite_self]
  have satisfiedRow := clause_overwrite lit.var lit.positive row w
  rw [fixed,covered] at satisfiedRow
  have agrees : holds row w=true := satisfiedRow
  have all : accepts holds (pre++row::post) w=true := by
    apply List.all_eq_true.mpr
    intro current member
    simp only [List.mem_append,List.mem_cons] at member
    rcases member with hp | equal | ht
    · exact List.all_eq_true.mp good _ (List.mem_append.mpr (Or.inl hp))
    · simpa only [equal] using agrees
    · exact List.all_eq_true.mp good _ (List.mem_append.mpr (Or.inr ht))
  exact Bool.noConfusion (all.symm.trans (minimal.1 w))

private theorem remaining_unsatisfied {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (lit : Signed V) (pre post : Formula V) (core : Minimal holds (pre++[lit]::post)) :
    ∀ row∈pre++post, satisfied lit.var lit.positive row=false := by
  intro row hr
  cases isCovered : satisfied lit.var lit.positive row with
  | false => rfl
  | true =>
    exfalso
    rcases List.mem_append.mp hr with hp|ht
    · obtain ⟨left,right,rfl⟩ := List.append_of_mem hp
      apply retained_unit_makes_redundant lit left (right++[lit]::post) row _ _ isCovered
      · simpa only [List.append_assoc,List.cons_append] using core
      · simp
    · obtain ⟨left,right,rfl⟩ := List.append_of_mem ht
      apply retained_unit_makes_redundant lit (pre++[lit]::left) right row _ _ isCovered
      · simpa only [List.append_assoc,List.cons_append] using core
      · simp

private theorem trimmed_semantics {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (lit : Signed V) (rows : Formula V) (noDiscard : ∀ row∈rows,satisfied lit.var lit.positive row=false)
    (w : V → Bool) :
    accepts holds (rows.map (trim lit.var)) w=accepts holds rows (overwrite w lit.var lit.positive) := by
  unfold accepts
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_map,Function.comp_def,List.all_eq_true]
  have equal (r : List (Signed V)) (hr : r∈rows) :
      holds r (overwrite w lit.var lit.positive)=holds (trim lit.var r) w := by
    have h := clause_overwrite lit.var lit.positive r w
    rw [noDiscard r hr] at h
    exact h
  exact ⟨fun h r hr => (equal r hr).trans (h r hr),
    fun h r hr => (equal r hr).symm.trans (h r hr)⟩

private theorem unit_satisfied {V : Type} [DecidableEq V] (lit : Signed V) (w : V → Bool) :
    holds [lit] (overwrite w lit.var lit.positive)=true := by
  cases lit with
  | mk var sign => cases sign <;> simp [CNFCubes.clause,rowTruth,Signed.eval]

private theorem assemble_unit {V : Type} [DecidableEq V] (lit : Signed V)
    (pre post : Formula V) (w : V → Bool)
    (good : accepts holds (pre++post) (overwrite w lit.var lit.positive)=true) :
    accepts holds (pre++[lit]::post) (overwrite w lit.var lit.positive)=true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [List.mem_append,List.mem_cons] at member
  rcases member with hp | unit | ht
  · exact List.all_eq_true.mp good _ (List.mem_append.mpr (Or.inl hp))
  · rw [unit]
    exact unit_satisfied lit w
  · exact List.all_eq_true.mp good _ (List.mem_append.mpr (Or.inr ht))

theorem trimmed_minimal {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (lit : Signed V) (pre post : Formula V) (core : Minimal holds (pre++[lit]::post)) :
    Minimal holds ((pre++post).map (trim lit.var)) := by
  have saturated := remaining_unsatisfied lit pre post core
  refine ⟨?_,?_⟩
  · intro w
    cases good : accepts holds ((pre++post).map (trim lit.var)) w with
    | false => rfl
    | true =>
      have arises := trimmed_semantics lit (pre++post) saturated w
      have all := assemble_unit lit pre post w (arises.symm.trans good)
      exact (all.symm.trans (core.1 (overwrite w lit.var lit.positive)))
  · intro reduced sub short
    obtain ⟨raw,hraw,rfl⟩ := List.sublist_map_iff.mp sub
    obtain ⟨before,after,shape,bin,ain⟩ := List.sublist_append_iff.mp hraw
    subst raw
    have sourceSub := bin.append (List.Sublist.cons_cons [lit] ain)
    have sourceShort : (before++[lit]::after).length<(pre++[lit]::post).length := by
      simp only [List.length_map,List.length_append,List.length_cons] at short ⊢
      omega
    obtain ⟨w,valid⟩ := core.2 _ sourceSub sourceShort
    have forced := UnitElimination.forces lit (before++[lit]::after) (by simp) w valid
    have same : overwrite w lit.var lit.positive=w := by rw [← forced,overwrite_self]
    have noDiscard : ∀ row ∈ before++after,satisfied lit.var lit.positive row=false :=
      fun row member => saturated row (hraw.subset member)
    refine ⟨w,?_⟩
    rw [trimmed_semantics lit _ noDiscard, same]
    exact List.all_eq_true.mpr (fun row member =>
      List.all_eq_true.mp valid _ ((List.mem_append.mp member).elim
        (fun h => List.mem_append.mpr (Or.inl h))
        (fun h => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h)))))

private theorem trim_loss {V : Type} [BEq V] (v : V) (rows : Formula V)
    (present : ∃ row∈rows, ∃ lit∈row, (lit.var != v)=false) :
    occurrences (rows.map (trim v))+1≤occurrences rows := by
  have bound (row : List (Signed V)) : (trim v row).length≤row.length := List.length_filter_le _ _
  have total (xs : Formula V) : occurrences (xs.map (trim v))≤occurrences xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons row rest ih =>
      simp only [occurrences,List.map_cons,List.sum_cons] at ih ⊢
      exact Nat.add_le_add (bound row) ih
  induction rows with
  | nil => simp at present
  | cons row rest ih =>
    obtain ⟨chosen,hr,hl⟩ := present
    rcases List.mem_cons.mp hr with rfl|tail
    · have strict : (trim v chosen).length<chosen.length := filter_short _ _ hl
      have remainder := total rest
      simp only [occurrences,List.map_cons,List.sum_cons] at remainder ⊢
      omega
    · have strict := ih ⟨chosen,tail,hl⟩
      have first := bound row
      simp only [occurrences,List.map_cons,List.sum_cons] at strict ⊢
      omega

private theorem trim_loss_for_unit {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (lit : Signed V) (pre post : Formula V) (core : Minimal holds (pre++[lit]::post)) :
    occurrences ((pre++post).map (trim lit.var))+2≤occurrences (pre++[lit]::post) := by
  have sat := delete_occurrence holds pre post [lit] core
  have noDiscard := remaining_unsatisfied lit pre post core
  have present : ∃ row∈pre++post, ∃ other∈row, (other.var != lit.var)=false := by
    classical
    apply Classical.byContradiction
    intro absent
    have same : (pre++post).map (trim lit.var)=pre++post := by
      conv =>
        rhs
        rw [← List.map_id (pre++post)]
      apply List.map_congr_left
      intro row hr
      apply List.filter_eq_self.mpr
      intro other hm
      cases value : (other.var != lit.var)
      · exact False.elim (absent ⟨row,hr,other,hm,value⟩)
      · rfl
    obtain ⟨w,good⟩ := sat
    have semantics := trimmed_semantics lit (pre++post) noDiscard w
    rw [same,good] at semantics
    have accepted := assemble_unit lit pre post w semantics.symm
    exact Bool.noConfusion (accepted.symm.trans (core.1 _))
  have drop := trim_loss lit.var (pre++post) present
  simp only [occurrences,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.length_cons,
    List.length_nil] at drop ⊢
  omega

private theorem no_short_rows {V : Type} (rows : Formula V)
    (large : ∀ row∈rows, 2≤row.length) : 2*rows.length≤occurrences rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    have first := large row (by simp)
    have tail := ih (fun r hr => large r (List.mem_cons_of_mem _ hr))
    simp only [occurrences,List.length_cons,List.map_cons,List.sum_cons] at tail ⊢
    omega

/-- The total occurrence bound for minimally unsatisfiable CNF, with
    repeated literal occurrences allowed in the input rows. -/
theorem minimal_occurrences {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (rows : Formula V) (core : Minimal holds rows) : 2*(rows.length-1)≤occurrences rows := by
  have bound : ∀ m : Nat, ∀ actual : Formula V, actual.length=m →
      Minimal holds actual → 2*(m-1)≤occurrences actual := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro actual size modern
      by_cases containsEmpty : []∈actual
      · by_cases small : m≤1
        · omega
        · obtain ⟨w,valid⟩ := modern.2 [[]] (List.singleton_sublist.mpr containsEmpty) (by simp; omega)
          simp [accepts,CNFCubes.clause,rowTruth] at valid
      · by_cases containsUnit : ∃ lit : Signed V,[lit]∈actual
        · obtain ⟨lit,found⟩ := containsUnit
          obtain ⟨pre,post,rfl⟩ := List.append_of_mem found
          let trimmed := (pre++post).map (trim lit.var)
          have lengthDiff : trimmed.length+1=m := by
            simp only [trimmed,List.length_map,List.length_append,List.length_cons] at size ⊢
            omega
          have smaller := ih trimmed.length (by omega) trimmed rfl (trimmed_minimal lit pre post modern)
          have removed := trim_loss_for_unit lit pre post modern
          change occurrences trimmed+2≤occurrences (pre++[lit]::post) at removed
          omega
        · have full : ∀ row∈actual, 2≤row.length := by
            intro row present
            cases row with
            | nil => exact False.elim (containsEmpty present)
            | cons lit tail =>
              cases tail with
              | nil => exact False.elim (containsUnit ⟨lit,present⟩)
              | cons l ls => simp
          have enough := no_short_rows actual full
          omega
  exact bound rows.length rows rfl core

def uses {V : Type} (rows : Formula V) (v : V) : Prop :=
  ∃ row∈rows,∃ lit∈row,lit.var=v

private theorem trimmed_support {V : Type} [BEq V] [LawfulBEq V]
    (rows : Formula V) (cut v : V) (used : uses (rows.map (trim cut)) v) :
    uses rows v ∧ v≠cut := by
  obtain ⟨row,present,lit,member,var⟩ := used
  obtain ⟨old,original,rfl⟩ := List.mem_map.mp present
  have remaining := List.mem_filter.mp member
  have different := bne_iff_ne.mp remaining.2
  exact ⟨⟨old,original,lit,remaining.1,var⟩,var ▸ different⟩

/-- At the occurrence minimum each unit elimination removes one distinct
    live variable. Return these variables as a duplicate-free certificate. -/
theorem equality_support {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]
    (rows : Formula V) (core : Minimal holds rows) (tight : occurrences rows=2*(rows.length-1)) :
    ∃ live : List V,live.Nodup ∧ live.length+1=rows.length ∧ ∀ v∈live,uses rows v := by
  have find : ∀ m : Nat, ∀ current : Formula V, current.length=m →
      Minimal holds current → occurrences current=2*(m-1) →
      ∃ live : List V,live.Nodup ∧ live.length+1=m ∧ ∀ v∈live,uses current v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro current size minimal cost
      have nonempty : current≠[] := MinimalCores.nonempty holds current minimal.1
      have positive := List.length_pos_iff.mpr nonempty
      by_cases tiny : m≤1
      · exact ⟨[],by simp,by simp; omega,by simp⟩
      have noEmpty : []∉current := by
        intro empty
        obtain ⟨w,valid⟩ := minimal.2 [[]] (List.singleton_sublist.mpr empty) (by simp; omega)
        simp [accepts,CNFCubes.clause,rowTruth] at valid
      have hasUnit : ∃ lit : Signed V,[lit]∈current := by
        classical
        apply Classical.byContradiction
        intro absent
        have width : ∀ row∈current, 2≤row.length := by
          intro row present
          cases row with
          | nil => exact False.elim (noEmpty present)
          | cons l r =>
            cases r with
            | nil => exact False.elim (absent ⟨l,present⟩)
            | cons l' r' => simp
        have impossible := no_short_rows current width
        omega
      obtain ⟨lit,found⟩ := hasUnit
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem found
      let kept := (pre++post).map (trim lit.var)
      have keptLength : kept.length+1=m := by
        simp only [kept,List.length_map,List.length_append,List.length_cons] at size ⊢
        omega
      have keptCore := trimmed_minimal lit pre post minimal
      have lower := minimal_occurrences kept keptCore
      have drop := trim_loss_for_unit lit pre post minimal
      change occurrences kept+2≤occurrences (pre++[lit]::post) at drop
      have equality : occurrences kept=2*(kept.length-1) := by omega
      obtain ⟨live,nd,length,covered⟩ := ih kept.length (by omega) kept rfl keptCore equality
      have fresh : lit.var∉live := by
        intro member
        exact (trimmed_support (pre++post) lit.var lit.var (covered _ member)).2 rfl
      refine ⟨lit.var::live,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp only [List.length_cons]; omega,?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl|old
      · exact ⟨[lit],by simp,lit,by simp,rfl⟩
      · obtain ⟨row,inRest,l,inRow,var⟩ := (trimmed_support (pre++post) lit.var v (covered _ old)).1
        exact ⟨row,(List.Sublist.append_left
          (List.Sublist.cons [lit] (List.Sublist.refl post)) pre).subset inRest,l,inRow,var⟩
  exact find rows.length rows rfl core tight

end NPFormal.MinimalCNFSize
