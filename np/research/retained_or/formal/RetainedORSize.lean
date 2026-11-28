import MinimalCNFSize
import NPFormal.RetainedCores
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RetainedORSize
open GadgetSubstitution RetainedCores MinimalCores

private def helper {k : Nat} {H : Type} (l : Signed (Sum (Fin k) H)) : Option (Signed H) :=
  match l.var with
  | .inl _ => none
  | .inr name => some ⟨name,l.positive⟩

private def port {k : Nat} {H : Type} (l : Signed (Sum (Fin k) H)) : Option (Fin k) :=
  match l.var with
  | .inl name => some name
  | .inr _ => none

def helperRow {k : Nat} {H : Type} (row : List (Signed (Sum (Fin k) H))) : List (Signed H) :=
  row.filterMap helper

def portRow {k : Nat} {H : Type} (row : List (Signed (Sum (Fin k) H))) : List (Fin k) :=
  row.filterMap port

theorem row_partition {k : Nat} {H : Type} (row : List (Signed (Sum (Fin k) H))) :
    (helperRow row).length+(portRow row).length=row.length := by
  induction row with
  | nil => rfl
  | cons l rest ih =>
    cases l with
    | mk var sign =>
      cases var <;>
        simp only [helperRow,portRow,helper,port,List.filterMap_cons,List.length_cons] at ih ⊢ <;> omega

theorem literal_partition {k : Nat} {H : Type} (rows : Formula (Sum (Fin k) H)) :
    MinimalCNFSize.occurrences (rows.map helperRow)+((rows.flatMap portRow).length)=
      MinimalCNFSize.occurrences rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have head := row_partition row
    simp only [MinimalCNFSize.occurrences,List.map_cons,List.flatMap_cons,List.sum_cons,List.length_append]
      at ih ⊢
    omega

private theorem helper_evaluation {k : Nat} {H : Type} (row : List (Signed (Sum (Fin k) H)))
    (signs : ∀ l∈row,∀ i, l.var=Sum.inl i → l.positive=true) (y : H → Bool) :
    MinimalCNFSize.holds (helperRow row) y=zeroHolds row y := by
  induction row with
  | nil => rfl
  | cons lit rest ih =>
    have tail := ih (fun l inRest i same => signs l (List.mem_cons_of_mem _ inRest) i same)
    cases lit with
    | mk var sign =>
      cases var with
      | inl i =>
        have positive := signs ⟨Sum.inl i,sign⟩ (by simp) i rfl
        change sign=true at positive
        subst sign
        simpa only [helperRow,helper,List.filterMap_cons,zeroHolds,value,CNFCubes.clause,rowTruth,
          List.map_cons,List.any_cons,Signed.eval,Sum.elim_inl,id_eq,ite_true,Bool.false_or] using tail
      | inr v =>
        have step := congrArg (fun good => (Signed.eval ⟨v,sign⟩ y || good)) tail
        simpa only [helperRow,helper,List.filterMap_cons,zeroHolds,value,CNFCubes.clause,rowTruth,
          List.map_cons,List.any_cons,Signed.eval,Sum.elim_inr,id_eq] using step

private theorem accepts_helpers {k : Nat} {H : Type} (core rows : Formula (Sum (Fin k) H))
    (minimal : Minimal zeroHolds core) (sub : rows.Sublist core) (w : H → Bool) :
    accepts MinimalCNFSize.holds (rows.map helperRow) w=accepts zeroHolds rows w := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,List.all_map,Function.comp_def,List.all_eq_true]
  have rowSame (r : List (Signed (Sum (Fin k) H))) (member : r∈rows) :
      MinimalCNFSize.holds (helperRow r) w=zeroHolds r w :=
    helper_evaluation r (fun l inRow i same =>
      no_negative_port core minimal r (sub.subset member) l inRow i same) w
  exact ⟨fun f r hr => (rowSame r hr).symm.trans (f r hr),
    fun g r hr => (rowSame r hr).trans (g r hr)⟩

theorem helper_minimal {k : Nat} {H : Type} (core : Formula (Sum (Fin k) H))
    (minimal : Minimal zeroHolds core) :
    Minimal MinimalCNFSize.holds (core.map helperRow) := by
  refine ⟨fun w => (accepts_helpers core core minimal (List.Sublist.refl _) w).trans (minimal.1 w),?_⟩
  intro smaller sub length
  obtain ⟨raw,rawSub,rfl⟩ := List.sublist_map_iff.mp sub
  simp only [List.length_map] at length
  obtain ⟨y,good⟩ := minimal.2 raw rawSub length
  exact ⟨y,(accepts_helpers core raw minimal rawSub y).trans good⟩

theorem ports_count {k : Nat} {H : Type} (core : Formula (Sum (Fin k) H)) (valid : ZeroHot core) :
    k≤(core.flatMap portRow).length := by
  have members (i : Fin k) : i∈core.flatMap portRow := by
    obtain ⟨row,inCore,lit,inRow,var,_⟩ := RetainedCores.ports core valid i
    apply List.mem_flatMap.mpr
    refine ⟨row,inCore,List.mem_filterMap.mpr ⟨lit,inRow,?_⟩⟩
    simp [port,var]
  have covered := (List.nodup_finRange k).length_le_of_subset (fun i _ => members i)
  simpa only [List.length_finRange] using covered

private theorem occurrence_sublist {V : Type} {left right : Formula V} (sub : left.Sublist right) :
    MinimalCNFSize.occurrences left≤MinimalCNFSize.occurrences right := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a sub ih =>
    simp only [MinimalCNFSize.occurrences,List.map_cons,List.sum_cons] at ih ⊢
    omega
  | cons_cons a sub ih =>
    simp only [MinimalCNFSize.occurrences,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem core_capacity {k h : Nat} (width : Nat) (enough : 2≤width)
    (rows : Formula (Sum (Fin k) (Fin h))) (valid : ZeroHot rows)
    (bounded : ∀ row∈rows,row.length≤width) :
    ∃ m, 0<m ∧ m≤rows.length ∧ k≤(width-2)*m+2 ∧
      k+2*(m-1)≤MinimalCNFSize.occurrences rows := by
  obtain ⟨core,sub,minimal,ports⟩ := RetainedCores.extract rows valid
  have helperCore := helper_minimal core minimal
  have helperLower := MinimalCNFSize.minimal_occurrences _ helperCore
  have parentCost := occurrence_sublist sub
  have full := ClauseCosts.occurrence_upper core width (fun row hr => bounded row (sub.subset hr))
  have coreCost := literal_partition core
  have portCount := ports_count core ports
  have rowCount := sub.length_le
  have nonempty := List.length_pos_iff.mpr
    (MinimalCores.nonempty zeroHolds core minimal.1)
  simp only [List.length_map] at helperLower
  change MinimalCNFSize.occurrences core≤width*core.length at full
  have splitWidth : width*core.length=(width-2)*core.length+2*core.length := by
    rw [← Nat.add_mul,Nat.sub_add_cancel enough]
  rw [splitWidth] at full
  exact ⟨core.length,nonempty,rowCount,by omega,by omega⟩

theorem decision_minima {k h : Nat} (enough : 4≤k)
    (rows : Formula (Sum (Fin k) (Fin h))) (valid : ZeroHot rows)
    (bounded : ∀ row∈rows,row.length≤3) :
    k-2≤rows.length ∧ 3*k-6≤MinimalCNFSize.occurrences rows := by
  obtain ⟨m,positive,rowCount,capacity,literals⟩ := core_capacity 3 (by decide) rows valid bounded
  omega

theorem helper_at_decision_minima {k h : Nat} (enough : 4≤k)
    (rows : Formula (Sum (Fin k) (Fin h))) (valid : ZeroHot rows)
    (bounded : ∀ row∈rows,row.length≤3) (minimalRows : rows.length=k-2) :
    k-3≤h := by
  obtain ⟨core,sub,minimal,hot⟩ := RetainedCores.extract rows valid
  have width (row : List (Signed (Sum (Fin k) (Fin h)))) (member : row∈core) :
      row.length≤3 := bounded row (sub.subset member)
  have count := (decision_minima enough core hot width).1
  have same : core.length=k-2 := by have order := sub.length_le; omega
  let residuals := core.map helperRow
  have helperCore : Minimal MinimalCNFSize.holds residuals := helper_minimal core minimal
  have lengthEq : residuals.length=core.length := by simp [residuals]
  have lower := MinimalCNFSize.minimal_occurrences residuals helperCore
  have budget := literal_partition core
  have ports := ports_count core hot
  have full := ClauseCosts.occurrence_upper core 3 width
  change MinimalCNFSize.occurrences core≤3*core.length at full
  change MinimalCNFSize.occurrences residuals+(core.flatMap portRow).length =
    MinimalCNFSize.occurrences core at budget
  have tight : MinimalCNFSize.occurrences residuals=2*(residuals.length-1) := by omega
  obtain ⟨vars,distinct,total,_⟩ := MinimalCNFSize.equality_support residuals helperCore tight
  have bound := distinct.length_le_of_subset (l₂:=List.finRange h) (fun v _ => List.mem_finRange v)
  simp only [List.length_finRange] at bound
  omega

end NPFormal.RetainedORSize
