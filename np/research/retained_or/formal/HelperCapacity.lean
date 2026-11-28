import RetainedORSize
import ShortResiduals
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HelperCapacity
open GadgetSubstitution RetainedCores MinimalCores RetainedORSize

private theorem duplicate_deletion {A : Type} (rows : List A) (duplicate : ¬rows.Nodup) :
    ∃ retained,retained.Sublist rows ∧ retained.length<rows.length ∧ rows ⊆ retained := by
  classical
  induction rows with
  | nil => simp at duplicate
  | cons head rest ih =>
    by_cases repeated : head∈rest
    · exact ⟨rest,List.Sublist.cons head (List.Sublist.refl _),by simp,by simp [List.subset_def,repeated]⟩
    · have tail : ¬rest.Nodup := fun ok => duplicate (List.nodup_cons.mpr ⟨repeated,ok⟩)
      obtain ⟨retained,sub,short,same⟩ := ih tail
      refine ⟨head::retained,List.Sublist.cons_cons head sub,by simp only [List.length_cons]; omega,?_⟩
      intro row member
      exact (List.mem_cons.mp member).elim (fun h => List.mem_cons.mpr (Or.inl h))
        (fun h => List.mem_cons.mpr (Or.inr (same h)))

theorem minimal_distinct {C W : Type} (holds : C → W → Bool) (rows : List C)
    (minimal : Minimal holds rows) : rows.Nodup := by
  classical
  apply Classical.byContradiction
  intro duplicate
  obtain ⟨retained,sub,short,cover⟩ := duplicate_deletion rows duplicate
  obtain ⟨a,yes⟩ := minimal.2 _ sub short
  have all : accepts holds rows a=true :=
    List.all_eq_true.mpr (fun row hr => List.all_eq_true.mp yes row (cover hr))
  exact Bool.noConfusion (all.symm.trans (minimal.1 a))

private def alphabet (h : Nat) : List (Signed (Fin h)) :=
  ((finEnumeration h).product BooleanGadgets.boolEnumeration).values.map (fun p => ⟨p.1,p.2⟩)

private theorem in_alphabet {h : Nat} (letter : Signed (Fin h)) : letter∈alphabet h :=
  List.mem_map.mpr ⟨(letter.var,letter.positive),
    ((finEnumeration h).product BooleanGadgets.boolEnumeration).complete _,by cases letter; rfl⟩

private theorem alphabet_length (h : Nat) : (alphabet h).length=2*h := by
  simp [alphabet,Enumeration.product_length,finEnumeration,BooleanGadgets.boolEnumeration,Nat.mul_comm]

private def units (h : Nat) : List (List (Signed (Fin h))) := (alphabet h).map (fun x => [x])

private def signsFor (h : Nat) (pair : Fin h × Fin h) : List (List (Signed (Fin h))) :=
  [[⟨pair.1,false⟩,⟨pair.2,false⟩],[⟨pair.1,false⟩,⟨pair.2,true⟩],
    [⟨pair.1,true⟩,⟨pair.2,false⟩],[⟨pair.1,true⟩,⟨pair.2,true⟩]]

private def pairs (h : Nat) : List (List (Signed (Fin h))) :=
  (PermutationMatrix.pairs h).flatMap (signsFor h)

private theorem units_length (h : Nat) : (units h).length=2*h := by simp [units,alphabet_length]

private theorem pairs_length (h : Nat) : (pairs h).length=4*(PermutationMatrix.pairs h).length := by
  simp [pairs,signsFor,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

private theorem unit_cover {h : Nat} (row : List (Signed (Fin h))) (length : row.length=1) :
    row∈units h := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp length
  exact List.mem_map.mpr ⟨x,in_alphabet x,rfl⟩

private theorem pair_cover {h : Nat} (a b : Signed (Fin h)) (increasing : a.var.val<b.var.val) :
    [a,b]∈pairs h := by
  apply List.mem_flatMap.mpr
  refine ⟨(a.var,b.var),(PermutationMatrix.mem_pairs h _ _).mpr increasing,?_⟩
  cases a with
  | mk av sa =>
    cases b with
    | mk bv sb => cases sa <;> cases sb <;> simp [signsFor]

private def signature {k h : Nat} (row : List (Signed (Sum (Fin k) (Fin h)))) : List (Signed (Fin h)) :=
  ShortResiduals.canonical (helperRow row)

private theorem ports_by_size {k h : Nat} (rows : Formula (Sum (Fin k) (Fin h)))
    (noEmpty : ∀ row∈rows,0<(signature row).length)
    (width : ∀ row∈rows,row.length≤3) :
    (rows.flatMap portRow).length≤
      2*((rows.map signature).filter (fun r => r.length==1)).length+
        ((rows.map signature).filter (fun r => r.length==2)).length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    have tail := ih (fun r hr => noEmpty r (List.mem_cons_of_mem _ hr))
      (fun r hr => width r (List.mem_cons_of_mem _ hr))
    have head := row_partition row
    have smaller : (signature row).length≤(helperRow row).length :=
      ShortResiduals.nonincrease (helperRow row)
    have large := noEmpty row (by simp)
    have bounded := width row (by simp)
    by_cases one : (signature row).length=1
    · have notTwo : (signature row).length≠2 := by omega
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.filter_cons,
        beq_iff_eq,ite_eq_left one,ite_eq_right notTwo,List.length_cons]
      omega
    · by_cases two : (signature row).length=2
      · simp only [List.flatMap_cons,List.length_append,List.map_cons,List.filter_cons,
          beq_iff_eq,ite_eq_left two,ite_eq_right one,List.length_cons]
        omega
      · simp only [List.flatMap_cons,List.length_append,List.map_cons,List.filter_cons,
          beq_iff_eq,ite_eq_right one,ite_eq_right two]
        omega

/-- Unit and canonical binary residuals cover all ports. Minimality excludes
    repeated clauses and tautologies, even when the original rows repeat or
    reorder their literals. -/
theorem width_three {k h : Nat} (large : 4≤k)
    (rows : Formula (Sum (Fin k) (Fin h))) (projected : ZeroHot rows)
    (width : ∀ row∈rows,row.length≤3) : k≤2*(h*h)+2*h := by
  obtain ⟨core,sub,minimal,valid⟩ := RetainedCores.extract rows projected
  let residuals := core.map signature
  have residualMinimal : Minimal MinimalCNFSize.holds residuals := by
    have normalized := ShortResiduals.retains_minimality _ (helper_minimal core minimal)
    have same : (core.map helperRow).map ShortResiduals.canonical=residuals := by
      rw [List.map_map]
      rfl
    exact same ▸ normalized
  have unique := minimal_distinct MinimalCNFSize.holds residuals residualMinimal
  have coreWidth (row : List (Signed (Sum (Fin k) (Fin h)))) (hr : row∈core) :
      row.length≤3 := width row (sub.subset hr)
  have boundary := ports_count core valid
  have noEmpty (row : List (Signed (Sum (Fin k) (Fin h)))) (hr : row∈core) :
      0<(signature row).length := by
    by_cases needed : 0<(signature row).length
    · exact needed
    · have empty : signature row=[] := List.length_eq_zero_iff.mp (by omega)
      have found : []∈residuals := List.mem_map.mpr ⟨row,hr,empty⟩
      have atMostOne : residuals.length≤1 := by
        by_cases small : residuals.length≤1
        · exact small
        · obtain ⟨w,yes⟩ := residualMinimal.2 [[]] (List.singleton_sublist.mpr found) (by simp; omega)
          simp [accepts,CNFCubes.clause,rowTruth] at yes
      have clauseCount : core.length≤1 := by simpa only [residuals,List.length_map] using atMostOne
      have cost := literal_partition core
      have max := ClauseCosts.occurrence_upper core 3 coreWidth
      change MinimalCNFSize.occurrences core≤3*core.length at max
      omega
  have size := ports_by_size core noEmpty coreWidth
  have unitCount : (residuals.filter (fun r => r.length==1)).length≤2*h := by
    have filtered : (residuals.filter (fun r => r.length==1)).Nodup := unique.filter _
    have n := filtered.length_le_of_subset (l₂:=units h) (by
      intro row hr
      exact unit_cover row (eq_of_beq (List.mem_filter.mp hr).2))
    rw [units_length] at n
    exact n
  have pairCount : (residuals.filter (fun r => r.length==2)).length≤4*(PermutationMatrix.pairs h).length := by
    have filtered : (residuals.filter (fun r => r.length==2)).Nodup := unique.filter _
    have n := filtered.length_le_of_subset (l₂:=pairs h) (by
      intro row hr
      have both := List.mem_filter.mp hr
      obtain ⟨source,_,same⟩ := List.mem_map.mp both.1
      have two : (ShortResiduals.canonical (helperRow source)).length=2 := by
        change (signature source).length=2
        rw [same]
        exact eq_of_beq both.2
      obtain ⟨a,b,shape,kind⟩ := ShortResiduals.binary_shape (helperRow source) two
      have canonical : row=[a,b] := same.symm.trans shape
      rcases kind with sorted|always
      · rw [canonical]
        exact pair_cover a b sorted
      · exact False.elim (no_universal_row MinimalCNFSize.holds residuals residualMinimal row both.1
          (fun w => by rw [canonical]; exact always w)))
    rw [pairs_length] at n
    exact n
  change (core.flatMap portRow).length≤
    2*(residuals.filter (fun r => r.length==1)).length+(residuals.filter (fun r => r.length==2)).length at size
  have exactPairs := FinitePairCounts.pairs_double h
  have arithmetic : h*(h-1)+h=h*h := by
    cases h with
    | zero => rfl
    | succ h => simp [Nat.mul_add,Nat.mul_succ]
  omega

end NPFormal.HelperCapacity
