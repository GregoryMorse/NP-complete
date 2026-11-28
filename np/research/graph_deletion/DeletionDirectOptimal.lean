import DeletionDirectBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionDirectOptimal
open TightCoverBudget DeletionDirectBudget

def mask {n : Nat} (s : List (Fin n)) (i : Fin n) : Bool := decide (i∈s)

theorem mask_count {n : Nat} (s : List (Fin n)) (distinct : s.Nodup) :
    selectedCount (mask s)=s.length := by
  let actual := (List.finRange n).filter (mask s)
  have exactMem (i : Fin n) : i∈actual ↔ i∈s := by simp [actual,mask]
  have dedup : actual.Nodup := (List.nodup_finRange n).filter _
  exact Nat.le_antisymm (dedup.length_le_of_subset (fun i h => (exactMem i).mp h))
    (distinct.length_le_of_subset (fun i h => (exactMem i).mpr h))

theorem filter_sublist {A : Type} {u v : List A} (sub : u.Sublist v) (f : A → Bool)
    (holds : ∀ i∈u,f i=true) : u.Sublist (v.filter f) := by
  induction sub with
  | slnil => exact .slnil
  | cons a _ ih =>
    cases h : f a
    · simpa [List.filter_cons,h] using ih holds
    · simp only [List.filter_cons,h,ite_true]
      exact (ih holds).cons a
  | cons_cons a _ ih =>
    have yes := holds a List.mem_cons_self
    simp only [List.filter_cons,yes,ite_true]
    exact (ih (fun i h => holds i (List.mem_cons_of_mem _ h))).cons_cons a

theorem detects {k : Nat} (f : CNF)
    (truth : ∀ w : Fin f.n → Bool,f.Satisfied w ↔ selectedCount w≤k)
    (s : List (Fin f.n)) (hs : s∈groups (k+1) (List.finRange f.n)) :
    ∃ r∈f.clauses,r.any (fun l => l.eval (mask s))=false := by
  let spec := (group_spec _ _ _).mp hs
  have count := mask_count s (spec.1.nodup (List.nodup_finRange _))
  by_cases bad : ∃ r∈f.clauses,r.any (fun l => l.eval (mask s))=false
  · exact bad
  · exfalso
    have all : f.clauses.all (fun r => r.any (fun l => l.eval (mask s)))=true := by
      apply List.all_eq_true.mpr
      intro r hr
      cases val : r.any (fun l => l.eval (mask s))
      · exact False.elim (bad ⟨r,hr,val⟩)
      · rfl
    have allowed := (truth _).mp ((PalomarBridge.satisfied_iff_all f _).mpr all)
    have size := spec.2
    omega

def rejectRow {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k)
    (s : {s // s∈groups (k+1) (List.finRange f.n)}) :
    {r : List (Literal f.n) // r∈f.clauses ∧ r.any (fun l => l.eval (mask s.val))=false} := by
  let test := fun (r : List (Literal f.n)) => !(r.any (fun l => l.eval (mask s.val)))
  cases found : f.clauses.find? test with
  | some r =>
    have yes : test r=true := List.find?_some found
    exact ⟨r,List.mem_of_find?_eq_some found,by simpa [test] using yes⟩
  | none =>
    exfalso
    obtain ⟨r,member,miss⟩ := detects f truth s.val s.property
    exact List.find?_eq_none.mp found r member (by simp [test,miss])

theorem forced {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k)
    (s : {s // s∈groups (k+1) (List.finRange f.n)}) (r : List (Literal f.n)) (hr : r∈f.clauses)
    (rejects : r.any (fun l => l.eval (mask s.val))=false) (i : Fin f.n) (member : i∈s.val) :
    (⟨i,false⟩ : Literal f.n)∈r := by
  let small := s.val.erase i
  have spec := (group_spec _ _ _).mp s.property
  have distinct : s.val.Nodup := spec.1.nodup (List.nodup_finRange _)
  have tiny : small.length=k := by simp [small,List.length_erase_of_mem member,spec.2]
  have reduced := mask_count small (List.erase_sublist.nodup distinct)
  have sat := (truth (mask small)).mpr (by omega)
  obtain ⟨lit,found,good⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ((PalomarBridge.satisfied_iff_all f _).mp sat) r hr)
  have fails : lit.eval (mask s.val)=false := by
    cases bit : lit.eval (mask s.val)
    · rfl
    · have yes : r.any (fun l => l.eval (mask s.val))=true := List.any_eq_true.mpr ⟨lit,found,bit⟩
      rw [rejects] at yes
      cases yes
  rcases lit with ⟨j,sign⟩
  by_cases same : j=i
  · subst j
    cases sign <;> simp_all [Literal.eval,mask]
  · have preserved : mask small j=mask s.val j := by
      simp [small,mask,distinct.mem_erase_iff,same]
    have still : (⟨j,sign⟩ : Literal f.n).eval (mask s.val)=true := by
      simpa only [Literal.eval,preserved] using good
    rw [fails] at still
    cases still

theorem rejects_size {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k)
    (s : {s // s∈groups (k+1) (List.finRange f.n)}) (r : List (Literal f.n)) (hr : r∈f.clauses)
    (rejects : r.any (fun l => l.eval (mask s.val))=false) : k+1≤r.length := by
  have spec := (group_spec _ _ _).mp s.property
  have subset : s.val ⊆ r.map Literal.index := fun i h =>
    List.mem_map.mpr ⟨⟨i,false⟩,forced f truth s r hr rejects i h,rfl⟩
  simpa only [spec.2,List.length_map] using
    (spec.1.nodup (List.nodup_finRange _)).length_le_of_subset subset

theorem distinct_rejects {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k)
    (s t : {s // s∈groups (k+1) (List.finRange f.n)})
    (same : (rejectRow f truth s).val=(rejectRow f truth t).val) : s=t := by
  have sep (sa ta : {s // s∈groups (k+1) (List.finRange f.n)})
      (eq : (rejectRow f truth sa).val=(rejectRow f truth ta).val) : sa.val ⊆ ta.val := by
    intro i mem
    have into := forced f truth sa _ (rejectRow f truth sa).property.1 (rejectRow f truth sa).property.2 i mem
    rw [eq] at into
    by_cases bit : i∈ta.val
    · exact bit
    · have yes : (rejectRow f truth ta).val.any (fun l => l.eval (mask ta.val))=true :=
        List.any_eq_true.mpr ⟨⟨i,false⟩,into,by simp [Literal.eval,mask,bit]⟩
      rw [(rejectRow f truth ta).property.2] at yes
      cases yes
  have a := sep s t same
  have b := sep t s same.symm
  let all := List.finRange f.n
  have reconstruct (x : {s // s∈groups (k+1) all}) : (all.filter (mask x.val))=x.val := by
    have spec := (group_spec _ _ _).mp x.property
    have sub := filter_sublist spec.1 (mask x.val) (by intro i h; simp [mask,h])
    exact (sub.eq_of_length (mask_count x.val (spec.1.nodup (List.nodup_finRange _))).symm).symm
  apply Subtype.ext
  rw [←reconstruct s,←reconstruct t]
  have masks : mask s.val=mask t.val := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [mask,decide_eq_true_eq]
    exact ⟨fun h => a h,fun h => b h⟩
  rw [masks]

theorem many_wide_rows {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k) :
    SmallOnes.binomial f.n (k+1)≤(f.clauses.filter (fun r => decide (k+1≤r.length))).length := by
  let candidates := groups (k+1) (List.finRange f.n)
  let tape := candidates.attach.map (fun s => (rejectRow f truth s).val)
  have different : tape.Nodup := by
    have distinct := group_nodup (List.nodup_finRange f.n) (k+1)
    have original : (candidates.attach.map Subtype.val).Nodup := by simpa [candidates] using distinct
    have attached : candidates.attach.Nodup := (List.pairwise_map.mp original).imp (fun h eq => h (congrArg Subtype.val eq))
    exact attached.map _ (fun s t neq same => neq (distinct_rejects f truth s t same))
  have bound := different.length_le_of_subset (l₂:=f.clauses.filter (fun r => decide (k+1≤r.length))) (by
    intro row found
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp found
    let rejected := rejectRow f truth s
    exact List.mem_filter.mpr ⟨rejected.property.1,
      decide_eq_true (rejects_size f truth s _ rejected.property.1 rejected.property.2)⟩)
  simpa [tape,candidates,List.length_attach,group_count] using bound

theorem wide_rows_cost {A : Type} (rows : List (List A)) (d : Nat) :
    d*(rows.filter (fun r => decide (d≤r.length))).length≤(rows.map List.length).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    by_cases h : d≤row.length
    · simp only [List.filter_cons,decide_eq_true h,ite_true,List.map_cons,List.length_cons,
        List.sum_cons,Nat.mul_succ]
      omega
    · simp only [List.filter_cons,decide_eq_false_iff_not.mpr h,Bool.false_eq_true,ite_false,
        List.map_cons,List.sum_cons]
      omega

theorem size_lower {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k) :
    SmallOnes.binomial f.n (k+1)≤f.clauses.length ∧
    (k+1)*SmallOnes.binomial f.n (k+1)≤(f.clauses.map List.length).sum :=
  ⟨Nat.le_trans (many_wide_rows f truth) (List.length_filter_le _ _),
    Nat.le_trans (Nat.mul_le_mul_left _ (many_wide_rows f truth)) (wide_rows_cost f.clauses _)⟩

theorem width_lower {k : Nat} (f : CNF) (truth : ∀ w,f.Satisfied w ↔ selectedCount w≤k) (active : k<f.n) :
    k+1≤TightCoverCNF.width f := by
  have equal : (List.finRange f.n).filter (fun _ => true)=List.finRange f.n :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have many := (group_exists (fun _ : Fin f.n => true) (List.finRange f.n) (k+1)).mpr
    (by rw [equal,List.length_finRange]; exact active)
  obtain ⟨s,member,_⟩ := many
  let r := rejectRow f truth ⟨s,member⟩
  have wide := rejects_size f truth ⟨s,member⟩ _ r.property.1 r.property.2
  have bound := (ClauseCosts.width_le f.clauses (ClauseCosts.width f.clauses)).mp (Nat.le_refl _)
  exact Nat.le_trans wide (bound _ r.property.1)

end NPFormal.DeletionDirectOptimal
