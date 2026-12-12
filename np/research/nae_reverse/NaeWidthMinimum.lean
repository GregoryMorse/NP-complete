import CoreIncidences

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeWidthMinimum
open GadgetSubstitution MinimalCores

abbrev Label (n : Nat) (H : Type) := Sum (Option (Fin n)) H
abbrev Input (n : Nat) := Fin n → Bool

def word {n : Nat} {H : Type} (x : Input n) (y : H → Bool) : Label n H → Bool :=
  Sum.elim (fun i => i.elim false x) y

def holds {n : Nat} {H : Type} (input : Input n) (row : List (Signed (Label n H)))
    (w : H → Bool) : Bool := rowTruth .nae (row.map (fun l => l.eval (word input w)))

/-- The source labels remain coordinates and the reference is pinned to false. -/
def realizes {n : Nat} {H : Type} (rows : Formula (Label n H)) : Prop :=
  ∀ input : Input n, (∃ i, input i = true) ↔ Sat (holds input) rows

def helper {n : Nat} {H : Type} : Label n H → Option H := Sum.elim (fun _ => none) some
private def boundary {n : Nat} {H : Type} : Label n H → Option (Option (Fin n)) :=
  Sum.elim some (fun _ => none)

def tape {n : Nat} {H : Type} (rows : Formula (Label n H)) : List (Label n H) :=
  rows.flatMap (fun row => row.map Signed.var)

private def coreRow {n : Nat} {H : Type} (row : List (Signed (Label n H))) : CoreIncidences.Row H where
  support := (row.map Signed.var).filterMap helper
  holds := holds (fun _ => false) row
  congr a b same := by
    unfold holds
    congr 1
    apply List.map_congr_left
    intro l mem
    have sameBit : word (fun _ => false) a l.var = word (fun _ => false) b l.var := by
      cases hv : l.var with
      | inl p => rfl
      | inr j =>
        exact same j (List.mem_filterMap.mpr ⟨l.var,List.mem_map.mpr ⟨l,mem,rfl⟩,by simp [helper,hv]⟩)
    simp [Signed.eval,sameBit]

private theorem core_accepts {n : Nat} {H : Type} (rows : Formula (Label n H)) (y : H → Bool) :
    accepts CoreIncidences.Row.holds (rows.map coreRow) y =
      accepts (holds (fun _ => false)) rows y := by
  simp [accepts,List.all_map,Function.comp_def,coreRow]

private theorem core_minimal {n : Nat} {H : Type} (rows : Formula (Label n H))
    (minimal : Minimal (holds (fun _ => false)) rows) :
    Minimal CoreIncidences.Row.holds (rows.map coreRow) := by
  refine ⟨fun y => (core_accepts rows y).trans (minimal.1 y),?_⟩
  intro small sub shorter
  obtain ⟨base,baseSub,rfl⟩ := List.sublist_map_iff.mp sub
  obtain ⟨y,hy⟩ := minimal.2 base baseSub (by simpa using shorter)
  exact ⟨y,(core_accepts base y).trans hy⟩

private theorem helpers_in_core {n : Nat} {H : Type} (rows : Formula (Label n H)) :
    CoreIncidences.incidences (rows.map coreRow) = (tape rows).filterMap helper := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simpa [CoreIncidences.incidences,tape,coreRow,List.filterMap_append] using
      (congrArg (fun tail => ((row.map Signed.var).filterMap helper) ++ tail) ih)

private theorem split_labels {n : Nat} {H : Type} (labels : List (Label n H)) :
    (labels.filterMap boundary).length + (labels.filterMap helper).length = labels.length := by
  induction labels with
  | nil => rfl
  | cons l rest ih =>
    cases l with
    | inl x =>
      change ((rest.filterMap boundary).length + 1) + (rest.filterMap helper).length = rest.length + 1
      omega
    | inr y =>
      change (rest.filterMap boundary).length + ((rest.filterMap helper).length + 1) = rest.length + 1
      omega

private theorem input_appears {n : Nat} {H : Type} (rows : Formula (Label n H))
    (bad : Unsat (holds (fun _ => false)) rows)
    (hot : ∀ i : Fin n, Sat (holds (fun j => decide (i = j))) rows) (i : Fin n) :
    Sum.inl (some i) ∈ tape rows := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨y,hy⟩ := hot i
  have accepted : accepts (holds (fun _ => false)) rows y = true := by
    apply List.all_eq_true.mpr
    intro row hr
    have same : holds (fun _ => false) row y = holds (fun j => decide (i = j)) row y := by
      unfold holds
      congr 1
      apply List.map_congr_left
      intro l hl
      have no : l.var ≠ Sum.inl (some i) := fun eq =>
        absent (List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨l,hl,eq⟩⟩)
      have sameBit : word (fun _ => false) y l.var = word (fun j => decide (i = j)) y l.var := by
        cases hv : l.var with
        | inr v => rfl
        | inl opt =>
          cases opt with
          | none => rfl
          | some j =>
            have notEq : i ≠ j := by intro eq; apply no; simp [hv,eq]
            simp [word,hv,notEq]
      simp [Signed.eval,sameBit]
    rw [same]
    exact List.all_eq_true.mp hy row hr
  have impossible := bad y
  rw [accepted] at impossible
  contradiction

private theorem reference_appears {n : Nat} {H : Type} (rows : Formula (Label n H))
    (bad : Unsat (holds (fun _ => false)) rows)
    (hot : Sat (holds (fun _ => true)) rows) : Sum.inl none ∈ tape rows := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨y,hy⟩ := hot
  have accepted : accepts (holds (fun _ => false)) rows (fun v => !y v) = true := by
    apply List.all_eq_true.mpr
    intro row hr
    have same :
        row.map (fun l => l.eval (word (fun _ => false) (fun v => !y v))) =
        (row.map (fun l => l.eval (word (fun _ => true) y))).map Bool.not := by
      rw [List.map_map]
      apply List.map_congr_left
      intro l hl
      have no : l.var ≠ Sum.inl none := fun eq =>
        absent (List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨l,hl,eq⟩⟩)
      have opposite : word (fun _ => false) (fun v => !y v) l.var =
          !word (fun _ => true) y l.var := by
        cases hv : l.var with
        | inr v => rfl
        | inl opt =>
          cases opt with
          | none => exact False.elim (no hv)
          | some j => rfl
      cases s : l.positive <;> simp [Signed.eval,s,opposite,Function.comp_def]
    unfold holds
    rw [same,nae_negated_values]
    exact List.all_eq_true.mp hy row hr
  have impossible := bad (fun v => !y v)
  rw [accepted] at impossible
  contradiction

private def boundaryLabels (n : Nat) : List (Option (Fin n)) := none :: (List.finRange n).map some

private theorem boundary_nodup (n : Nat) : (boundaryLabels n).Nodup := by
  have mapped : ((List.finRange n).map some).Nodup :=
    (List.nodup_finRange n).map some (fun a b ne eq => ne (Option.some.inj eq))
  simp [boundaryLabels,mapped]

private theorem boundary_cover {n : Nat} {H : Type} (rows : Formula (Label n H))
    (ports : ∀ i : Fin n, Sum.inl (some i) ∈ tape rows) (ref : Sum.inl none ∈ tape rows) :
    boundaryLabels n ⊆ (tape rows).filterMap boundary := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | other
  · exact List.mem_filterMap.mpr ⟨Sum.inl none,ref,rfl⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp other
    exact List.mem_filterMap.mpr ⟨Sum.inl (some i),ports i,rfl⟩

private theorem tape_budget {n : Nat} {H : Type} (rows : Formula (Label n H))
    (arity : ∀ row ∈ rows, row.length ≤ 3) : (tape rows).length ≤ 3 * rows.length := by
  induction rows with
  | nil => simp [tape]
  | cons row rest ih =>
    have head := arity row (by simp)
    have tail := ih (fun r hr => arity r (by simp [hr]))
    simp only [tape,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at tail ⊢
    omega

private theorem tape_sublist {n : Nat} {H : Type} {small large : Formula (Label n H)}
    (sub : small.Sublist large) : (tape small).Sublist (tape large) := by
  induction sub with
  | slnil => exact List.nil_sublist _
  | cons row _ ih =>
    exact ih.trans (List.sublist_append_right (row.map Signed.var) _)
  | cons_cons row _ ih => exact ih.append_left (row.map Signed.var)

private theorem zero_core {n : Nat} {H : Type} (positive : 0 < n) (rows : Formula (Label n H))
    (good : realizes rows) :
    ∃ core, core.Sublist rows ∧ Minimal (holds (fun _ => false)) core ∧
      boundaryLabels n ⊆ (tape core).filterMap boundary := by
  have bad : Unsat (holds (fun _ => false)) rows :=
    (unsat_iff_not_sat _ _).mpr (fun sat => by
      obtain ⟨i,h⟩ := (good (fun _ => false)).mpr sat
      contradiction)
  obtain ⟨core,sub,minimal⟩ := MinimalCores.extract _ _ bad
  refine ⟨core,sub,minimal,boundary_cover core ?_ ?_⟩
  · intro i
    apply input_appears core minimal.1 _ i
    intro j
    exact sat_sublist _ sub ((good _).mp ⟨j,by simp⟩)
  · exact reference_appears core minimal.1
      (sat_sublist _ sub ((good _).mp ⟨⟨0,positive⟩,rfl⟩))

/-- Any signed NAE realization of OR keeps at least k−1 rows and 3(k−1)
    occurrences. The target can use any helper type and rows of width at most three. -/
theorem decision_lower_bound {n : Nat} {H : Type} [DecidableEq H] (positive : 0 < n)
    (rows : Formula (Label n H)) (arity : ∀ row ∈ rows, row.length ≤ 3)
    (good : realizes rows) :
    n - 1 ≤ rows.length ∧ 3 * (n - 1) ≤ (tape rows).length := by
  obtain ⟨core,sub,minimal,cover⟩ := zero_core positive rows good
  have ports : n + 1 ≤ ((tape core).filterMap boundary).length := by
    simpa [boundaryLabels] using (boundary_nodup n).length_le_of_subset cover
  have ineq := (CoreIncidences.minimum _ (core_minimal core minimal)).1
  rw [helpers_in_core,List.length_map] at ineq
  have mass := split_labels (tape core)
  have cap := tape_budget core (fun r hr => arity r (sub.subset hr))
  have count := sub.length_le
  have nonzero : 0 < core.length := by
    have nonempty := MinimalCores.nonempty _ _ minimal.1
    cases core <;> simp_all
  have tapeLe := (tape_sublist sub).length_le
  omega

/-- At the decision optimum exactly k−2 helpers occur and each occurs twice. -/
theorem helper_support_at_minimum {n : Nat} {H : Type} [DecidableEq H] (wide : 2 ≤ n)
    (rows : Formula (Label n H)) (arity : ∀ row ∈ rows, row.length ≤ 3)
    (good : realizes rows) (opt : rows.length = n - 1) :
    (∀ h ∈ (tape rows).filterMap helper, ((tape rows).filterMap helper).count h = 2) ∧
      ∃ used : List H, used.Nodup ∧ used.length = n - 2 ∧
        ∀ h, h ∈ used ↔ h ∈ (tape rows).filterMap helper := by
  obtain ⟨core,sub,minimal,cover⟩ := zero_core (by omega : 0 < n) rows good
  have ports : n + 1 ≤ ((tape core).filterMap boundary).length := by
    simpa [boundaryLabels] using (boundary_nodup n).length_le_of_subset cover
  have bounds := CoreIncidences.minimum _ (core_minimal core minimal)
  rw [helpers_in_core,List.length_map] at bounds
  have mass := split_labels (tape core)
  have cap := tape_budget core (fun r hr => arity r (sub.subset hr))
  have count := sub.length_le
  have nonzero : 0 < core.length := by
    have nonempty := MinimalCores.nonempty _ _ minimal.1
    cases core <;> simp_all
  have equal : core.length = rows.length := by omega
  have tight : ((tape core).filterMap helper).length = 2 * (core.length - 1) := by omega
  rw [← sub.eq_of_length equal]
  obtain ⟨paired,used,nodup,length,defined⟩ := bounds.2 tight
  exact ⟨paired,used,nodup,by omega,defined⟩

theorem finite_helpers_at_minimum {n h : Nat} (wide : 2 ≤ n)
    (rows : Formula (Label n (Fin h))) (arity : ∀ row ∈ rows, row.length ≤ 3)
    (good : realizes rows) (opt : rows.length = n - 1) : n - 2 ≤ h := by
  obtain ⟨used,nodup,length,_⟩ := (helper_support_at_minimum wide rows arity good opt).2
  have fits : used ⊆ List.finRange h := fun _ _ => List.mem_finRange _
  simpa [length] using nodup.length_le_of_subset fits

private theorem cover_perm {V : Type} [DecidableEq V] (required written : List V)
    (distinct : required.Nodup) (cover : required ⊆ written) (size : written.length = required.length) :
    written.Perm required := by
  induction required generalizing written with
  | nil =>
    have empty : written = [] := List.length_eq_zero_iff.mp size
    rw [empty]
  | cons a rest ih =>
    have aMem : a ∈ written := cover (by simp)
    have split := List.perm_cons_erase aMem
    have nd := List.nodup_cons.mp distinct
    have sub : rest ⊆ written.erase a := by
      intro b hb
      have ne : b ≠ a := fun eq => nd.1 (eq ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (cover (by simp [hb]))
    have same := split.length_eq
    have tailSize : (written.erase a).length = rest.length := by
      simp only [List.length_cons] at same size
      omega
    exact split.trans (List.Perm.cons a (ih _ nd.2 sub tailSize))

private def nonInputCost {n : Nat} {H : Type} (labels : List (Label n H)) : Nat :=
  (labels.filterMap helper).length + (labels.filterMap boundary).count none

private theorem cost_append {n : Nat} {H : Type} (a b : List (Label n H)) :
    nonInputCost (a ++ b) = nonInputCost a + nonInputCost b := by
  simp only [nonInputCost,List.filterMap_append,List.length_append,List.count_append]
  omega

private theorem score_budget {n : Nat} {H : Type} (rows : Formula (Label n H))
    (enough : ∀ row ∈ rows, 2 ≤ nonInputCost (row.map Signed.var)) :
    2 * rows.length ≤ nonInputCost (tape rows) := by
  induction rows with
  | nil => simp [nonInputCost,tape]
  | cons row rest ih =>
    have head := enough row (by simp)
    have tail := ih (fun r hr => enough r (by simp [hr]))
    change 2 * (rest.length + 1) ≤ nonInputCost (row.map Signed.var ++ tape rest)
    rw [cost_append]
    omega

private theorem tight_tape {n : Nat} {H : Type} [DecidableEq H] (wide : 2 ≤ n)
    (rows : Formula (Label n H)) (arity : ∀ row ∈ rows, row.length ≤ 3)
    (good : realizes rows) (opt : rows.length = n - 1) :
    Minimal (holds (fun _ => false)) rows ∧
      ((tape rows).filterMap boundary).Perm (boundaryLabels n) ∧
      ((tape rows).filterMap helper).length = 2 * (rows.length - 1) ∧
      (tape rows).length = 3 * rows.length := by
  obtain ⟨core,sub,minimal,cover⟩ := zero_core (by omega : 0 < n) rows good
  have ports : n + 1 ≤ ((tape core).filterMap boundary).length := by
    simpa [boundaryLabels] using (boundary_nodup n).length_le_of_subset cover
  have bound := (CoreIncidences.minimum _ (core_minimal core minimal)).1
  rw [helpers_in_core,List.length_map] at bound
  have mass := split_labels (tape core)
  have cap := tape_budget core (fun r hr => arity r (sub.subset hr))
  have count := sub.length_le
  have nonzero : 0 < core.length := by
    have nonempty := MinimalCores.nonempty _ _ minimal.1
    cases core <;> simp_all
  have equal : core.length = rows.length := by omega
  have pinned : ((tape core).filterMap boundary).length = (boundaryLabels n).length := by
    simp only [boundaryLabels,List.length_cons,List.length_map,List.length_finRange]
    omega
  rw [← sub.eq_of_length equal]
  exact ⟨minimal,cover_perm _ _ (boundary_nodup n) cover pinned,by omega,by omega⟩

/-- At the decision minimum for k ≥ 3 there is a triple with just one
    helper and no reference. Each retained label occurs exactly once overall. -/
theorem leaf_at_minimum {n : Nat} {H : Type} [DecidableEq H] (wide : 3 ≤ n)
    (rows : Formula (Label n H)) (arity : ∀ row ∈ rows, row.length ≤ 3)
    (good : realizes rows) (opt : rows.length = n - 1) :
    ((tape rows).filterMap boundary).Nodup ∧
      ∃ row ∈ rows, row.length = 3 ∧
        (∃ h : H, (row.map Signed.var).filterMap helper = [h]) ∧ Sum.inl none ∉ row.map Signed.var := by
  obtain ⟨minimal,perm,helpers,full⟩ := tight_tape (by omega) rows arity good opt
  have ref : ((tape rows).filterMap boundary).count none = 1 := by
    have zero : ((List.finRange n).map some).count none = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    simpa [boundaryLabels,zero] using perm.count_eq none
  have cost : nonInputCost (tape rows) = 2 * (rows.length - 1) + 1 := by
    simp [nonInputCost,helpers,ref]
  have big : 1 < rows.length := by omega
  have selected : ∃ row ∈ rows, nonInputCost (row.map Signed.var) < 2 := by
    apply Classical.byContradiction
    intro absent
    have excess := score_budget rows (fun row mem =>
      Nat.le_of_not_gt (fun h => absent ⟨row,mem,h⟩))
    omega
  obtain ⟨row,mem,score⟩ := selected
  have visible := CoreIncidences.support_nonempty _ (core_minimal rows minimal) (by simpa using big)
    (coreRow row) (List.mem_map.mpr ⟨row,mem,rfl⟩)
  have someHelper : 0 < ((row.map Signed.var).filterMap helper).length := by
    exact List.length_pos_iff.mpr visible
  have oneHelper : ((row.map Signed.var).filterMap helper).length = 1 := by
    unfold nonInputCost at score
    omega
  have present : ∃ h : H, (row.map Signed.var).filterMap helper = [h] := by
    cases layout : (row.map Signed.var).filterMap helper with
    | nil => simp [layout] at oneHelper
    | cons h tail =>
      have empty := List.length_eq_zero_iff.mp (by simpa [layout] using oneHelper : tail.length = 0)
      exact ⟨h,by rw [empty]⟩
  have noRef : Sum.inl none ∉ row.map Signed.var := by
    intro seen
    have member : none ∈ (row.map Signed.var).filterMap boundary :=
      List.mem_filterMap.mpr ⟨Sum.inl none,seen,rfl⟩
    have refPositive := List.count_pos_iff.mpr member
    unfold nonInputCost at score
    omega
  have width : row.length = 3 := by
    have head := arity row mem
    obtain ⟨front,rest,rfl,_⟩ := List.eq_append_cons_of_mem mem
    have frontBound := tape_budget front (fun r hr => arity r (List.mem_append_left _ hr))
    have restBound := tape_budget rest (fun r hr => arity r (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
    simp only [tape,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_map] at frontBound restBound full
    omega
  exact ⟨(boundary_nodup n).perm perm.symm,row,mem,width,present,noRef⟩

private def triple (a b c : Bool) : Bool := rowTruth .nae [a,b,c]

/-- Evaluate the signed split chain with its private bits in allocation order. -/
def chain (a b : Bool) : List Bool → List Bool → Bool
  | [c],[] => triple a b c
  | c :: d :: rest,z :: zs => triple a b z && chain (!z) c (d :: rest) zs
  | _,_ => false

theorem split_step (a b c : Bool) (tail : List Bool) :
    rowTruth .nae (a :: b :: c :: tail) = true ↔
      ∃ z, triple a b z = true ∧ rowTruth .nae ((!z) :: c :: tail) = true := by
  rw [Bool.exists_bool]
  cases a <;> cases b <;> cases c <;>
    simp [triple,rowTruth,List.any_cons]

/-- An NAE row of width s ≥ 3 splits into s−2 triples using s−3 private bits.
    Setting its final input to false gives the OR decision construction. -/
theorem chain_attains (a b : Bool) (rest : List Bool) (nonempty : rest ≠ []) :
    rowTruth .nae (a :: b :: rest) = true ↔
      ∃ helpers, helpers.length + 1 = rest.length ∧ chain a b rest helpers = true := by
  induction rest generalizing a b with
  | nil => contradiction
  | cons c tail ih =>
    cases tail with
    | nil =>
      constructor
      · intro h
        exact ⟨[],rfl,h⟩
      · rintro ⟨helpers,length,accepted⟩
        have empty : helpers = [] := List.length_eq_zero_iff.mp (by simpa using length)
        simpa [empty,chain,triple] using accepted
    | cons d more =>
      rw [split_step]
      constructor
      · rintro ⟨z,first,last⟩
        obtain ⟨helpers,length,accepted⟩ := (ih (!z) c (by simp)).mp last
        refine ⟨z :: helpers,?_ ,?_⟩
        · simp only [List.length_cons] at length ⊢
          omega
        · simp [chain,first,accepted]
      · rintro ⟨helpers,length,accepted⟩
        cases helpers with
        | nil => simp at length
        | cons z zs =>
          obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp accepted
          exact ⟨z,first,(ih (!z) c (by simp)).mpr ⟨zs,by simpa using length,last⟩⟩

theorem or_chain_attains (a b : Bool) (rest : List Bool) :
    (a :: b :: rest).any id = true ↔
      ∃ helpers, helpers.length = rest.length ∧ chain a b (rest ++ [false]) helpers = true := by
  have h := chain_attains a b (rest ++ [false]) (by simp)
  have same :
      rowTruth .nae (a :: b :: (rest ++ [false])) = (a :: b :: rest).any id := by
    change rowTruth .nae ((a :: b :: rest) ++ [false]) = (a :: b :: rest).any id
    simp [rowTruth,List.any_append]
  simpa [same] using h

/-- Local witness counts when two input literals appear only in one row. -/
def leafCount {W : Type} (worlds : List W) (rest : W → Bool) (phase : W → Bool)
    (a b : Bool) : Nat := ((worlds.filter rest).filter (fun w => triple a b (phase w))).length

theorem leaf_count_adds {W : Type} (worlds : List W) (rest phase : W → Bool) :
    leafCount worlds rest phase false true =
        leafCount worlds rest phase false false + leafCount worlds rest phase true true ∧
    leafCount worlds rest phase true false = leafCount worlds rest phase false true := by
  have split := CountCubes.filter_complement (worlds.filter rest) phase
  constructor
  · simpa [leafCount,triple,rowTruth] using split.symm
  · simp [leafCount,triple,rowTruth]

theorem leaf_forbids_uniform {W : Type} (worlds : List W) (rest phase : W → Bool) (factor : Nat)
    (positive : 0 < factor)
    (zero : leafCount worlds rest phase false false = factor)
    (one : leafCount worlds rest phase true true = factor)
    (mixed : leafCount worlds rest phase false true = factor) : False := by
  have sum := (leaf_count_adds worlds rest phase).1
  omega

private theorem split_leaf_row {n : Nat} {H : Type} (row : List (Signed (Label n H)))
    (width : row.length = 3) (h : H) (single : (row.map Signed.var).filterMap helper = [h])
    (noRef : Sum.inl none ∉ row.map Signed.var) :
    ∃ a b c : Signed (Label n H), ∃ i j : Fin n,
      row.Perm [a,b,c] ∧ a.var = Sum.inl (some i) ∧ b.var = Sum.inl (some j) ∧ c.var = Sum.inr h := by
  have hit : h ∈ (row.map Signed.var).filterMap helper := by simp [single]
  obtain ⟨label,labelMem,selected⟩ := List.mem_filterMap.mp hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp labelMem
  have var : c.var = Sum.inr h := by cases hv : c.var <;> simp_all [helper]
  obtain ⟨front,back,layout,_⟩ := List.eq_append_cons_of_mem hc
  have rotate : row.Perm (c :: (front ++ back)) := by rw [layout]; exact List.perm_middle
  have remainLength : (front ++ back).length = 2 := by
    have l := rotate.length_eq
    simp only [width,List.length_cons] at l
    omega
  have count := ((rotate.map Signed.var).filterMap helper).length_eq
  have noHelper : ((front ++ back).map Signed.var).filterMap helper = [] := by
    apply List.length_eq_zero_iff.mp
    rw [single,List.map_cons,List.filterMap_cons_some selected] at count
    simp only [List.length_cons,List.length_nil] at count
    omega
  have port (l : Signed (Label n H)) (mem : l ∈ front ++ back) :
      ∃ i : Fin n, l.var = Sum.inl (some i) := by
    have notRef : l.var ≠ Sum.inl none := fun eq =>
      noRef (List.mem_map.mpr ⟨l,rotate.mem_iff.mpr (List.mem_cons_of_mem _ mem),eq⟩)
    have notHelper := List.forall_none_of_filterMap_eq_nil noHelper _ (List.mem_map.mpr ⟨l,mem,rfl⟩)
    cases v : l.var with
    | inl x =>
      cases x with
      | none => exact False.elim (notRef v)
      | some i => exact ⟨i,rfl⟩
    | inr x => simp [v,helper] at notHelper
  obtain ⟨a,b,two⟩ : ∃ a b, front ++ back = [a,b] :=
    ⟨(front ++ back)[0]'(by omega),(front ++ back)[1]'(by omega),List.eq_getElem_of_length_eq_two _ remainLength⟩
  obtain ⟨i,hi⟩ := port a (by simp [two])
  obtain ⟨j,hj⟩ := port b (by simp [two])
  rw [two] at rotate
  exact ⟨a,b,c,i,j,rotate.trans (List.perm_append_singleton c [a,b]).symm,hi,hj,var⟩

private theorem same_row {n : Nat} {H : Type} (x : Input n) (y : H → Bool)
    {a b : List (Signed (Label n H))} (perm : a.Perm b) : holds x a y = holds x b y := by
  have mapPerm := perm.map (fun l => l.eval (word x y))
  simp only [holds,rowTruth,mapPerm.any_eq]

def fiberCount {n : Nat} {H : Type} (worlds : List (H → Bool)) (rows : Formula (Label n H))
    (x : Input n) : Nat := (worlds.filter (accepts (holds x) rows)).length

/-- Every decision-optimal layout has nonuniform positive fibers for k ≥ 3.
    The conclusion holds for any choice of helper-world enumeration. -/
theorem no_uniform_at_decision_minimum {n : Nat} {H : Type} [DecidableEq H] (wide : 3 ≤ n)
    (rows : Formula (Label n H)) (arity : ∀ row ∈ rows, row.length ≤ 3) (good : realizes rows)
    (opt : rows.length = n - 1) (worlds : List (H → Bool)) (factor : Nat) (positive : 0 < factor)
    (uniform : ∀ x : Input n, (∃ i, x i = true) → fiberCount worlds rows x = factor) : False := by
  obtain ⟨unique,row,member,width,⟨h,one⟩,noRef⟩ := leaf_at_minimum wide rows arity good opt
  obtain ⟨front,back,layout,_⟩ := List.eq_append_cons_of_mem member
  let rest := front ++ back
  have rotate : rows.Perm (row :: rest) := by rw [layout]; exact List.perm_middle
  obtain ⟨a,b,c,i,j,leaf,ai,bj,ch⟩ := split_leaf_row row width h one noRef
  have restPorts := ((rotate.flatMap_right (fun r => r.map Signed.var)).filterMap boundary).nodup_iff.mp unique
  have leafPorts : ((row.map Signed.var).filterMap boundary).Perm [some i,some j] := by
    have p := (leaf.map Signed.var).filterMap boundary
    change ((row.map Signed.var).filterMap boundary).Perm ([a.var,b.var,c.var].filterMap boundary) at p
    rwa [ai,bj,ch] at p
  have pins : (some i :: some j :: (tape rest).filterMap boundary).Nodup := by
    change ((tape (row :: rest)).filterMap boundary).Nodup at restPorts
    change ((row.map Signed.var ++ tape rest).filterMap boundary).Nodup at restPorts
    rw [List.filterMap_append] at restPorts
    exact restPorts.perm (leafPorts.append_right _)
  have notI := (List.nodup_cons.mp pins).1
  have notJ := (List.nodup_cons.mp (List.nodup_cons.mp pins).2).1
  have separate : i ≠ j := fun eq => notI (by simp [eq])
  have other : ∃ s : Fin n, s ≠ i ∧ s ≠ j := by
    apply Classical.byContradiction
    intro none
    have subset : List.finRange n ⊆ [i,j] := by
      intro s _
      by_cases ei : s = i
      · simp [ei]
      by_cases ej : s = j
      · simp [ej]
      exact False.elim (none ⟨s,ei,ej⟩)
    have short := (List.nodup_finRange n).length_le_of_subset subset
    simp at short
    omega
  obtain ⟨outside,offI,offJ⟩ := other
  let profile (p q : Bool) : Input n := fun u =>
    if u = i then (if a.positive then p else !p)
    else if u = j then (if b.positive then q else !q) else true
  let phase (w : H → Bool) := c.eval (word (fun _ => true) w)
  let body := accepts (holds (fun _ => true)) rest
  have outsideTrue (p q : Bool) : (profile p q) outside = true := by simp [profile,offI,offJ]
  have untouched (p q : Bool) (r : List (Signed (Label n H))) (hr : r ∈ rest) (w : H → Bool) :
      holds (profile p q) r w = holds (fun _ => true) r w := by
    unfold holds
    congr 1
    apply List.map_congr_left
    intro l hl
    have same : word (profile p q) w l.var = word (fun _ => true) w l.var := by
      cases lv : l.var with
      | inr v => rfl
      | inl x =>
        cases x with
        | none => rfl
        | some s =>
          have mem : some s ∈ (tape rest).filterMap boundary :=
            List.mem_filterMap.mpr ⟨l.var,
              List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨l,hl,rfl⟩⟩,by simp [boundary,lv]⟩
          have differentI : s ≠ i := fun eq => notI (List.mem_cons_of_mem _ (eq ▸ mem))
          have differentJ : s ≠ j := fun eq => notJ (eq ▸ mem)
          simp [word,profile,differentI,differentJ]
    simp [Signed.eval,same]
  have equalCount (p q : Bool) : fiberCount worlds rows (profile p q) = leafCount worlds body phase p q := by
    unfold fiberCount leafCount
    apply congrArg List.length
    rw [List.filter_filter]
    apply List.filter_congr
    intro w _
    have region : accepts (holds (profile p q)) rest w = body w := by
      unfold body accepts
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro all r mem
        rw [← untouched p q r mem w]
        exact all r mem
      · intro all r mem
        rw [untouched p q r mem w]
        exact all r mem
    have wordA : a.eval (word (profile p q) w) = p := by
      cases sa : a.positive <;> cases p <;> simp [Signed.eval,ai,word,profile,sa]
    have wordB : b.eval (word (profile p q) w) = q := by
      cases sb : b.positive <;> cases q <;> simp [Signed.eval,bj,word,profile,sb,separate.symm]
    have wordC : c.eval (word (profile p q) w) = phase w := by simp [Signed.eval,ch,word,phase]
    have r := rotate.all_eq (f := fun row => holds (profile p q) row w)
    rw [show accepts (holds (profile p q)) rows w = _ from r]
    change (holds (profile p q) row w && accepts (holds (profile p q)) rest w) = _
    rw [same_row (profile p q) w leaf,region]
    simp [holds,wordA,wordB,wordC,triple,Bool.and_comm]
  apply leaf_forbids_uniform worlds body phase factor positive
  all_goals rw [← equalCount]; exact uniform _ ⟨outside,outsideTrue _ _⟩

theorem uniform_lower_bound {n h : Nat} (wide : 3 ≤ n)
    (rows : Formula (Label n (Fin h))) (arity : ∀ row ∈ rows, row.length ≤ 3) (good : realizes rows)
    (factor : Nat) (positive : 0 < factor)
    (uniform : ∀ x : Input n, (∃ i, x i = true) →
      fiberCount (CanonicalColumns.columns h).values rows x = factor) : n ≤ rows.length := by
  have lower := (decision_lower_bound (by omega : 0 < n) rows arity good).1
  by_cases enough : n ≤ rows.length
  · exact enough
  · exact False.elim
      (no_uniform_at_decision_minimum wide rows arity good (by omega) _ factor positive uniform)

end NPFormal.NaeWidthMinimum
