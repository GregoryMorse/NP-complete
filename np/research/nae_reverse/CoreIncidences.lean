import NPFormal.MinimalCores
import NPFormal.UnitElimination

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CoreIncidences
open MinimalCores UnitElimination

/-- A Boolean constraint and a list of labels sufficient to evaluate it.
    Counting this list also allows syntactic support with repeated labels. -/
structure Row (V : Type) where
  support : List V
  holds : (V → Bool) → Bool
  congr : ∀ a b, (∀ v ∈ support, a v = b v) → holds a = holds b

def incidences {V : Type} (rows : List (Row V)) : List V := rows.flatMap Row.support

def Row.pin {V : Type} [DecidableEq V] (v : V) (b : Bool) (row : Row V) : Row V where
  support := row.support.filter (fun x => decide (x ≠ v))
  holds := fun w => row.holds (overwrite w v b)
  congr a c same := row.congr _ _ (by
    intro x hx
    by_cases h : x = v
    · simp [h]
    · simp [overwrite,h,same x (List.mem_filter.mpr ⟨hx,by simp [h]⟩)])

private theorem flat_pin {V : Type} [DecidableEq V] (v : V) (b : Bool) (rows : List (Row V)) :
    incidences (rows.map (Row.pin v b)) = (incidences rows).filter (fun x => decide (x ≠ v)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simpa [incidences,Row.pin,List.filter_append] using
      (congrArg (fun tail => (row.support.filter (fun x => decide (x ≠ v))) ++ tail) ih)

private theorem accepts_pin {V : Type} [DecidableEq V] (v : V) (b : Bool) (rows : List (Row V))
    (w : V → Bool) : accepts Row.holds (rows.map (Row.pin v b)) w =
      accepts Row.holds rows (overwrite w v b) := by
  simp [accepts,List.all_map,Function.comp_def,Row.pin]

private theorem insert_sat {V : Type} {row : Row V} {front rest : List (Row V)} {w : V → Bool}
    (hrow : row.holds w = true) (hrest : accepts Row.holds (front ++ rest) w = true) :
    accepts Row.holds (front ++ row :: rest) w = true := by
  simpa [accepts,List.all_append,hrow] using hrest

private theorem pin_minimal {V : Type} [DecidableEq V] (v : V) (b : Bool) (row : Row V)
    (front rest : List (Row V)) (minimal : Minimal Row.holds (front ++ row :: rest))
    (fires : ∀ w, row.holds (overwrite w v b) = true)
    (forced : ∀ w, row.holds w = true → w v = b) :
    Minimal Row.holds ((front ++ rest).map (Row.pin v b)) := by
  refine ⟨?_,?_⟩
  · intro w
    cases h : accepts Row.holds ((front ++ rest).map (Row.pin v b)) w
    · rfl
    · rw [accepts_pin] at h
      have sat := insert_sat (front := front) (rest := rest) (fires w) h
      exact False.elim (Bool.noConfusion (sat.symm.trans (minimal.1 _)))
  · intro small sub shorter
    obtain ⟨base, baseSub,rfl⟩ := List.sublist_map_iff.mp sub
    obtain ⟨left,right,rfl,hl,hr⟩ := List.sublist_append_iff.mp baseSub
    have withRow := hl.append (List.Sublist.cons_cons row hr)
    have shortWith : (left ++ row :: right).length < (front ++ row :: rest).length := by
      simp only [List.length_map,List.length_append,List.length_cons] at shorter ⊢
      omega
    obtain ⟨w, hw⟩ := minimal.2 _ withRow shortWith
    have values := List.all_eq_true.mp hw
    have atV := forced w (values _ (by simp))
    refine ⟨w,?_⟩
    rw [accepts_pin,← atV,overwrite_self]
    exact List.all_eq_true.mpr (fun x hx => values x (by
      rcases List.mem_append.mp hx with leftMem | rightMem
      · exact List.mem_append_left _ leftMem
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ rightMem)))

private theorem singleton_sat {V : Type} (row : Row V) (front rest : List (Row V))
    (large : 1 < (front ++ row :: rest).length) (minimal : Minimal Row.holds (front ++ row :: rest)) :
    ∃ w, row.holds w = true := by
  have sub : [row].Sublist (front ++ row :: rest) :=
    (List.cons_sublist_cons.mpr (List.nil_sublist rest)).trans (List.sublist_append_right front _)
  obtain ⟨w,hw⟩ := minimal.2 [row] sub large
  exact ⟨w,by simpa [accepts] using hw⟩

private theorem no_empty_support {V : Type} (row : Row V) (front rest : List (Row V))
    (large : 1 < (front ++ row :: rest).length) (minimal : Minimal Row.holds (front ++ row :: rest))
    (empty : row.support = []) : False := by
  obtain ⟨w,hw⟩ := singleton_sat row front rest large minimal
  refine no_universal_row Row.holds _ minimal row (by simp) (fun u => ?_)
  rw [row.congr u w (by simp [empty])]
  exact hw

theorem support_nonempty {V : Type} (rows : List (Row V)) (minimal : Minimal Row.holds rows)
    (large : 1 < rows.length) (row : Row V) (member : row ∈ rows) : row.support ≠ [] := by
  obtain ⟨front,rest,rfl,_⟩ := List.eq_append_cons_of_mem member
  exact no_empty_support row front rest large minimal

private theorem pin_data {V : Type} [DecidableEq V] (v : V) (row : Row V)
    (front rest : List (Row V)) (large : 1 < (front ++ row :: rest).length)
    (minimal : Minimal Row.holds (front ++ row :: rest)) (unit : row.support = [v]) :
    ∃ b, Minimal Row.holds ((front ++ rest).map (Row.pin v b)) ∧ v ∈ incidences (front ++ rest) := by
  obtain ⟨w,hw⟩ := singleton_sat row front rest large minimal
  let b := w v
  have fire (u : V → Bool) : row.holds (overwrite u v b) = true := by
    rw [row.congr _ w (by simp [unit,b])]
    exact hw
  have force (u : V → Bool) (hu : row.holds u = true) : u v = b := by
    by_cases eq : u v = b
    · exact eq
    · exfalso
      apply no_universal_row Row.holds _ minimal row (by simp)
      intro a
      by_cases same : a v = b
      · rw [row.congr a w (by simpa [unit,b] using same)]
        exact hw
      · have au : a v = u v := by
          cases av : a v <;> cases uv : u v <;> cases bv : b <;> simp_all
        rw [row.congr a u (by simpa [unit] using au)]
        exact hu
  refine ⟨b,pin_minimal v b row front rest minimal fire force,?_⟩
  apply Classical.byContradiction
  intro absent
  have sub := (List.Sublist.cons row (List.Sublist.refl rest)).append_left front
  have small : (front ++ rest).length < (front ++ row :: rest).length := by simp
  obtain ⟨before,accepted⟩ := minimal.2 (front ++ rest) sub small
  have unchanged : accepts Row.holds (front ++ rest) (overwrite before v b) = true := by
    apply List.all_eq_true.mpr
    intro r present
    rw [r.congr _ before (by
      intro h hit
      have different : h ≠ v := fun eq =>
        absent (List.mem_flatMap.mpr ⟨r,present,eq ▸ hit⟩)
      simp [overwrite,different])]
    exact List.all_eq_true.mp accepted _ present
  have completed := insert_sat (front := front) (rest := rest) (fire before) unchanged
  exact Bool.noConfusion (completed.symm.trans (minimal.1 _))

private theorem enough_when_wide {V : Type} (rows : List (Row V))
    (wide : ∀ r ∈ rows, 2 ≤ r.support.length) :
    2 * rows.length ≤ (incidences rows).length := by
  induction rows with
  | nil => simp [incidences]
  | cons row rest ih =>
    have first := wide row (by simp)
    have tail := ih (fun r hr => wide r (by simp [hr]))
    simp only [List.length_cons, incidences,List.flatMap_cons,List.length_append] at tail ⊢
    omega

/-- The incidence lower bound for arbitrary Boolean constraint relations.
    At equality every used helper has exactly two occurrences. -/
theorem minimum {V : Type} [DecidableEq V] (rows : List (Row V)) (minimal : Minimal Row.holds rows) :
    2 * (rows.length - 1) ≤ (incidences rows).length ∧
      ((incidences rows).length = 2 * (rows.length - 1) →
        (∀ v ∈ incidences rows, (incidences rows).count v = 2) ∧
        ∃ used : List V, used.Nodup ∧ used.length = rows.length - 1 ∧
          ∀ v, v ∈ used ↔ v ∈ incidences rows) := by
  classical
  have main : ∀ n (rows : List (Row V)), rows.length = n → Minimal Row.holds rows →
      2 * (rows.length - 1) ≤ (incidences rows).length ∧
        ((incidences rows).length = 2 * (rows.length - 1) →
          (∀ v ∈ incidences rows, (incidences rows).count v = 2) ∧
          ∃ used : List V, used.Nodup ∧ used.length = rows.length - 1 ∧
            ∀ v, v ∈ used ↔ v ∈ incidences rows) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro rows size minimal
      by_cases small : rows.length ≤ 1
      · have nilBudget : 2 * (rows.length - 1) = 0 := by omega
        refine ⟨by simp [nilBudget],fun equal => ?_⟩
        have empty := List.length_eq_zero_iff.mp (equal.trans nilBudget)
        refine ⟨by simp [empty],[],by simp,by simp [show rows.length - 1 = 0 by omega],by simp [empty]⟩
      by_cases wide : ∀ r ∈ rows, 2 ≤ r.support.length
      · have budget := enough_when_wide rows wide
        refine ⟨by omega,fun equal => ?_⟩
        omega
      obtain ⟨row,present,short⟩ : ∃ r ∈ rows, r.support.length < 2 := by
        apply Classical.byContradiction
        intro absent
        exact wide (fun r hr => Nat.le_of_not_gt (fun h => absent ⟨r,hr,h⟩))
      obtain ⟨front,rest,rfl,_⟩ := List.eq_append_cons_of_mem present
      have large : 1 < (front ++ row :: rest).length := by omega
      have unit : ∃ v, row.support = [v] := by
        cases h : row.support with
        | nil => exact False.elim (no_empty_support row front rest large minimal h)
        | cons v tail =>
          simp only [h,List.length_cons] at short
          exact ⟨v,by rw [List.length_eq_zero_iff.mp (by omega : tail.length = 0)]⟩
      obtain ⟨v,unit⟩ := unit
      obtain ⟨b,reduced,seen⟩ := pin_data v row front rest large minimal unit
      let remain := incidences (front ++ rest)
      let filt := fun x : V => decide (x ≠ v)
      have lengthReduced : ((front ++ rest).map (Row.pin v b)).length + 1 = n := by
        simp only [List.length_append,List.length_map,List.length_cons] at size ⊢
        omega
      obtain ⟨budget,equalCase⟩ := ih _ (by omega) _ rfl reduced
      have part : (incidences (front ++ row :: rest)).length = remain.length + 1 := by
        simp [incidences,remain,unit,List.flatMap_append]
        omega
      have decrease : (remain.filter filt).length < remain.length :=
        MinimalCores.filter_short filt remain ⟨v,seen,by simp [filt]⟩
      rw [flat_pin] at budget equalCase
      have budget' : 2 * (((front ++ rest).map (Row.pin v b)).length - 1) ≤
          (remain.filter filt).length := budget
      refine ⟨by omega,fun exactSize => ?_⟩
      have tight : (remain.filter filt).length =
          2 * (((front ++ rest).map (Row.pin v b)).length - 1) := by omega
      have splitCounts := List.length_eq_countP_add_countP (l := remain) filt
      have partition : (remain.filter filt).length + remain.count v = remain.length := by
        have test : (fun a => decide (¬filt a = true)) = (fun a => a == v) := by
          funext a
          by_cases h : a = v <;> simp [filt,h]
        rw [test,List.countP_eq_length_filter,List.countP_eq_length_filter,← List.count_eq_length_filter] at splitCounts
        exact splitCounts.symm
      obtain ⟨each,used,nd,usedSize,usedIff⟩ := equalCase tight
      refine ⟨?_,v :: used,?_,?_,?_⟩
      · intro x hit
        have fromRest (h : x ≠ v) : remain.count x = 2 := by
          have mem : x ∈ remain := by
            simpa [remain,incidences,unit,List.flatMap_append,h] using hit
          have keep : filt x = true := by simp [filt,h]
          have count := each x (List.mem_filter.mpr ⟨mem,keep⟩)
          change (remain.filter filt).count x = 2 at count
          rwa [List.count_filter keep] at count
        have countSplit : (incidences (front ++ row :: rest)).count x =
            remain.count x + if x = v then 1 else 0 := by
          by_cases xv : x = v
          · subst x
            simp [incidences,remain,unit,List.flatMap_append,List.count_append]
            omega
          · simp [incidences,remain,unit,List.flatMap_append,List.count_append,xv,Ne.symm xv]
        rw [countSplit]
        by_cases xv : x = v
        · subst x
          simp only [ite_true]
          omega
        · simp [xv,fromRest xv]
      · exact List.nodup_cons.mpr ⟨fun h => by
          have bad := (List.mem_filter.mp ((usedIff v).mp h)).2
          simp [filt] at bad,nd⟩
      · have delta : ((front ++ rest).map (Row.pin v b)).length + 1 =
            (front ++ row :: rest).length := by omega
        have positive : 0 < ((front ++ rest).map (Row.pin v b)).length := by omega
        change used.length + 1 = (front ++ row :: rest).length - 1
        omega
      · intro x
        by_cases h : x = v
        · subst x
          simp [incidences,unit,List.flatMap_append]
        · simp [usedIff,filt,remain,h,incidences,unit,List.flatMap_append]
  exact main rows.length rows rfl minimal

end NPFormal.CoreIncidences
