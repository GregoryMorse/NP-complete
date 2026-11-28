import Std

/-! A proof-producing finite cover search may be untrusted. This checker
validates its include/exclude tree, unsupported rows and cardinality bounds.
Both constraint and occurrence budgets are explicit. No cutoff is a proof. -/

namespace NPFormal.CoverChecker

abbrev Kills := Nat → Nat → Bool
abbrev Weight := Nat → Nat

def cost (weight : Weight) (xs : List Nat) : Nat := (xs.map weight).sum

def Feasible (kill : Kills) (weight : Weight) (pool : List Nat)
    (slots room : Nat) (rows chosen : List Nat) : Prop :=
  chosen.length ≤ slots ∧ cost weight chosen ≤ room ∧
  (∀ c ∈ chosen, c ∈ pool) ∧ ∀ u ∈ rows, ∃ c ∈ chosen, kill c u = true

def remove (c : Nat) (xs : List Nat) : List Nat := xs.filter (fun d => d != c)
def residual (kill : Kills) (c : Nat) (rows : List Nat) : List Nat :=
  rows.filter (fun u => !(kill c u))

theorem mem_remove (c d : Nat) (xs : List Nat) :
    d ∈ remove c xs ↔ d ∈ xs ∧ d ≠ c := by simp [remove]

theorem remove_length_lt {c : Nat} {xs : List Nat} (h : c ∈ xs) :
    (remove c xs).length < xs.length := by
  have le := List.length_filter_le (fun d => d != c) xs
  have ne : (remove c xs).length ≠ xs.length := by
    intro he
    have all := List.length_filter_eq_length_iff.mp he
    have hc := all c h
    simp at hc
  dsimp only [remove] at ne ⊢
  omega

theorem cost_remove_le (weight : Weight) (c : Nat) (xs : List Nat) :
    cost weight (remove c xs) ≤ cost weight xs := by
  induction xs with
  | nil => simp [cost,remove]
  | cons a xs ih =>
    by_cases h : a = c
    · subst a; simp [cost,remove] at *; omega
    · simp [cost,remove,h] at *; omega

theorem cost_remove_selected {c : Nat} {xs : List Nat} (weight : Weight) (h : c ∈ xs) :
    cost weight (remove c xs) + weight c ≤ cost weight xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = c
    · subst a
      have le := cost_remove_le weight c xs
      simp [cost,remove] at *
      omega
    · have ht : c ∈ xs := by simpa [ha,Ne.symm ha] using h
      have hi := ih ht
      simp [cost,remove,ha] at *
      omega

theorem exclude_selected {kill : Kills} {weight : Weight} {pool rows chosen : List Nat}
    {slots room c : Nat} (h : Feasible kill weight pool slots room rows chosen)
    (hc : c ∉ chosen) : Feasible kill weight (remove c pool) slots room rows chosen := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  intro d hd
  exact (mem_remove c d pool).mpr ⟨h.2.2.1 d hd,fun he => hc (he ▸ hd)⟩

theorem include_selected {kill : Kills} {weight : Weight} {pool rows chosen : List Nat}
    {slots room c : Nat} (h : Feasible kill weight pool slots room rows chosen)
    (hc : c ∈ chosen) :
    0 < slots ∧ weight c ≤ room ∧ Feasible kill weight (remove c pool)
      (slots-1) (room-weight c) (residual kill c rows) (remove c chosen) := by
  have hl := remove_length_lt hc
  have hw := cost_remove_selected weight hc
  have hb := h.1
  have hr := h.2.1
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · intro d hd
    obtain ⟨hm,hn⟩ := (mem_remove c d chosen).mp hd
    exact (mem_remove c d pool).mpr ⟨h.2.2.1 d hm,hn⟩
  · intro u hu
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hu
    obtain ⟨d,hd,hk⟩ := h.2.2.2 u hm
    refine ⟨d,(mem_remove c d chosen).mpr ⟨hd,?_⟩,hk⟩
    intro he
    subst d
    simp [hk] at hn

def covered (kill : Kills) (chosen rows : List Nat) : Nat :=
  (rows.filter (fun u => chosen.any (fun c => kill c u))).length

theorem covered_cons_le (kill : Kills) (c : Nat) (xs rows : List Nat) :
    covered kill (c::xs) rows ≤ (rows.filter (kill c)).length + covered kill xs rows := by
  induction rows with
  | nil => simp [covered]
  | cons u us ih =>
    cases hk : kill c u <;> cases hx : xs.any (fun d => kill d u) <;>
      simp [covered,hk,hx] at * <;> omega

theorem coverage_capacity (kill : Kills) (pool rows chosen : List Nat) (bound : Nat)
    (members : ∀ c ∈ chosen, c ∈ pool)
    (capacity : ∀ c ∈ pool, (rows.filter (kill c)).length ≤ bound) :
    covered kill chosen rows ≤ chosen.length * bound := by
  induction chosen with
  | nil => simp [covered]
  | cons c xs ih =>
    have hc := capacity c (members c (by simp))
    have hi := ih (fun d hd => members d (by simp [hd]))
    have hu := covered_cons_le kill c xs rows
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem feasible_capacity {kill : Kills} {weight : Weight} {pool rows chosen : List Nat}
    {slots room bound : Nat} (h : Feasible kill weight pool slots room rows chosen)
    (capacity : ∀ c ∈ pool, (rows.filter (kill c)).length ≤ bound) :
    rows.length ≤ slots * bound := by
  have hc := coverage_capacity kill pool rows chosen bound h.2.2.1 capacity
  have he : covered kill chosen rows = rows.length := by
    unfold covered
    rw [List.filter_eq_self.mpr]
    intro u hu
    obtain ⟨c,hm,hk⟩ := h.2.2.2 u hu
    exact List.any_eq_true.mpr ⟨c,hm,hk⟩
  rw [he] at hc
  exact Nat.le_trans hc (Nat.mul_le_mul_right bound h.1)

inductive Trace where
  | exhausted
  | missing (row : Nat)
  | capacity (maximum : Nat)
  | split (constraint : Nat) (included excluded : Trace)
  deriving Repr

def check (kill : Kills) (weight : Weight) (pool : List Nat)
    (slots room : Nat) (rows : List Nat) : Trace → Bool
  | .exhausted => decide (slots = 0 ∧ rows ≠ [])
  | .missing u => rows.contains u && pool.all (fun c => !kill c u || decide (room < weight c))
  | .capacity maximum => decide (slots * maximum < rows.length) &&
      pool.all (fun c => decide ((rows.filter (kill c)).length ≤ maximum))
  | .split c included excluded =>
      pool.contains c && check kill weight (remove c pool) slots room rows excluded &&
      (if 0 < slots ∧ weight c ≤ room then
        check kill weight (remove c pool) (slots-1) (room-weight c)
          (residual kill c rows) included else true)

/-- Every accepted trace excludes every formula inside both budgets. -/
theorem check_sound (kill : Kills) (weight : Weight) (trace : Trace) :
    ∀ pool slots room rows, check kill weight pool slots room rows trace = true →
      ∀ chosen, ¬ Feasible kill weight pool slots room rows chosen := by
  induction trace with
  | exhausted =>
    intro pool slots room rows ht chosen h
    have hh : slots = 0 ∧ rows ≠ [] := by simpa [check] using ht
    have hb := h.1
    have hx : chosen = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil rows hh.2
    obtain ⟨c,hc,_⟩ := h.2.2.2 u hu
    simp [hx] at hc
  | missing u =>
    intro pool slots room rows ht chosen h
    have hh : u ∈ rows ∧ ∀ c ∈ pool, !kill c u || decide (room < weight c) = true := by
      simpa [check,List.all_eq_true] using ht
    obtain ⟨c,hc,hk⟩ := h.2.2.2 u hh.1
    have hb := hh.2 c (h.2.2.1 c hc)
    have hw := cost_remove_selected weight hc
    have hr := h.2.1
    simp [hk] at hb
    omega
  | capacity maximum =>
    intro pool slots room rows ht chosen h
    have hh : slots * maximum < rows.length ∧
        ∀ c ∈ pool, (rows.filter (kill c)).length ≤ maximum := by
      simpa [check,List.all_eq_true] using ht
    have hl := feasible_capacity h hh.2
    omega
  | split c included excluded ihIn ihOut =>
    intro pool slots room rows ht chosen h
    have hh : c ∈ pool ∧ check kill weight (remove c pool) slots room rows excluded = true ∧
        (if 0 < slots ∧ weight c ≤ room then
          check kill weight (remove c pool) (slots-1) (room-weight c)
            (residual kill c rows) included else true) = true := by
      simpa [check,Bool.and_assoc] using ht
    by_cases hc : c ∈ chosen
    · obtain ⟨hs,hw,hi⟩ := include_selected h hc
      have htIn : check kill weight (remove c pool) (slots-1) (room-weight c)
          (residual kill c rows) included = true := by simpa [hs,hw] using hh.2.2
      exact ihIn _ _ _ _ htIn _ hi
    · exact ihOut _ _ _ _ hh.2.1 _ (exclude_selected h hc)

theorem exclude_extend {kill : Kills} {weight : Weight} {pool rows chosen : List Nat}
    {slots room c : Nat} (h : Feasible kill weight (remove c pool) slots room rows chosen) :
    Feasible kill weight pool slots room rows chosen := by
  exact ⟨h.1,h.2.1,fun d hd => ((mem_remove c d pool).mp (h.2.2.1 d hd)).1,h.2.2.2⟩

theorem include_extend {kill : Kills} {weight : Weight} {pool rows chosen : List Nat}
    {slots room c : Nat} (hc : c ∈ pool) (hs : 0 < slots) (hw : weight c ≤ room)
    (h : Feasible kill weight (remove c pool) (slots-1) (room-weight c)
      (residual kill c rows) chosen) :
    Feasible kill weight pool slots room rows (c::chosen) := by
  have hb := h.1; have hr := h.2.1
  refine ⟨by simp only [List.length_cons]; omega,by simp only [cost,List.map_cons,List.sum_cons]; change weight c + cost weight chosen ≤ room; omega,?_,?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact ((mem_remove c d pool).mp (h.2.2.1 d hd)).1
  · intro u hu
    cases hk : kill c u with
    | true => exact ⟨c,by simp,hk⟩
    | false =>
      have hm : u ∈ residual kill c rows := List.mem_filter.mpr ⟨hu,by simp [hk]⟩
      obtain ⟨d,hd,hk⟩ := h.2.2.2 u hm
      exact ⟨d,by simp [hd],hk⟩

/-- The checker is complete as a certificate system on every finite pool.
This existence theorem does not promise a bounded-time certificate search. -/
theorem check_complete (kill : Kills) (weight : Weight) (pool : List Nat)
    (slots room : Nat) (rows : List Nat)
    (no : ∀ chosen, ¬ Feasible kill weight pool slots room rows chosen) :
    ∃ trace, check kill weight pool slots room rows trace = true := by
  classical
  have claim : ∀ n, ∀ ps : List Nat, ps.length = n → ∀ b r us,
      (∀ xs, ¬ Feasible kill weight ps b r us xs) →
      ∃ trace, check kill weight ps b r us trace = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ps hn b r us hno
      have hne : us ≠ [] := by
        intro he
        subst us
        exact hno [] (by simp [Feasible,cost])
      cases ps with
      | nil =>
        obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil us hne
        exact ⟨.missing u,by simp [check,hu]⟩
      | cons c cs =>
        have hc : c ∈ c::cs := by simp
        have shorter : (remove c (c::cs)).length < n := by
          have hl := remove_length_lt hc
          omega
        obtain ⟨out,hout⟩ := ih _ shorter _ rfl b r us
          (fun xs hx => hno xs (exclude_extend hx))
        by_cases enabled : 0 < b ∧ weight c ≤ r
        · obtain ⟨inside,hin⟩ := ih _ shorter _ rfl (b-1) (r-weight c) (residual kill c us)
            (fun xs hx => hno (c::xs) (include_extend hc enabled.1 enabled.2 hx))
          exact ⟨.split c inside out,by simp [check,hc,hout,enabled,hin]⟩
        · exact ⟨.split c .exhausted out,by simp [check,hc,hout,enabled]⟩
  exact claim pool.length pool rfl slots room rows no

theorem zero_cost (xs : List Nat) : cost (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simpa [cost] using ih

theorem cardinal_lower_bound (kill : Kills) (pool rows : List Nat) (minimum : Nat)
    (trace : Trace) (checked : check kill (fun _ => 0) pool (minimum-1) 0 rows trace = true)
    (chosen : List Nat) (members : ∀ c ∈ chosen, c ∈ pool)
    (covers : ∀ u ∈ rows, ∃ c ∈ chosen, kill c u = true) : minimum ≤ chosen.length := by
  by_cases h : minimum ≤ chosen.length
  · exact h
  · exfalso
    have hb : chosen.length ≤ minimum-1 := by omega
    exact check_sound kill (fun _ => 0) trace pool (minimum-1) 0 rows checked chosen
      ⟨hb,by simp [zero_cost],members,covers⟩

end NPFormal.CoverChecker
