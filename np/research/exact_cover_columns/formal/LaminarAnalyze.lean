import LaminarGreedy

/- Executable feasibility and laminarity checks before the minimum-support scan. -/

namespace NPFormal.LaminarAnalyze

open LaminarSupports LaminarGreedy

def liveB {n : Nat} (columns : List (Support n)) : Bool :=
  columns.all (fun c => (List.finRange n).any c)

theorem live_reflection {n : Nat} (columns : List (Support n)) :
    liveB columns = true ↔ Live columns := by
  constructor
  · intro test c member
    obtain ⟨i, _, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp test c member)
    exact ⟨i, hit⟩
  · intro h
    apply List.all_eq_true.mpr
    intro c member
    obtain ⟨i, hit⟩ := h c member
    exact List.any_eq_true.mpr ⟨i, by simp, hit⟩

def disjointB {n : Nat} (a b : Support n) : Bool :=
  (List.finRange n).all (fun i => !(a i && b i))

theorem disjoint_reflection {n : Nat} (a b : Support n) : disjointB a b = true ↔ disjoint a b := by
  constructor
  · intro test i ai
    have yes := List.all_eq_true.mp test i (by simp)
    simpa [ai] using yes
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    cases ai : a i with
    | false => simp [ai]
    | true => simp [ai, h i ai]

def laminarB {n : Nat} (columns : List (Support n)) : Bool :=
  columns.all (fun a => columns.all (fun b => belowB a b || (belowB b a || disjointB a b)))

theorem laminar_reflection {n : Nat} (columns : List (Support n)) :
    laminarB columns = true ↔ Laminar columns := by
  constructor
  · intro test a ha b hb
    have good := List.all_eq_true.mp (List.all_eq_true.mp test a ha) b hb
    simpa only [Bool.or_eq_true, below_reflection, disjoint_reflection] using good
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    simpa only [Bool.or_eq_true, below_reflection, disjoint_reflection] using h a ha b hb

inductive Analysis (n : Nat) where
  | infeasible
  | crossing
  | ranked (blocks : List (Support n))

def analyzeOrdered {n : Nat} (columns : List (Support n)) : Analysis n :=
  if liveB columns then
    if laminarB columns then
      match scan [] columns with
      | none => .infeasible
      | some blocks => .ranked blocks
    else .crossing
  else .infeasible

def AnalysisSpec {n : Nat} (columns : List (Support n)) : Analysis n → Prop
  | .infeasible => ∀ w, ¬ LaminarSupports.holds columns w
  | .crossing => Live columns ∧ ¬ Laminar columns
  | .ranked blocks => Live columns ∧ Laminar columns ∧ Certificate columns blocks

private theorem cover_live {n : Nat} (columns : List (Support n)) (w : Fin n → Bool)
    (cover : LaminarSupports.holds columns w) : Live columns := by
  intro column member
  obtain ⟨i, hit⟩ := (cover column member).1
  exact ⟨i, ((selected_iff column w i).mp hit).1⟩

theorem analyzeOrdered_spec {n : Nat} (columns : List (Support n)) (order : Ascending columns) :
    AnalysisSpec columns (analyzeOrdered columns) := by
  by_cases live : liveB columns = true
  · have allLive := (live_reflection columns).mp live
    by_cases laminar : laminarB columns = true
    · have geometry := (laminar_reflection columns).mp laminar
      have verified := scan_spec columns geometry order
      cases decision : scan [] columns with
      | none => simpa only [analyzeOrdered, live, laminar, if_true, decision, AnalysisSpec, ScanSpec] using verified
      | some blocks =>
        simp only [analyzeOrdered, live, laminar, if_true, decision, AnalysisSpec]
        exact ⟨allLive, geometry, by simpa only [decision, ScanSpec] using verified⟩
    · simp only [analyzeOrdered, live, if_true, laminar, if_false, AnalysisSpec]
      exact ⟨allLive, fun geometry => laminar ((laminar_reflection columns).mpr geometry)⟩
  · simp only [analyzeOrdered, live, if_false, AnalysisSpec]
    exact fun w cover => live ((live_reflection columns).mpr (cover_live columns w cover))

end NPFormal.LaminarAnalyze
