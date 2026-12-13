import Lean.Data.Json
import TerminalFinite
import TerminalTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

theorem extend_unique {xs : List Nat} (nd : xs.Nodup) (w : Word) :
    (extend xs w).Nodup := by
  induction xs with
  | nil => simp [extend]
  | cons v xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [extend]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      have separate (c d : Color) (diff : c ≠ d) : put a v c ≠ put a v d := by
        intro same
        exact diff (by simpa [put] using congrFun same v)
      change [put a v 0,put a v 1,put a v 2].Nodup
      simp [separate 0 1 (by decide),separate 0 2 (by decide),separate 1 2 (by decide)]
    · refine List.Pairwise.imp_of_mem ?_ (ih rest)
      intro a b ha hb ne f mf g mg eq
      have reset (t u : Word) (ht : t ∈ extend xs w) (hu : u ∈ [put t v 0,put t v 1,put t v 2]) :
          put u v (w v) = t := by
        have atV := movable.mp ht _ fresh
        funext i
        by_cases same : i=v
        · simp [put,same,atV]
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
          rcases hu with rfl|rfl|rfl <;> simp [put,same]
      exact ne ((reset a f ha mf).symm.trans (eq.symm ▸ reset b g hb mg))

def inventory (vs : List Nat) (es : Graph) (r : Row) :=
  (extend vs (base r)).filter (legal es)

theorem inventory_spec {vs : List Nat} {es : Graph} (h : Fits vs es) (r : Row) :
    (inventory vs es r).Nodup ∧ (inventory vs es r).length = count vs es r ∧
    ∀ w, w ∈ inventory vs es r ↔ (∀ i, i ∉ vs → w i = base r i) ∧
      ∀ e ∈ es, w e.1 ≠ w e.2 := by
  refine ⟨(extend_unique h.1 _).sublist List.filter_sublist,
    List.countP_eq_length_filter.symm,?_⟩
  intro w
  simp only [inventory,List.mem_filter,movable,legal_iff]

theorem decision_optimum :
    (Fits fourNodes decisionEdges ∧ Decision fourNodes decisionEdges reject) ∧
    ∀ vs es bad, Fits vs es → Decision vs es bad →
        fourNodes.length ≤ vs.length ∧ decisionEdges.length ≤ es.length :=
  ⟨⟨fits_three.1,decision_solution⟩,fun _ _ _ h ok => ⟨vertex_minimum h ok,nine h ok⟩⟩

theorem exact_vertex_optimum :
    (Fits fourNodes exactEdges ∧ Uniform fourNodes exactEdges (flipLast reject) 1) ∧
    ∀ vs es bad d, Fits vs es → Uniform vs es bad d → fourNodes.length ≤ vs.length :=
  ⟨⟨fits_three.2.1,exact_solution⟩,fun _ _ _ _ h u => vertex_minimum h u.decision⟩

open Lean

def probe (_label : String) (vs : List Nat) (es : Graph) : IO Unit := do
  let words := rows.map fun r => (inventory vs es r).map fun w => vs.map (fun v => (w v).val)
  IO.println (Json.arr #[toJson vs,toJson es,toJson words]).compress

end TernaryColor
