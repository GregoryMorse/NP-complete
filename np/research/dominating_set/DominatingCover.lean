import MinimalCoverage
import NPFormal.GraphSubset.SetPackingSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DominatingCover
open FiniteRegions

def closed {n : Nat} (adjacent : Fin n → Fin n → Bool) (v u : Fin n) : Bool :=
  (v == u) || adjacent v u

def dominates {n : Nat} (adjacent : Fin n → Fin n → Bool) (w : Fin n → Bool) : Prop :=
  ∀ v, ∃ u, w u = true ∧ closed adjacent v u = true

def valid (p : SubsetDuality.Instance) (w : Fin p.graph.n → Bool) : Prop :=
  (VertexSubsets.card w : Int) ≤ p.bound ∧ dominates p.graph.adjacent w

def problem : Problem where
  Instance := SubsetDuality.Instance
  Witness p := Fin p.graph.n → Bool
  valid := valid

abbrev output (p : SubsetDuality.Instance) : SetInstance :=
  ⟨p.graph.n,p.graph.n,closed p.graph.adjacent,p.bound⟩

theorem semantics (p : SubsetDuality.Instance) (w : Fin p.graph.n → Bool) :
    valid p w ↔ Covers (output p) w := by
  change ((VertexSubsets.card w : Int) ≤ p.bound ∧ dominates p.graph.adjacent w) ↔
    (chosen w : Int) ≤ p.bound ∧ dominates p.graph.adjacent w
  rw [SetCoverILP.chosen_card]

def reduction : ParsimoniousReduction problem coverProblem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

def compact : ParsimoniousReduction problem coverProblem :=
  reduction.trans MinimalCoverage.reduction

theorem closed_card {n : Nat} (adjacent : Fin n → Fin n → Bool) (v : Fin n) :
    card (List.finRange n) (closed adjacent v) =
      1 + card (List.finRange n) (fun u => (v != u) && adjacent v u) := by
  have point : (fun u => v == u) = (fun u => u == v) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    exact ⟨Eq.symm,Eq.symm⟩
  have split (xs : List (Fin n)) :
      card xs (closed adjacent v) =
        card xs (fun u => v == u) + card xs (fun u => (v != u) && adjacent v u) := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      cases equal : (v == u) <;> cases edge : adjacent v u <;>
        simp [card,closed,bne,equal,edge] at * <;> omega
  rw [split,point,SetPackingBridge.singleton_card]

theorem incidences (p : SubsetDuality.Instance) :
    IndexedExactCover.incidences (SetCoverILP.matrix (output p)) =
      p.graph.n + 2 * (FiniteGraphCounts.edges p.graph.adjacent).length := by
  change mass (List.finRange p.graph.n)
      (fun v => card (List.finRange p.graph.n) (closed p.graph.adjacent v)) = _
  rw [mass_congr _ _ _ (closed_card p.graph.adjacent),mass_add,mass_const,List.length_finRange,Nat.one_mul]
  have arcs : mass (List.finRange p.graph.n) (fun v =>
      card (List.finRange p.graph.n) (fun u => (v != u) && p.graph.adjacent v u)) =
      (HamiltonianBounds.arcs p.graph.adjacent).length := by
    rw [← card_product _ _ (fun uv => (uv.1 != uv.2) && p.graph.adjacent uv.1 uv.2)]
    simp only [card,HamiltonianBounds.arcs,List.filter_flatMap,List.filter_map,Function.comp_def]
  rw [arcs,FiniteGraphCounts.doubled _ p.graph.symmetric,Nat.mul_comm 2]

def degrees (p : SubsetDuality.Instance) : List Nat :=
  (List.finRange p.graph.n).map fun v =>
    card (List.finRange p.graph.n) (fun u => (v != u) && p.graph.adjacent v u)

def lengths (p : SubsetDuality.Instance) : List Nat :=
  (List.finRange p.graph.n).map fun v => card (List.finRange p.graph.n) (closed p.graph.adjacent v)

theorem length_vector (p : SubsetDuality.Instance) :
    lengths p = (degrees p).map (fun d => 1+d) := by
  unfold lengths degrees
  rw [List.map_map]
  exact List.map_congr_left (fun v _ => closed_card p.graph.adjacent v)

theorem frequencies (p : SubsetDuality.Instance) :
    (List.finRange p.graph.n).map (fun u =>
      card (List.finRange p.graph.n) (fun v => (output p).incidence v u)) = lengths p := by
  unfold lengths
  apply List.map_congr_left
  intro u _
  congr 1
  funext v
  have swap : (v == u) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    exact ⟨Eq.symm,Eq.symm⟩
  change closed p.graph.adjacent v u = closed p.graph.adjacent u v
  simp only [closed,swap,p.graph.symmetric v u]

theorem profile (p : SubsetDuality.Instance) :
    let q := output p
    q.elements=p.graph.n ∧ q.rows=p.graph.n ∧ q.bound=p.bound ∧
      (lengths p).filter (· == 0) = [] ∧
      SetPackingBridge.maximum (lengths p) =
        (if p.graph.n=0 then 0 else 1+SetPackingBridge.maximum (degrees p)) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rw [length_vector,List.filter_map]
    have none : ∀ d : Nat, (1+d == 0) = false := by intro d; simp
    simp [Function.comp_def,none]
  · rw [length_vector]
    generalize eq : degrees p = ds
    have dimension : ds.length = p.graph.n := by rw [← eq]; simp [degrees]
    have maxShift (xs : List Nat) :
        SetPackingBridge.maximum (xs.map (fun d => 1+d)) =
          if xs=[] then 0 else 1+SetPackingBridge.maximum xs := by
      induction xs with
      | nil => rfl
      | cons d rest ih =>
        simp only [List.map_cons,SetPackingBridge.maximum,List.foldr_cons]
        change max (1+d) (SetPackingBridge.maximum (rest.map (fun d => 1+d))) =
          1+max d (SetPackingBridge.maximum rest)
        rw [ih]
        cases rest with
        | nil => simp [SetPackingBridge.maximum]
        | cons a as => simp only [List.cons_ne_nil,ite_false]; omega
    rw [maxShift,← dimension]
    simp

/-- Retaining each indexed obligation and every selection coordinate makes
    the closed neighborhood forced, by testing singleton selections. -/
theorem incidence_forced (p : SubsetDuality.Instance)
    (mat : Fin p.graph.n → Fin p.graph.n → Bool)
    (same : ∀ v (w : Fin p.graph.n → Bool),
      (∃ u, w u = true ∧ mat v u = true) ↔
        ∃ u, w u = true ∧ closed p.graph.adjacent v u = true) :
    mat = (output p).incidence := by
  funext v u
  change mat v u = closed p.graph.adjacent v u
  apply Bool.eq_iff_iff.mpr
  simpa only [SetCoverILP.singleton,beq_iff_eq,exists_eq_left] using
    same v (SetCoverILP.singleton u)

end NPFormal.DominatingCover
