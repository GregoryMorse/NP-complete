import SelectorRoster

namespace NPFormal.SelectorSizes

open SelectorSource SelectorSuffix SelectorRoster

def pairCount (degree : Nat) : Nat := degree * (degree - 1) / 2

def size (n m d : Nat) : Nat × Nat :=
  (n + 11 * pairCount d, 2 * (m - d) + 24 * pairCount d)

theorem pairCount_step (d : Nat) : pairCount (d+1) = pairCount d + d := by
  simpa only [pairCount, FinitePairCounts.pairs_length] using FinitePairCounts.pairs_succ d

theorem size_step (n m d : Nat) (room : d+1 ≤ m) :
    (size n m (d+1)).1 = (size n m d).1 + 11*d ∧
    (size n m (d+1)).2 + 2 = (size n m d).2 + 24*d := by
  unfold size
  rw [pairCount_step]
  constructor <;> omega

theorem size_mono (n m d e : Nat) (live : 2 ≤ d) (order : d ≤ e) (room : e ≤ m) :
    (size n m d).1 ≤ (size n m e).1 ∧ (size n m d).2 ≤ (size n m e).2 := by
  revert room
  induction order with
  | refl => exact fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step e lower ih =>
    intro room
    have prev := ih (by omega)
    have liveBefore := Nat.le_trans live lower
    have step := size_step n m e room
    change (size n m d).1 ≤ (size n m (e+1)).1 ∧ (size n m d).2 ≤ (size n m (e+1)).2
    constructor <;> omega

theorem smaller_division (n m d : Nat) (live : 4 ≤ d) (room : d ≤ m) :
    n < (size n m d).1 ∧ 2*m < (size n m d).2 := by
  have enough (e : Nat) (high : 3 ≤ e) : e ≤ pairCount e := by
    induction high with
    | refl => decide
    | @step e low ih =>
      have prior : 3 ≤ e := low
      change e+1 ≤ pairCount (e+1)
      rw [pairCount_step]
      omega
  have pairs := enough d (by omega)
  unfold size
  constructor <;> omega

theorem emitter_size {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val < e.2.val) :
    (TargetOrder (pairTable anchor edges).length k, (emitFromSource anchor edges).length) =
      size (k+1) edges.length (incidentCount anchor edges) := by
  have order := pairTable_size anchor edges unique ordered
  have arcs := emitFromSource_size anchor edges unique ordered
  apply Prod.ext
  · simp only [TargetOrder, size, pairCount, order]
    omega
  · exact arcs

/-- In the compact terminal-selector class, a minimum-degree anchor minimizes both dimensions. -/
theorem least_degree_minimum {k : Nat} (a b : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (live : 4 ≤ incidentCount a edges) (least : incidentCount a edges ≤ incidentCount b edges) :
    TargetOrder (pairTable a edges).length k ≤ TargetOrder (pairTable b edges).length k ∧
      (emitFromSource a edges).length ≤ (emitFromSource b edges).length := by
  have room : incidentCount b edges ≤ edges.length := List.length_filter_le _ edges
  have bound := size_mono (k+1) edges.length _ _ (by omega) least room
  have vertices (anchor : Fin (k+1)) :
      TargetOrder (pairTable anchor edges).length k =
        (size (k+1) edges.length (incidentCount anchor edges)).1 :=
    congrArg Prod.fst (emitter_size anchor edges unique ordered)
  have arcs (anchor : Fin (k+1)) :
      (emitFromSource anchor edges).length = (size (k+1) edges.length (incidentCount anchor edges)).2 :=
    congrArg Prod.snd (emitter_size anchor edges unique ordered)
  constructor
  · rw [vertices a, vertices b]
    exact bound.1
  · rw [arcs a, arcs b]
    exact bound.2

end NPFormal.SelectorSizes
