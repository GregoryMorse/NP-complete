import RankedProductCNF
import RankedCNFMinimum

/- Nonempty supports in different digit intervals are incomparable. -/

namespace NPFormal.RankedProductMinimum

open GadgetSubstitution FixedDecoderCNF DisjointCNF

private theorem rename_negative {V W : Type} (f : V → W) (parts : List (List V)) :
    rename f (negativeFormula parts) = negativeFormula (parts.map (List.map f)) := by
  simp [rename, substitute, negativeFormula, negative, substLiteral, Signed.neg, List.map_map,
    Function.comp_def]

private theorem transport_separates {V W : Type} (f : V → W) (injective : Function.Injective f)
    {a b : List V} (apart : separates a b) : separates (a.map f) (b.map f) := by
  obtain ⟨i, hit, absent⟩ := apart
  refine ⟨f i, List.mem_map.mpr ⟨i, hit, rfl⟩, ?_⟩
  intro hm
  obtain ⟨j, inB, eq⟩ := List.mem_map.mp hm
  exact absent (injective eq ▸ inB)

private theorem transport_facts {V W : Type} (f : V → W) (injective : Function.Injective f)
    {parts : List (List V)} (facts : ∀ s ∈ parts, s.Nodup ∧ s ≠ []) :
    ∀ s ∈ parts.map (List.map f), s.Nodup ∧ s ≠ [] := by
  intro s hm
  obtain ⟨p, present, rfl⟩ := List.mem_map.mp hm
  obtain ⟨unique, nonempty⟩ := facts p present
  refine ⟨unique.map f (fun a b ne eq => ne (injective eq)), ?_⟩
  cases p <;> simp at *

private theorem distinct_intervals {n m : Nat} (i : Fin n) (j : Fin m) :
    i.castAdd m ≠ j.natAdd n := by
  intro eq
  have val := congrArg (fun k : Fin (n+m) => k.val) eq
  change i.val = n+j.val at val
  have fit := i.isLt
  omega

private theorem apart_intervals {n m : Nat} {left : List (Fin n)} {right : List (Fin m)}
    (hasLeft : left ≠ []) (hasRight : right ≠ []) :
    incomparable (left.map (Fin.castAdd m)) (right.map (Fin.natAdd n)) := by
  cases left with
  | nil => exact (hasLeft rfl).elim
  | cons i tail =>
    cases right with
    | nil => exact (hasRight rfl).elim
    | cons j rest =>
      constructor
      · refine ⟨i.castAdd m, by simp, ?_⟩
        intro hm
        obtain ⟨other, _, eq⟩ := List.mem_map.mp hm
        exact distinct_intervals i other eq.symm
      · refine ⟨j.natAdd n, by simp, ?_⟩
        intro hm
        obtain ⟨other, _, eq⟩ := List.mem_map.mp hm
        exact distinct_intervals other j eq

theorem join_antichains {n m : Nat} (as : List (List (Fin n))) (bs : List (List (Fin m)))
    (left : ∀ s ∈ as, s.Nodup ∧ s ≠ []) (right : ∀ s ∈ bs, s.Nodup ∧ s ≠ [])
    (pairLeft : as.Pairwise incomparable) (pairRight : bs.Pairwise incomparable) :
    ∃ parts : List (List (Fin (n+m))), join (negativeFormula as) (negativeFormula bs) = negativeFormula parts ∧
      (∀ s ∈ parts, s.Nodup ∧ s ≠ []) ∧ parts.Pairwise incomparable := by
  let low := Fin.castAdd (n := n) m
  let high := Fin.natAdd n (m := m)
  have lowInj : Function.Injective low := by
    intro a b equal
    exact Fin.ext (congrArg (fun k : Fin (n+m) => k.val) equal)
  have highInj : Function.Injective high := by
    intro a b equal
    have same := congrArg (fun k : Fin (n+m) => k.val) equal
    change n+a.val = n+b.val at same
    exact Fin.ext (by omega)
  refine ⟨as.map (List.map low) ++ bs.map (List.map high), ?_, ?_, ?_⟩
  · simp only [join, rename_negative]
    simp [negativeFormula, List.map_append, low, high]
  · intro s hm
    rcases List.mem_append.mp hm with onLeft | onRight
    · exact transport_facts low lowInj left s onLeft
    · exact transport_facts high highInj right s onRight
  · apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr
        (pairLeft.imp (fun h => ⟨transport_separates low lowInj h.1, transport_separates low lowInj h.2⟩))
    · exact List.pairwise_map.mpr
        (pairRight.imp (fun h => ⟨transport_separates high highInj h.1, transport_separates high highInj h.2⟩))
    · intro a ha b hb
      obtain ⟨al, hl, rfl⟩ := List.mem_map.mp ha
      obtain ⟨br, hr, rfl⟩ := List.mem_map.mp hb
      exact apart_intervals (left al hl).2 (right br hr).2

theorem product_antichain (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) :
    ∃ parts : List (List (Fin (RankedProductCNF.width radices))),
      RankedProductCNF.rows radices = negativeFormula parts ∧
        (∀ s ∈ parts, s.Nodup ∧ s ≠ []) ∧ parts.Pairwise incomparable := by
  induction radices with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons d rest ih =>
    have nonzero : d ≠ 0 := Nat.ne_of_gt (live d (by simp))
    obtain ⟨as, equal, left, pairsLeft⟩ :=
      RankedCNFMinimum.cutoff_antichain (OrdinalBits.width d) (d-1)
    obtain ⟨bs, same, right, pairsRight⟩ := ih (fun j hm => live j (List.mem_cons_of_mem _ hm))
    have head : RankedCNF.rows d = negativeFormula as := by
      simpa [RankedCNF.rows, nonzero] using equal
    rw [RankedProductCNF.rows, head, same]
    exact join_antichains as bs left right pairsLeft pairsRight

theorem fixed_digit_minimum (radices : List Nat) (live : ∀ d ∈ radices, 0 < d)
    (target : Formula (Fin (RankedProductCNF.width radices)))
    (fixed : ∀ w, evaluate .cnf target w = evaluate .cnf (RankedProductCNF.rows radices) w) :
    (RankedProductCNF.rows radices).length ≤ target.length ∧
      ((RankedProductCNF.rows radices).map List.length).sum ≤ (target.map List.length).sum ∧
      FixedDecoderCNF.width (RankedProductCNF.rows radices) ≤ FixedDecoderCNF.width target := by
  obtain ⟨parts, equal, facts, pairs⟩ := product_antichain radices live
  rw [equal] at fixed ⊢
  exact antichain_minimum parts target (fun s hm => (facts s hm).1) pairs fixed

end NPFormal.RankedProductMinimum
