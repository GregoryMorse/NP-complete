import RankedCNF
import FixedDecoderCNF

/- The interval compiler emits an antichain of distinct negative supports. -/

namespace NPFormal.RankedCNFMinimum

open GadgetSubstitution FixedDecoderCNF

private def lower {n : Nat} (s : List (Fin n)) : List (Fin (n+1)) :=
  s.map Fin.castSucc

private def withTop {n : Nat} (s : List (Fin n)) : List (Fin (n+1)) :=
  Fin.last n :: lower s

private theorem lower_ne_top {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro same
  have val := congrArg Fin.val same
  change i.val = n at val
  exact (Nat.ne_of_lt i.isLt) val

private theorem lower_mem {n : Nat} (i : Fin n) (s : List (Fin n)) :
    i.castSucc ∈ lower s ↔ i ∈ s := by
  constructor
  · intro hm
    obtain ⟨j, inS, eq⟩ := List.mem_map.mp hm
    have same : j = i := Fin.ext (congrArg (fun k : Fin (n+1) => k.val) eq)
    exact same ▸ inS
  · intro hm
    exact List.mem_map.mpr ⟨i, hm, rfl⟩

private theorem top_not_lower {n : Nat} (s : List (Fin n)) : Fin.last n ∉ lower s := by
  intro hm
  obtain ⟨i, _, eq⟩ := List.mem_map.mp hm
  exact lower_ne_top i eq

private theorem lower_unique {n : Nat} {s : List (Fin n)} (unique : s.Nodup) : (lower s).Nodup :=
  unique.map _ (fun i j distinct eq => distinct (Fin.ext (congrArg (fun k : Fin (n+1) => k.val) eq)))

private theorem lower_nonempty {n : Nat} {s : List (Fin n)} (nonnil : s ≠ []) : lower s ≠ [] := by
  cases s <;> simp [lower] at *

private theorem lower_separates {n : Nat} {a b : List (Fin n)} (different : separates a b) :
    separates (lower a) (lower b) := by
  obtain ⟨i, inA, outB⟩ := different
  exact ⟨i.castSucc, (lower_mem i a).mpr inA, fun hm => outB ((lower_mem i b).mp hm)⟩

private theorem top_separates {n : Nat} {a b : List (Fin n)} (different : separates a b) :
    separates (withTop a) (withTop b) := by
  obtain ⟨i, inA, outB⟩ := different
  refine ⟨i.castSucc, List.mem_cons_of_mem _ ((lower_mem i a).mpr inA), ?_⟩
  intro member
  rcases List.mem_cons.mp member with top | below
  · exact lower_ne_top i top
  · exact outB ((lower_mem i b).mp below)

private theorem lift_negative {n : Nat} (parts : List (List (Fin n))) :
    substitute (fun i => (⟨i.castSucc, true⟩ : Signed (Fin (n+1)))) (negativeFormula parts) =
      negativeFormula (parts.map lower) := by
  simp [substitute, negativeFormula, negative, lower, substLiteral, Signed.neg, List.map_map,
    Function.comp_def]

theorem cutoff_antichain (n cap : Nat) :
    ∃ parts : List (List (Fin n)), RankedCNF.cutoffRows n cap = negativeFormula parts ∧
      (∀ s ∈ parts, s.Nodup ∧ s ≠ []) ∧ parts.Pairwise incomparable := by
  induction n generalizing cap with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    by_cases small : cap < 2^n
    · obtain ⟨parts, equal, intact, pairwise⟩ := ih cap
      refine ⟨[Fin.last n] :: parts.map lower, ?_, ?_, ?_⟩
      · rw [RankedCNF.cutoffRows, ite_eq_left small, equal]
        change [negative (Fin.last n)] ::
            substitute (fun i => ⟨i.castSucc, true⟩) (negativeFormula parts) = _
        rw [lift_negative]
        rfl
      · intro s hs
        rcases List.mem_cons.mp hs with singleton | inTail
        · subst s; simp
        · obtain ⟨part, hp, rfl⟩ := List.mem_map.mp inTail
          exact ⟨lower_unique (intact part hp).1, lower_nonempty (intact part hp).2⟩
      · apply List.pairwise_cons.mpr
        constructor
        · intro lifted hm
          obtain ⟨part, hp, rfl⟩ := List.mem_map.mp hm
          have someRow : ∃ i, i ∈ part := by
            cases part with
            | nil => exact ((intact [] hp).2 rfl).elim
            | cons row rest => exact ⟨row, by simp⟩
          obtain ⟨i, hi⟩ := someRow
          exact ⟨⟨Fin.last n, by simp, top_not_lower part⟩,
            ⟨i.castSucc, (lower_mem i part).mpr hi, by simpa using lower_ne_top i⟩⟩
        · exact List.pairwise_map.mpr
            (pairwise.imp (fun h => ⟨lower_separates h.1, lower_separates h.2⟩))
    · obtain ⟨parts, equal, intact, pairwise⟩ := ih (cap - 2^n)
      refine ⟨parts.map withTop, ?_, ?_, ?_⟩
      · rw [RankedCNF.cutoffRows, ite_eq_right small, equal]
        change (substitute (fun i => ⟨i.castSucc, true⟩) (negativeFormula parts)).map
          (List.cons (negative (Fin.last n))) = _
        rw [lift_negative]
        simp [negativeFormula, withTop, List.map_map, Function.comp_def]
      · intro s hs
        obtain ⟨part, hp, rfl⟩ := List.mem_map.mp hs
        exact ⟨List.nodup_cons.mpr ⟨top_not_lower _, lower_unique (intact part hp).1⟩, by simp [withTop]⟩
      · exact List.pairwise_map.mpr
          (pairwise.imp (fun h => ⟨top_separates h.1, top_separates h.2⟩))

theorem emitted_antichain (count : Nat) :
    ∃ parts : List (List (Fin (OrdinalBits.width count))),
      RankedCNF.rows count = negativeFormula parts ∧
        (∀ s ∈ parts, s.Nodup) ∧ parts.Pairwise incomparable := by
  by_cases zero : count = 0
  · refine ⟨[[]], ?_, by simp, by simp⟩
    simp [RankedCNF.rows, zero, negativeFormula]
  · obtain ⟨parts, equal, intact, pairs⟩ :=
      cutoff_antichain (OrdinalBits.width count) (count - 1)
    exact ⟨parts, by simpa [RankedCNF.rows, zero] using equal, fun s hs => (intact s hs).1, pairs⟩

/-- Every raw CNF on the same rank bits has at least these three coordinates. -/
theorem fixed_decoder_minimum (count : Nat) (target : Formula (Fin (OrdinalBits.width count)))
    (fixed : ∀ word, evaluate .cnf target word = decide (LaminarRadix.packSum word < count)) :
    (RankedCNF.rows count).length ≤ target.length ∧
      ((RankedCNF.rows count).map List.length).sum ≤ (target.map List.length).sum ∧
      width (RankedCNF.rows count) ≤ width target := by
  obtain ⟨parts, equal, intact, pairs⟩ := emitted_antichain count
  rw [equal]
  apply antichain_minimum parts target intact pairs
  intro word
  rw [← equal, fixed]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, RankedCNF.accepted])

end NPFormal.RankedCNFMinimum
