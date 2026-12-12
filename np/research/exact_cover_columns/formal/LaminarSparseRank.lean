import LaminarRank
import NPFormal.ExactCover.SparseCover
import Init.Data.List.Sort.Lemmas

/- A sparse preflight followed by ordered support analysis and an ordinary rank codec. -/

namespace NPFormal.LaminarSparseRank

open LaminarSupports LaminarGreedy LaminarAnalyze LaminarRank

def supportKey {n : Nat} (s : Support n) : Nat :=
  SupportCompression.size s * 2^n +
    ((LaminarRadix.packedFreeCode n).encode (fun i => !(s i.rev))).val

theorem key_size {n : Nat} (s : Support n) :
    supportKey s / 2^n = SupportCompression.size s := by
  have fits := ((LaminarRadix.packedFreeCode n).encode (fun i => !(s i.rev))).isLt
  unfold supportKey
  rw [Nat.mul_comm (SupportCompression.size s) (2^n), Nat.mul_add_div (Nat.two_pow_pos _)]
  simp [Nat.div_eq_of_lt fits]

def byKey {n : Nat} (a b : Support n) : Bool := decide (supportKey a ≤ supportKey b)

def ordered {n : Nat} (columns : List (Support n)) : List (Support n) :=
  columns.mergeSort byKey

theorem ordered_members {n : Nat} (columns : List (Support n)) (s : Support n) :
    s ∈ ordered columns ↔ s ∈ columns :=
  (List.mergeSort_perm columns byKey).mem_iff

private theorem filtered_sublist {A : Type} (xs : List A) (p q : A → Bool)
    (imp : ∀ a, p a = true → q a = true) : List.Sublist (xs.filter p) (xs.filter q) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a
    · cases hq : q a
      · simpa [hp, hq] using ih
      · simpa [hp, hq] using List.Sublist.cons a ih
    · have hq := imp a hp
      simpa [hp, hq] using List.Sublist.cons₂ a ih

private theorem support_size {n : Nat} (s : Support n) :
    SupportCompression.size s = ((List.finRange n).filter s).length := by
  simpa only [SupportCompression.selected, SupportCompression.size, finEnumeration]
    using FiniteModels.filterEnumeration_length (finEnumeration n) s

theorem same_if_below_and_size {n : Nat} {a b : Support n}
    (difference : below b a) (size : SupportCompression.size a ≤ SupportCompression.size b) :
    a = b := by
  have smaller := filtered_sublist (List.finRange n) b a difference
  have equal := smaller.eq_of_length_le (by simpa only [support_size] using size)
  funext i
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_, difference i⟩
  intro ai
  have hit : i ∈ (List.finRange n).filter a := List.mem_filter.mpr ⟨by simp, ai⟩
  rw [← equal] at hit
  exact (List.mem_filter.mp hit).2

theorem ordered_ascending {n : Nat} (columns : List (Support n)) : Ascending (ordered columns) := by
  have sorted := List.pairwise_mergeSort (le := byKey)
    (fun a b c ab bc =>
      show byKey a c = true from decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => by
      rcases Nat.le_total (supportKey a) (supportKey b) with ab | ba
      · simp [byKey, ab]
      · simp [byKey, ba])
    columns
  refine sorted.imp ?_
  intro a b cmp descending
  have comparison : supportKey a ≤ supportKey b := of_decide_eq_true cmp
  have quotient := Nat.div_le_div_right (c := 2^n) comparison
  rw [key_size, key_size] at quotient
  exact same_if_below_and_size descending quotient

private theorem live_back {n : Nat} (columns : List (Support n)) (h : Live (ordered columns)) :
    Live columns :=
  fun s member => h s ((ordered_members columns s).mpr member)

private theorem laminar_back {n : Nat} (columns : List (Support n)) (h : Laminar (ordered columns)) :
    Laminar columns :=
  fun a ha b hb => h a ((ordered_members columns a).mpr ha) b ((ordered_members columns b).mpr hb)

theorem ordered_spec {n : Nat} (columns : List (Support n)) (answer : Analysis n)
    (h : AnalysisSpec (ordered columns) answer) : AnalysisSpec columns answer := by
  cases answer with
  | infeasible =>
    intro w cover
    exact h w ((same_supports columns (ordered columns)
      (fun s => (ordered_members columns s).symm) w).mp cover)
  | crossing =>
    exact ⟨live_back columns h.1, fun laminar =>
      h.2 (fun a ha b hb => laminar a ((ordered_members columns a).mp ha) b ((ordered_members columns b).mp hb))⟩
  | ranked blocks =>
    have cert := h.2.2
    refine ⟨live_back columns h.1, laminar_back columns h.2.1, ?_⟩
    exact ⟨fun s member => (ordered_members columns s).mp (cert.included member),
      cert.distinct, cert.apart, fun s hs => cert.unique s ((ordered_members columns s).mpr hs)⟩

def analyzeSparse (p : SparseCover.Instance) : Analysis p.rows.length :=
  if SparseCover.omitted p then .infeasible
  else analyzeOrdered (ordered (indexedColumns (SparseCover.indexed p)))

theorem analyzeSparse_spec (p : SparseCover.Instance) :
    AnalysisSpec (indexedColumns (SparseCover.indexed p)) (analyzeSparse p) := by
  by_cases absent : SparseCover.omitted p = true
  · simp only [analyzeSparse, absent, ite_true, AnalysisSpec]
    intro w good
    exact CompactCoverILP.missing_empty (SparseCover.indexed p)
      ((SparseCover.omitted_iff p).mp absent) ⟨w, (indexed_holds _ w).mpr good⟩
  · simp only [analyzeSparse, absent]
    let columns := indexedColumns (SparseCover.indexed p)
    exact ordered_spec columns _ (analyzeOrdered_spec (ordered columns) (ordered_ascending columns))

theorem sparse_rank_live_bound (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) : p.elements ≤ p.rows.flatten.length := by
  cases absent : SparseCover.omitted p
  · exact SparseCover.live_bound p absent
  · simp [analyzeSparse, absent] at ranked

def sparseRank (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) :
    WitnessEquiv (Solutions SparseCover.problem p) (Fin (sourceCount (indexedColumns (SparseCover.indexed p)) blocks)) := by
  have valid := analyzeSparse_spec p
  rw [ranked] at valid
  exact indexedRank (SparseCover.indexed p) blocks valid.2.2 valid.1 valid.2.1

theorem ranked_has_witness (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) : Nonempty (Solutions SparseCover.problem p) := by
  have valid := analyzeSparse_spec p
  rw [ranked] at valid
  exact ⟨(sparseRank p blocks ranked).decode ⟨0, sourceCount_positive valid.2.2 valid.1⟩⟩

theorem infeasible_has_no_witness (p : SparseCover.Instance)
    (rejected : analyzeSparse p = .infeasible) : Solutions SparseCover.problem p → False := by
  have valid := analyzeSparse_spec p
  rw [rejected] at valid
  intro witness
  exact valid witness.val ((indexed_holds (SparseCover.indexed p) witness.val).mp witness.property)

end NPFormal.LaminarSparseRank
