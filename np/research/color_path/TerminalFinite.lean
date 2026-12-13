import TerminalNine
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

/-- Only the 30 pairs joining the four private vertices to earlier
    vertices may be selected. The two orientations cover all clauses. -/
def CheckFour : Prop := ∀ es b, Simple 4 es → Canonical b → Decision (slots 4) es b →
  (∃ r, count (slots 4) es r = 1) ∧ (Uniform (slots 4) es b 1 → 11 ≤ es.length)

/-- At five vertices the analogous pool has 40 pairs. -/
def CheckFive : Prop := ∀ es b d, Simple 5 es → Canonical b → Dense (slots 5) es →
  es.length ≤ 10 → Uniform (slots 5) es b d → False

variable {vs : List Nat} {es : Graph} {bad : Row} {d : Nat}
theorem liftFour (work : CheckFour) : ∀ xs graph b, Fits xs graph → xs.length=4 → Decision xs graph b →
    (∃ r, count xs graph r = 1) ∧ (Uniform xs graph b 1 → 11 ≤ graph.length) := by
  intro xs graph b fit len ok
  have comp := work _ _ (len ▸ simple_clean fit b) (canonical b) (ok.canonical fit len)
  obtain ⟨⟨r,h⟩,exactCost⟩ := comp
  have le := size_clean xs graph b
  refine ⟨⟨orient b r,?_⟩,fun u =>
    Nat.le_trans (exactCost (u.canonical fit len)) le⟩
  rw [recode fit ok,len,back,h]

theorem liftFive (four : CheckFour) (work : CheckFive) (fit : Fits vs es) (len : vs.length=5)
    (small : es.length ≤ 10) (u : Uniform vs es bad d) : False := by
  let g := clean vs es bad
  have simple : Simple 5 g := len ▸ simple_clean fit bad
  have cheap : g.length ≤ 10 := Nat.le_trans (size_clean _ _ _) small
  have uni := u.canonical fit len
  rcases sparse_or_dense (slots 5) g with ⟨v,m,low⟩|dense
  · have size : ((slots 5).erase v).length = 4 := by rw [List.length_erase_of_mem m]; rfl
    have eq := trimmed g v
    obtain ⟨⟨r,one⟩,eleven⟩ := liftFour four _ _ _ (simple.fits.trimmed v) size
      (uni.decision.peel simple.fits m low)
    have ge := nine (simple.fits.trimmed v) (uni.decision.peel simple.fits m low)
    obtain ⟨d',short,_⟩ := uni.shrink simple.fits v m (by change degree g v ≤ 1; omega)
    rw [short.2] at one
    split at one
    · contradiction
    · subst d'
      have := eleven short
      omega
  · exact work _ _ _ simple (canonical bad) dense cheap uni

theorem uniform_minimum (four : CheckFour) (five : CheckFive) (h : Fits vs es) (u : Uniform vs es bad d) :
    11 ≤ es.length := by
  generalize len : vs.length = n
  induction n using Nat.strongRecOn generalizing vs es d with
  | ind n ih =>
    have ok := u.decision
    have lower := vertex_minimum h ok
    by_cases small : vs.length=4
    · obtain ⟨⟨r,one⟩,exactCost⟩ := liftFour four _ _ _ h small ok
      rw [u.2] at one
      split at one
      · contradiction
      · subst d; exact exactCost u
    apply Nat.le_of_not_gt
    intro cheap
    rcases sparse_or_dense vs es with ⟨v,m,low⟩ | full
    · have fit := h.trimmed v
      have before := nine fit (ok.peel h m low)
      have size := trimmed es v
      obtain ⟨_,reduced,_⟩ := u.shrink h v m (by omega)
      have step := ih (vs.erase v).length (by rw [List.length_erase_of_mem m]; omega) fit reduced rfl
      omega
    · have := dense_cost h ok full
      exact liftFive four five h (by omega) (by omega) u

/-- The vertex and decision edge bounds are unconditional. Only the
    counting lower bounds use the two remaining finite checks. -/
theorem finite_cutoff (four : CheckFour) (five : CheckFive) : Lower := by
  intro xs graph b fit ok
  have dim := vertex_minimum fit ok
  refine ⟨dim,nine fit ok,?_⟩
  intro k u
  refine ⟨uniform_minimum four five fit u,?_⟩
  intro strict
  by_cases tight : xs.length=4
  · obtain ⟨r,one⟩ := (liftFour four _ _ _ fit tight ok).1
    rw [u.2] at one
    split at one <;> omega
  omega

end TernaryColor
