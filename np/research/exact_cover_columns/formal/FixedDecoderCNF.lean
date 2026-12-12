import NPFormal.CNFSlices

/- A list of incomparable negative supports certifies all three raw CNF bounds. -/

namespace NPFormal.FixedDecoderCNF

open GadgetSubstitution

def negative {V : Type} (v : V) : Signed V := ⟨v, false⟩

def negativeFormula {V : Type} (parts : List (List V)) : Formula V :=
  parts.map (List.map negative)

def separates {V : Type} (a b : List V) : Prop := ∃ v ∈ a, v ∉ b

def incomparable {V : Type} (a b : List V) : Prop := separates a b ∧ separates b a

private theorem pair_difference {V : Type} {parts : List (List V)}
    (pairs : parts.Pairwise incomparable) {a b : List V}
    (first : a ∈ parts) (second : b ∈ parts) (distinct : a ≠ b) : separates a b := by
  induction parts with
  | nil => simp at first
  | cons head rest ih =>
    obtain ⟨ahead, tail⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp first with same | below
    · subst a
      exact (ahead b ((List.mem_cons.mp second).resolve_left (Ne.symm distinct))).1
    · rcases List.mem_cons.mp second with same | under
      · subst b
        exact (ahead a below).2
      · exact ih tail below under

def supportWord {V : Type} [DecidableEq V] (s : List V) (v : V) : Bool := decide (v ∈ s)

def dropWord {V : Type} [DecidableEq V] (s : List V) (i v : V) : Bool := decide (v ∈ s ∧ v ≠ i)

private def disjunction {V : Type} (row : List (Signed V)) (word : V → Bool) : Bool :=
  row.any (fun l => l.eval word)

private theorem evaluation {V : Type} (rows : Formula V) (word : V → Bool) :
    evaluate .cnf rows word = rows.all (fun r => disjunction r word) := by
  exact CNFSlices.evaluate_eq rows word

private theorem negative_true_iff {V : Type} (parts : List (List V)) (word : V → Bool) :
    evaluate .cnf (negativeFormula parts) word = true ↔
      ∀ s ∈ parts, ∃ i ∈ s, word i = false := by
  simp [evaluation, negativeFormula, disjunction, negative, Signed.eval, List.all_map, List.all_eq_true,
    List.any_map, List.any_eq_true, Function.comp_def]

private theorem rejects_support {V : Type} [DecidableEq V] {parts : List (List V)}
    {s : List V} (hs : s ∈ parts) : evaluate .cnf (negativeFormula parts) (supportWord s) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨i, hit, off⟩ := (negative_true_iff parts _).mp accepted s hs
  simp [supportWord, hit] at off

private theorem accepts_drop {V : Type} [DecidableEq V] {parts : List (List V)}
    (pairs : parts.Pairwise incomparable) {s : List V} (hs : s ∈ parts) {i : V} (hi : i ∈ s) :
    evaluate .cnf (negativeFormula parts) (dropWord s i) = true := by
  apply (negative_true_iff parts _).mpr
  intro other present
  by_cases same : other = s
  · subst other
    exact ⟨i, hi, by simp [dropWord]⟩
  · obtain ⟨j, hit, outside⟩ := pair_difference pairs present hs same
    exact ⟨j, hit, by simp [dropWord, outside]⟩

private theorem polarity_forced {V : Type} [DecidableEq V] (s : List V) (i : V) (hi : i ∈ s)
    (lit : Signed V) (before : lit.eval (supportWord s) = false)
    (after : lit.eval (dropWord s i) = true) : lit.var = i ∧ lit.positive = false := by
  obtain ⟨j, sign⟩ := lit
  by_cases same : j = i
  · subst j
    cases sign
    · exact ⟨rfl, rfl⟩
    · simp [Signed.eval, supportWord, hi] at before
  · have unchanged : (Signed.mk j sign).eval (dropWord s i) = (Signed.mk j sign).eval (supportWord s) := by
      simp [Signed.eval, dropWord, supportWord, same]
    rw [unchanged, before] at after
    cases after

private def Matches {V : Type} [DecidableEq V] (s : List V) (row : List (Signed V)) : Prop :=
  disjunction row (supportWord s) = false ∧
    ∀ i ∈ s, ∃ l ∈ row, l.var = i ∧ l.positive = false

private theorem matching_row {V : Type} [DecidableEq V] {parts : List (List V)}
    (pairs : parts.Pairwise incomparable) (target : Formula V)
    (same : ∀ word, evaluate .cnf target word = evaluate .cnf (negativeFormula parts) word)
    (s : List V) (hs : s ∈ parts) : ∃ row ∈ target, Matches s row := by
  have rejects := (same (supportWord s)).trans (rejects_support hs)
  rw [evaluation] at rejects
  obtain ⟨row, member, noRow⟩ := List.all_eq_false.mp rejects
  have rejectsRow : disjunction row (supportWord s) = false := Bool.eq_false_iff.mpr noRow
  refine ⟨row, member, rejectsRow, ?_⟩
  intro i hi
  have accepts := (same (dropWord s i)).trans (accepts_drop pairs hs hi)
  rw [evaluation, List.all_eq_true] at accepts
  obtain ⟨l, inRow, after⟩ := List.any_eq_true.mp (accepts row member)
  have before := Bool.eq_false_iff.mpr (List.any_eq_false.mp rejectsRow l inRow)
  exact ⟨l, inRow, polarity_forced s i hi l before after⟩

private theorem distinct_rows {V : Type} [DecidableEq V] {a b : List V}
    (distinct : separates a b) (row : List (Signed V)) (first : Matches a row) :
    ¬ Matches b row := by
  intro second
  obtain ⟨v, inA, outB⟩ := distinct
  obtain ⟨l, inRow, var, sign⟩ := first.2 v inA
  have hit : l.eval (supportWord b) = true := by simp [Signed.eval, sign, var, supportWord, outB]
  exact (List.any_eq_false.mp second.1 l inRow) hit

private theorem length_lower {V : Type} [DecidableEq V] {s : List V} {row : List (Signed V)}
    (unique : s.Nodup) (emits : Matches s row) : s.length ≤ row.length := by
  have contained : s ⊆ row.map Signed.var := by
    intro i hi
    obtain ⟨l, hm, eq, _⟩ := emits.2 i hi
    exact List.mem_map.mpr ⟨l, hm, eq⟩
  simpa only [List.length_map] using unique.length_le_of_subset contained

/-- Incompatible demands consume distinct entries, preserving a sum of their costs. -/
theorem match_budget {A B : Type} (req : List A) (target : List B)
    (fits : A → B → Prop) (costA : A → Nat) (costB : B → Nat)
    (separate : req.Pairwise (fun a b => ∀ x, fits a x → ¬ fits b x))
    (existsMatch : ∀ a ∈ req, ∃ b ∈ target, fits a b)
    (lower : ∀ a ∈ req, ∀ b, fits a b → costA a ≤ costB b) :
    req.length ≤ target.length ∧ (req.map costA).sum ≤ (target.map costB).sum := by
  induction req generalizing target with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨incompatible, disjointRest⟩ := List.pairwise_cons.mp separate
    obtain ⟨pick, found, fitsHead⟩ := existsMatch head (by simp)
    obtain ⟨pre, post, split⟩ := List.append_of_mem found
    subst target
    have remaining : ∀ a ∈ rest, ∃ b ∈ pre ++ post, fits a b := by
      intro a ha
      obtain ⟨b, hb, fit⟩ := existsMatch a (List.mem_cons_of_mem _ ha)
      refine ⟨b, ?_, fit⟩
      rcases List.mem_append.mp hb with front | back
      · exact List.mem_append.mpr (Or.inl front)
      · rcases List.mem_cons.mp back with same | later
        · subst b
          exact (incompatible a ha pick fitsHead fit).elim
        · exact List.mem_append.mpr (Or.inr later)
    obtain ⟨number, weight⟩ := ih (pre ++ post) disjointRest remaining
      (fun a ha => lower a (List.mem_cons_of_mem _ ha))
    have paid := lower head (by simp) pick fitsHead
    simp only [List.length_append, List.length_cons, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons] at number weight ⊢
    constructor <;> omega

def width {V : Type} : List (List V) → Nat
  | [] => 0
  | row :: rest => max row.length (width rest)

theorem row_le_width {V : Type} {rows : List (List V)} {row : List V} (member : row ∈ rows) :
    row.length ≤ width rows := by
  induction rows with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | lower
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih lower) (Nat.le_max_right _ _)

theorem width_le_of_rows {V : Type} (rows : List (List V)) (bound : Nat)
    (all : ∀ row ∈ rows, row.length ≤ bound) : width rows ≤ bound := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons head rest ih =>
    exact Nat.max_le.mpr ⟨all head (by simp), ih (fun row hm => all row (List.mem_cons_of_mem _ hm))⟩

theorem negative_width {V : Type} (parts : List (List V)) : width (negativeFormula parts) = width parts := by
  induction parts with
  | nil => rfl
  | cons s rest ih =>
    change max (s.map negative).length (width (negativeFormula rest)) = max s.length (width rest)
    rw [List.length_map, ih]

theorem antichain_minimum {V : Type} [DecidableEq V] (parts : List (List V)) (target : Formula V)
    (unique : ∀ s ∈ parts, s.Nodup) (pairs : parts.Pairwise incomparable)
    (same : ∀ word, evaluate .cnf target word = evaluate .cnf (negativeFormula parts) word) :
    (negativeFormula parts).length ≤ target.length ∧
      ((negativeFormula parts).map List.length).sum ≤ (target.map List.length).sum ∧
      width (negativeFormula parts) ≤ width target := by
  have cover := matching_row pairs target same
  have disjoint := pairs.imp (fun diff => distinct_rows diff.1)
  have measure := match_budget parts target Matches List.length List.length disjoint cover
    (fun s hs _ h => length_lower (unique s hs) h)
  have bound : width parts ≤ width target := width_le_of_rows parts _ (by
    intro demand member
    obtain ⟨row, present, ready⟩ := cover demand member
    exact Nat.le_trans (length_lower (unique demand member) ready) (row_le_width present))
  rw [negative_width]
  simpa [negativeFormula, List.map_map, Function.comp_def] using And.intro measure.1 (And.intro measure.2 bound)

end NPFormal.FixedDecoderCNF
