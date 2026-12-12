import OrdinalBits
import NPFormal.FiniteCNF
import NPFormal.CountCubes

/- The single-interval CNF compiler used by the rank encodings. -/

namespace NPFormal.RankedCNF

open GadgetSubstitution LaminarRadix OrdinalBits

private def lastNegative (n : Nat) : Signed (Fin (n+1)) := ⟨Fin.last n, false⟩

private def liftLower {n : Nat} (rows : Formula (Fin n)) : Formula (Fin (n+1)) :=
  substitute (fun i => ⟨i.castSucc, true⟩) rows

/-- Take the zero bits of the cutoff from high to low, keeping the preceding one bits. -/
def cutoffRows : (n : Nat) → Nat → Formula (Fin n)
  | 0, _ => []
  | n+1, cap =>
    if cap < 2^n then
      [lastNegative n] :: liftLower (cutoffRows n cap)
    else
      (liftLower (cutoffRows n (cap - 2^n))).map (List.cons (lastNegative n))

private theorem prepend_semantics {V : Type} (head : Signed V) (rows : Formula V)
    (word : V → Bool) :
    evaluate .cnf (rows.map (List.cons head)) word =
      (head.eval word || evaluate .cnf rows word) := by
  induction rows with
  | nil => simp [evaluate]
  | cons row rest ih =>
    change ((head.eval word || (row.map (fun l => l.eval word)).any id) &&
      evaluate .cnf (rest.map (List.cons head)) word) =
      (head.eval word || ((row.map (fun l => l.eval word)).any id && evaluate .cnf rest word))
    rw [ih]
    cases head.eval word <;> simp

private theorem lifted_semantics {n : Nat} (rows : Formula (Fin n))
    (word : Fin (n+1) → Bool) :
    evaluate .cnf (liftLower rows) word = evaluate .cnf rows (fun i => word i.castSucc) := by
  rw [liftLower, evaluate_substitute]
  rfl

theorem prefix_semantics (n cap : Nat) (fit : cap < 2^n) (word : Fin n → Bool) :
    evaluate .cnf (cutoffRows n cap) word = decide (wordValue n word ≤ cap) := by
  induction n generalizing cap with
  | zero => simp [cutoffRows, evaluate, wordValue]
  | succ n ih =>
    let tail : Fin n → Bool := fun i => word i.castSucc
    have tailFits : wordValue n tail < 2^n := by
      simpa only [packedFreeCode, packSum_eq_wordValue] using ((packedFreeCode n).encode tail).isLt
    have step : 2^(n+1) = 2^n * 2 := Nat.pow_succ _ _
    rw [step] at fit
    by_cases small : cap < 2^n
    · rw [cutoffRows, ite_eq_left small]
      have singleton : evaluate .cnf ([lastNegative n] :: liftLower (cutoffRows n cap)) word =
          (!word (Fin.last n) && evaluate .cnf (liftLower (cutoffRows n cap)) word) := by
        simp [evaluate, rowTruth, lastNegative, Signed.eval]
      rw [singleton]
      rw [lifted_semantics, ih _ small, wordValue]
      cases high : word (Fin.last n)
      · simp [high]
      · simp only [high, Bool.not_true, Bool.false_and, ite_true]
        apply Eq.symm
        apply decide_eq_false
        change ¬ (2^n + wordValue n tail ≤ cap)
        omega
    · have lowFit : cap - 2^n < 2^n := by omega
      rw [cutoffRows, ite_eq_right small, prepend_semantics, lifted_semantics, ih _ lowFit, wordValue]
      change (!word (Fin.last n) || decide (wordValue n tail ≤ cap - 2^n)) =
        decide ((if word (Fin.last n) then 2^n else 0) + wordValue n tail ≤ cap)
      cases high : word (Fin.last n)
      · simp only [Bool.not_false, Bool.true_or, Bool.false_eq_true, ite_false, Nat.zero_add]
        apply Eq.symm
        exact decide_eq_true (by omega)
      · simp only [Bool.not_true, Bool.false_or, ite_true]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega

def rows (count : Nat) : Formula (Fin (width count)) :=
  if count = 0 then [[]] else cutoffRows (width count) (count - 1)

def emit (count : Nat) : CNF := FiniteCNF.formula (width count) (rows count)

theorem accepted (count : Nat) (word : Fin (width count) → Bool) :
    evaluate .cnf (rows count) word = true ↔ packSum word < count := by
  by_cases zero : count = 0
  · simp [rows, zero, evaluate, rowTruth]
  · have fit := fits count
    rw [rows, ite_eq_right zero, prefix_semantics _ _ (by omega), decide_eq_true_eq,
      packSum_eq_wordValue]
    omega

private def modelWords (count : Nat) : WitnessEquiv (Words (width count) count)
    {w : Fin (width count) → Bool // evaluate .cnf (rows count) w = true} where
  encode w := ⟨w.val, (accepted count w.val).mpr w.property⟩
  decode w := ⟨w.val, (accepted count w.val).mp w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def exactCode (count : Nat) : WitnessEquiv (Fin count) (Solutions satProblem (emit count)) :=
  ((wordCode (width count) count (fits count)).trans (modelWords count)).trans
    (FiniteCNF.formulaWitnesses (width count) (rows count))

theorem exactBit (count : Nat) (rank : Fin count) (i : Fin (width count)) :
    ((exactCode count).encode rank).val i = rank.val.testBit i.val := rfl

def taggedCode (count factor : Nat) (positive : 0 < factor) :
    WitnessEquiv (Fin count × Fin factor) (Solutions satProblem (emit (count*factor))) :=
  (WitnessEquiv.finProduct count factor positive).trans (exactCode (count*factor))

theorem taggedBit (count factor : Nat) (positive : 0 < factor)
    (rank : Fin count) (tag : Fin factor) (i : Fin (width (count*factor))) :
    ((taggedCode count factor positive).encode (rank, tag)).val i =
      (rank.val*factor + tag.val).testBit i.val := rfl

theorem variable_minimum {n count : Nat} (target : Formula (Fin n))
    (exact : CountCubes.count (evaluate .cnf target) = count) : (emit count).n ≤ n := by
  have cap := CountCubes.count_le (evaluate .cnf target)
  rw [exact] at cap
  exact (width_le_iff count n).mpr cap

theorem tagged_variable_minimum {n count factor : Nat} (target : Formula (Fin n))
    (nonempty : 0 < count) (strict : 1 < factor)
    (tagged : CountCubes.count (evaluate .cnf target) = count*factor) :
    (emit count).n + 1 ≤ n := by
  have cap := CountCubes.count_le (evaluate .cnf target)
  rw [tagged, Nat.mul_comm] at cap
  exact strict_width nonempty strict cap

theorem two_tag_variables {count : Nat} (nonempty : 0 < count) :
    (emit (count*2)).n = (emit count).n + 1 := by
  change width (count*2) = width count + 1
  apply Nat.le_antisymm
  · apply (width_le_iff _ _).mpr
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right 2 (fits count)
  · apply strict_width nonempty (by decide : 1 < 2)
    rw [Nat.mul_comm]
    exact fits (count*2)

theorem emitted_count (count : Nat) : CountCubes.count (evaluate .cnf (rows count)) = count := by
  let entries := FiniteModels.filterEnumeration (CanonicalColumns.columns (width count))
    (evaluate .cnf (rows count))
  let code := (modelWords count).symm.trans (wordCode (width count) count (fits count)).symm
  calc
    _ = entries.values.length := (FiniteModels.filterEnumeration_length _ _).symm
    _ = (finEnumeration count).values.length := witness_count_eq code entries (finEnumeration count)
    _ = count := by simp [finEnumeration]

def cutoffLengths : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, cap =>
    if cap < 2^n then 1 :: cutoffLengths n cap
    else (cutoffLengths n (cap - 2^n)).map Nat.succ

theorem cutoff_lengths (n cap : Nat) : (cutoffRows n cap).map List.length = cutoffLengths n cap := by
  induction n generalizing cap with
  | zero => rfl
  | succ n ih =>
    rw [cutoffRows, cutoffLengths]
    split
    · have kept : (liftLower (cutoffRows n cap)).map List.length = (cutoffRows n cap).map List.length :=
        (substitution_sizes _ _).2
      simp [kept, ih]
    · have kept : (liftLower (cutoffRows n (cap - 2^n))).map List.length =
          (cutoffRows n (cap - 2^n)).map List.length := (substitution_sizes _ _).2
      simpa only [List.map_map, Function.comp_def, List.length_cons] using
        congrArg (List.map Nat.succ) (kept.trans (ih _))

theorem emitted_lengths (count : Nat) : (emit count).clauses.map List.length =
    if count = 0 then [0] else cutoffLengths (width count) (count - 1) := by
  simp only [emit, FiniteCNF.formula, List.map_map, Function.comp_def, List.length_map]
  rw [rows]
  split
  · rfl
  · exact cutoff_lengths _ _

theorem false_clauses_minimum {n : Nat} (target : Formula (Fin n))
    (unsat : ¬∃ w, evaluate .cnf target w = true) : (emit 0).clauses.length ≤ target.length := by
  change 1 ≤ target.length
  cases target with
  | nil => exact (unsat ⟨fun _ => false, rfl⟩).elim
  | cons _ rest => simp

end NPFormal.RankedCNF
