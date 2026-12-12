import NPFormal.BinaryILP
import NPFormal.PrivateLayout

/- Add declared free variables before the constrained coordinates. -/

namespace NPFormal.ILPFreePrefix

open BinaryILP

theorem finRange_parts (a b : Nat) :
    List.finRange (a+b) = (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    apply Fin.ext
    by_cases low : i < a
    · have inside : i < ((List.finRange a).map (Fin.castAdd b)).length := by simpa using low
      rw [List.getElem_append_left inside]
      simp
    · have outside : ((List.finRange a).map (Fin.castAdd b)).length ≤ i := by
        simp
        omega
      rw [List.getElem_append_right outside]
      simp
      omega

def padRow {n : Nat} (free : Nat) (r : Row n) : Row (free+n) :=
  ⟨Fin.addCases (fun _ => 0) r.coefficient, r.rhs⟩

theorem padded_lhs {n : Nat} (free : Nat) (r : Row n) (w : Fin (free+n) → Bool) :
    (padRow free r).lhs w = r.lhs (fun i => w (i.natAdd free)) := by
  unfold Row.lhs IntegerSums.dot IntegerSums.total
  rw [finRange_parts]
  simp [padRow, List.map_append, List.map_map, Function.comp_def, List.sum_append, Fin.addCases_right]
  have zero : ((List.finRange free).map (fun _ => (0 : Int))).sum = 0 :=
    IntegerSums.total_zero (List.finRange free) _ (fun _ _ => rfl)
  rw [zero, Int.zero_add]

theorem padded_nonzeros {n : Nat} (free : Nat) (r : Row n) :
    rowNonzeros (padRow free r) = rowNonzeros r := by
  unfold rowNonzeros
  rw [finRange_parts]
  simp [padRow, List.filter_append, List.filter_map, Function.comp_def, Fin.addCases_right]

def prepend (free : Nat) (p : Instance) : Instance where
  n := free + p.n
  rows := p.rows.map (padRow free)
  coefficientBits := p.coefficientBits
  rhsBits := p.rhsBits
  coefficientPositive := p.coefficientPositive
  rhsPositive := p.rhsPositive
  coefficientsFit row member i := by
    obtain ⟨r, given, rfl⟩ := List.mem_map.mp member
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
    · have bound : SignedWidths.fits 0 p.coefficientBits :=
        SignedWidths.fits_mono 0 1 p.coefficientBits p.coefficientPositive (by decide)
      simpa [padRow] using bound
    · simpa [padRow, Fin.addCases_right] using p.coefficientsFit r given hi
  rhsFit row member := by
    obtain ⟨r, given, rfl⟩ := List.mem_map.mp member
    exact p.rhsFit r given

theorem prepend_accepts (free : Nat) (p : Instance) (w : Fin (free+p.n) → Bool) :
    accepts (prepend free p) w ↔ accepts p (fun i => w (i.natAdd free)) := by
  change ((p.rows.map (padRow free)).all (fun r => decide (r.lhs w ≤ r.rhs)) = true) ↔ _
  rw [accepts_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro all row present
    have bound := all (padRow free row) (List.mem_map.mpr ⟨row, present, rfl⟩)
    rw [padded_lhs] at bound
    exact bound
  · intro all padded inTarget
    obtain ⟨row, inSource, rfl⟩ := List.mem_map.mp inTarget
    rw [padded_lhs]
    exact all row inSource

theorem prepend_nonzeros (free : Nat) (p : Instance) :
    nonzeros (prepend free p) = nonzeros p := by
  simp [nonzeros, prepend, List.map_map, Function.comp_def, padded_nonzeros]

set_option maxHeartbeats 600000 in
def code (free : Nat) (p : Instance) :
    WitnessEquiv ((Fin free → Bool) × Solutions problem p) (Solutions problem (prepend free p)) where
  encode q :=
    let word : Fin (free+p.n) → Bool := (PrivateLayout.join free p.n Bool).encode (q.1, q.2.val)
    have suffix : (fun i => word (i.natAdd free)) = q.2.val := by
      exact congrArg Prod.snd ((PrivateLayout.join free p.n Bool).decode_encode (q.1, q.2.val))
    ⟨word, (prepend_accepts free p word).mpr (Eq.mpr (congrArg (accepts p) suffix) q.2.property)⟩
  decode w :=
    let word : Fin (free+p.n) → Bool := w.val
    (((PrivateLayout.join free p.n Bool).decode word).1,
      ⟨fun i => word (i.natAdd free), (prepend_accepts free p word).mp w.property⟩)
  decode_encode q := by
    let join := PrivateLayout.join free p.n Bool
    let pair := (q.1, q.2.val)
    have inverse := join.decode_encode pair
    apply Prod.ext
    · change (join.decode (join.encode pair)).1 = pair.1
      exact congrArg Prod.fst inverse
    · apply Subtype.ext
      change (join.decode (join.encode pair)).2 = pair.2
      exact congrArg Prod.snd inverse
  encode_decode w := by
    apply Subtype.ext
    exact (PrivateLayout.join free p.n Bool).encode_decode w.val

end NPFormal.ILPFreePrefix
