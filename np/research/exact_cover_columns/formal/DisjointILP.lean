import ILPFreePrefix

/- Conjunction of binary ILPs on consecutive, disjoint variable blocks. -/
namespace NPFormal.DisjointILP

open BinaryILP

def padRight {n : Nat} (tailSize : Nat) (r : Row n) : Row (n+tailSize) :=
  ⟨Fin.addCases r.coefficient (fun _ => 0), r.rhs⟩

theorem padRight_lhs {n : Nat} (tailSize : Nat) (r : Row n) (w : Fin (n+tailSize) → Bool) :
    (padRight tailSize r).lhs w = r.lhs (fun i => w (i.castAdd tailSize)) := by
  unfold Row.lhs IntegerSums.dot IntegerSums.total
  rw [ILPFreePrefix.finRange_parts]
  simp [padRight, List.map_append, List.map_map, Function.comp_def, List.sum_append, Fin.addCases_left]
  have zero : ((List.finRange tailSize).map (fun _ => (0 : Int))).sum = 0 :=
    IntegerSums.total_zero (List.finRange tailSize) _ (fun _ _ => rfl)
  rw [zero, Int.add_zero]

theorem padRight_nonzeros {n : Nat} (tailSize : Nat) (r : Row n) :
    rowNonzeros (padRight tailSize r) = rowNonzeros r := by
  unfold rowNonzeros
  rw [ILPFreePrefix.finRange_parts]
  simp [padRight, List.filter_append, List.filter_map, Function.comp_def, Fin.addCases_left]

private theorem zero_fits {bits : Nat} (positive : 0 < bits) : SignedWidths.fits 0 bits :=
  SignedWidths.fits_mono 0 1 bits positive (by decide)

def join (p q : Instance) : Instance where
  n := p.n + q.n
  rows := p.rows.map (padRight q.n) ++ q.rows.map (ILPFreePrefix.padRow p.n)
  coefficientBits := max p.coefficientBits q.coefficientBits
  rhsBits := max p.rhsBits q.rhsBits
  coefficientPositive := Nat.lt_of_lt_of_le p.coefficientPositive (Nat.le_max_left _ _)
  rhsPositive := Nat.lt_of_lt_of_le p.rhsPositive (Nat.le_max_left _ _)
  coefficientsFit row member i := by
    rcases List.mem_append.mp member with left | right
    · obtain ⟨r, given, rfl⟩ := List.mem_map.mp left
      apply SignedWidths.fits_mono _ _ _ (Nat.le_max_left p.coefficientBits q.coefficientBits)
      refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
      · simpa [padRight, Fin.addCases_left] using p.coefficientsFit r given lo
      · simpa [padRight, Fin.addCases_right] using zero_fits p.coefficientPositive
    · obtain ⟨r, given, rfl⟩ := List.mem_map.mp right
      apply SignedWidths.fits_mono _ _ _ (Nat.le_max_right p.coefficientBits q.coefficientBits)
      refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
      · simpa [ILPFreePrefix.padRow, Fin.addCases_left] using zero_fits q.coefficientPositive
      · simpa [ILPFreePrefix.padRow, Fin.addCases_right] using q.coefficientsFit r given hi
  rhsFit row member := by
    rcases List.mem_append.mp member with left | right
    · obtain ⟨r, given, rfl⟩ := List.mem_map.mp left
      exact SignedWidths.fits_mono _ _ _ (Nat.le_max_left _ _) (p.rhsFit r given)
    · obtain ⟨r, given, rfl⟩ := List.mem_map.mp right
      exact SignedWidths.fits_mono _ _ _ (Nat.le_max_right _ _) (q.rhsFit r given)

theorem join_nonzeros (p q : Instance) : nonzeros (join p q) = nonzeros p + nonzeros q := by
  simp [nonzeros, join, List.map_append, List.map_map, Function.comp_def, List.sum_append,
    padRight_nonzeros, ILPFreePrefix.padded_nonzeros]

theorem join_rows (p q : Instance) : (join p q).rows.length = p.rows.length + q.rows.length := by
  simp [join]

theorem join_accepts (p q : Instance) (w : Fin (p.n+q.n) → Bool) :
    accepts (join p q) w ↔
      accepts p (fun i => w (i.castAdd q.n)) ∧ accepts q (fun i => w (i.natAdd p.n)) := by
  refine (accepts_iff (join p q) w).trans (Iff.trans ?_ (and_congr
    (accepts_iff p (fun i => w (i.castAdd q.n))).symm
    (accepts_iff q (fun i => w (i.natAdd p.n))).symm))
  change (∀ r ∈ p.rows.map (padRight q.n) ++ q.rows.map (ILPFreePrefix.padRow p.n),
    r.lhs w ≤ r.rhs) ↔ _
  constructor
  · intro all
    constructor
    · intro r member
      have bound := all (padRight q.n r) (List.mem_append_left _ (List.mem_map_of_mem member))
      rw [padRight_lhs] at bound
      exact bound
    · intro r member
      have bound := all (ILPFreePrefix.padRow p.n r) (List.mem_append_right _ (List.mem_map_of_mem member))
      rw [ILPFreePrefix.padded_lhs] at bound
      exact bound
  · rintro ⟨left, right⟩ row member
    rcases List.mem_append.mp member with low | high
    · obtain ⟨r, given, rfl⟩ := List.mem_map.mp low
      rw [padRight_lhs]
      exact left r given
    · obtain ⟨r, given, rfl⟩ := List.mem_map.mp high
      rw [ILPFreePrefix.padded_lhs]
      exact right r given

private def wordCode (p q : Instance) := PrivateLayout.join p.n q.n Bool

set_option maxHeartbeats 600000 in
def code (p q : Instance) :
    WitnessEquiv (Solutions problem p × Solutions problem q) (Solutions problem (join p q)) where
  encode pair :=
    let values := (pair.1.val, pair.2.val)
    let w := (wordCode p q).encode values
    have inverse := (wordCode p q).decode_encode values
    have low : (fun i => w (i.castAdd q.n)) = pair.1.val := congrArg Prod.fst inverse
    have high : (fun i => w (i.natAdd p.n)) = pair.2.val := congrArg Prod.snd inverse
    ⟨w, (join_accepts p q w).mpr
      ⟨Eq.mpr (congrArg (accepts p) low) pair.1.property,
       Eq.mpr (congrArg (accepts q) high) pair.2.property⟩⟩
  decode w :=
    let values := (wordCode p q).decode w.val
    let both := (join_accepts p q w.val).mp w.property
    (⟨values.1, both.1⟩, ⟨values.2, both.2⟩)
  decode_encode pair := by
    have inverse := (wordCode p q).decode_encode (pair.1.val, pair.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst inverse)) (Subtype.ext (congrArg Prod.snd inverse))
  encode_decode w := Subtype.ext ((wordCode p q).encode_decode w.val)

end NPFormal.DisjointILP
