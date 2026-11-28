import NPFormal.ExactCover.PrivateILPBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PrivateColumnILPMinimum
open BinaryILP PrivateILPBounds FiniteRegions

/-- These bounds use only zero, singleton, and pair probes on the retained
    support of an independently enforced column. -/
theorem fields {s : Nat} (rows : List (Row s)) (units : coversUnits rows) (zero : rejectsZero rows)
    (pairs : rejectsPairs rows) :
    let q := pack s rows
    let scale := if 1<s then 2 else 1
    scale≤q.rows.length ∧ scale*s≤nonzeros q ∧ scale≤q.coefficientBits ∧ scale≤q.rhsBits := by
  dsimp only
  split
  · next many =>
    let i : Fin s := ⟨0,by omega⟩
    obtain ⟨j,apart⟩ := other_index many i
    have widths := fields_minimum rows units pairs many
    exact ⟨two_rows rows units zero pairs i j apart,nonzeros_minimum rows units zero pairs many,widths⟩
  · obtain ⟨lo,member,_,nonzero⟩ := negative rows units zero
    have coefficients : 1*s≤nonzeros (pack s rows) := by
      rw [nonzeros_by_column]
      have indexCount : mass (List.finRange s) (fun _ => 1)=1*s := by
        rw [mass_const,List.length_finRange]
      rw [← indexCount]
      apply mass_le
      intro i _
      have hits : lo∈rows.filter (fun r => decide (r.coefficient i≠0)) :=
        List.mem_filter.mpr ⟨member,decide_eq_true (Int.ne_of_lt (nonzero i))⟩
      exact List.length_pos_of_mem hits
    exact ⟨List.length_pos_of_mem member,coefficients,(pack s rows).coefficientPositive,(pack s rows).rhsPositive⟩

end NPFormal.PrivateColumnILPMinimum
