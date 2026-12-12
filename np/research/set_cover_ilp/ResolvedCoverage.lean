import MinimalCoverage
import NPFormal.CountContracts
import NPFormal.ILPCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ResolvedCoverage
open BinaryILP FiniteRegions

def unboundedCover : Problem where
  Instance := {p : SetInstance // (p.rows : Int) ≤ p.bound}
  Witness p := Fin p.val.rows → Bool
  valid p := Covers p.val

def coverageRows (p : SetInstance) : List (Row p.rows) :=
  (List.finRange p.elements).map (SetCoverILP.obligation p)

abbrev output (p : SetInstance) : BinaryILP.Instance :=
  pack p.rows (coverageRows (MinimalCoverage.output p))

theorem semantics (p : SetInstance) (large : (p.rows : Int) ≤ p.bound)
    (w : Fin p.rows → Bool) : Covers p w ↔ accepts (output p) w := by
  apply (MinimalCoverage.semantics p w).trans
  apply Iff.trans ?_ (accepts_iff (output p) w).symm
  let q := MinimalCoverage.output p
  change ((chosen w : Int) ≤ q.bound ∧ ∀ e, ∃ i, w i=true ∧ q.incidence e i=true) ↔
    ∀ r ∈ coverageRows q, r.lhs w ≤ r.rhs
  have size : chosen w ≤ p.rows := by
    rw [SetCoverILP.chosen_card]
    have h := List.length_filter_le w (List.finRange p.rows)
    simpa [VertexSubsets.card,card] using h
  constructor
  · intro valid r member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact (SetCoverILP.obligation_iff q e w).mpr (valid.2 e)
  · intro valid
    refine ⟨?_,fun e => (SetCoverILP.obligation_iff q e w).mp ?_⟩
    · change (chosen w : Int) ≤ p.bound
      omega
    · exact valid _ (List.mem_map_of_mem (List.mem_finRange e))

def reduction : ParsimoniousReduction unboundedCover BinaryILP.problem where
  map p := output p.val
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p.val p.property)

theorem parameters (p : SetInstance) :
    let target := output p
    let f := MinimalCoverage.output p
    target.n=p.rows ∧ target.rows.length=f.elements ∧
      nonzeros target=IndexedExactCover.incidences (SetCoverILP.matrix f) ∧
      target.coefficientBits=1 ∧ target.rhsBits=1 ∧ payload target=(p.rows+1)*f.elements := by
  let f := MinimalCoverage.output p
  have rows : (output p).rows.length = f.elements := by
    change (coverageRows f).length = f.elements
    simp [coverageRows]
  have support : nonzeros (output p) = IndexedExactCover.incidences (SetCoverILP.matrix f) := by
    change (((List.finRange f.elements).map (SetCoverILP.obligation f)).map rowNonzeros).sum = _
    rw [List.map_map]
    unfold IndexedExactCover.incidences
    congr 1
    apply List.map_congr_left
    intro e _
    exact IndexedExactCover.row_nonzeros (SetCoverILP.matrix f) e (-1) (by decide)
  have a : (output p).coefficientBits=1 := by
    apply Nat.le_antisymm ?_ (output p).coefficientPositive
    apply SignedWidths.field_minimum _ _ (by decide)
    intro z present
    obtain ⟨r,member,i,rfl⟩ := (coefficient_member (coverageRows f) z).mp present
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    change SignedWidths.fits ((-1 : Int) * IntegerSums.bit (f.incidence e i)) 1
    cases h : f.incidence e i
    · simpa only [h] using (by decide : SignedWidths.fits ((-1 : Int) * IntegerSums.bit false) 1)
    · simpa only [h] using (by decide : SignedWidths.fits ((-1 : Int) * IntegerSums.bit true) 1)
  have b : (output p).rhsBits=1 := by
    apply Nat.le_antisymm ?_ (output p).rhsPositive
    apply SignedWidths.field_minimum _ _ (by decide)
    intro z present
    obtain ⟨r,member,rfl⟩ := (rhs_member (coverageRows f) z).mp present
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact (by decide : SignedWidths.fits (-1) 1)
  refine ⟨rfl,rows,support,a,b,?_⟩
  have dims : (output p).n = p.rows := rfl
  change payload (output p) = (p.rows+1)*f.elements
  simp only [payload,rows,dims,a,b,Nat.mul_one,Nat.add_mul,Nat.one_mul]

/-- Every competing positive system uses the same labeled coordinates and
    one equivalent inequality per support. The budget is vacuous. -/
theorem minimum (p : SetInstance) (alternative : List (MinimalCoverage.Support p.rows))
    (replacement : Fin alternative.length → Row p.rows)
    (same : ∀ w, MinimalCoverage.covers (MinimalCoverage.columns p) w ↔
      MinimalCoverage.covers alternative w)
    (correct : ∀ e w, (replacement e).lhs w ≤ (replacement e).rhs ↔
      MinimalCoverage.meets (alternative.get e) w) :
    let target := output p
    let other := pack p.rows ((List.finRange alternative.length).map replacement)
    target.n=other.n ∧ target.rows.length≤other.rows.length ∧ nonzeros target≤nonzeros other ∧
      target.coefficientBits≤other.coefficientBits ∧ target.rhsBits≤other.rhsBits ∧
      payload target≤payload other := by
  let q := MinimalCoverage.indexed alternative p.bound
  let other := pack p.rows ((List.finRange alternative.length).map replacement)
  change (output p).n=other.n ∧ (output p).rows.length≤other.rows.length ∧
    nonzeros (output p)≤nonzeros other ∧ (output p).coefficientBits≤other.coefficientBits ∧
    (output p).rhsBits≤other.rhsBits ∧ payload (output p)≤payload other
  have stats := parameters p
  obtain ⟨rowBound,supportBound⟩ := MinimalCoverage.emitted_minimum p alternative same
  have len : other.rows.length=alternative.length := by simp [other,pack]
  have support : mass alternative (card (List.finRange p.rows)) ≤ nonzeros other := by
    rw [← MinimalCoverage.indexed_columns alternative p.bound]
    unfold MinimalCoverage.columns
    change (((List.finRange q.elements).map q.incidence).map (card (List.finRange p.rows))).sum ≤
      (((List.finRange q.elements).map replacement).map rowNonzeros).sum
    simp only [List.map_map]
    apply mass_le
    intro e _
    have lower := SetCoverILP.obligation_nonzero_minimum q e (replacement e) (fun w => by
      simpa only [MinimalCoverage.meets,and_comm] using correct e w)
    change rowNonzeros (IndexedExactCover.signedRow (SetCoverILP.matrix q) e (-1)) ≤ _ at lower
    rw [IndexedExactCover.row_nonzeros (SetCoverILP.matrix q) e (-1) (by decide)] at lower
    exact lower
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · rw [stats.2.1,len]
    exact rowBound
  · rw [stats.2.2.1]
    exact Nat.le_trans supportBound support
  · rw [stats.2.2.2.1]
    exact other.coefficientPositive
  · rw [stats.2.2.2.2.1]
    exact other.rhsPositive
  · rw [stats.2.2.2.2.2]
    have area := Nat.mul_le_mul_left p.rows rowBound
    have coeff := Nat.mul_le_mul_left (p.rows*alternative.length) other.coefficientPositive
    have rhs := Nat.mul_le_mul_left alternative.length other.rhsPositive
    simp only [Nat.mul_one] at coeff rhs
    change (p.rows+1)*(MinimalCoverage.output p).elements ≤
      p.rows*other.rows.length*other.coefficientBits+other.rows.length*other.rhsBits
    rw [len]
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.le_trans area coeff) (Nat.le_trans rowBound rhs)

def infeasible (p : SetInstance) : Prop :=
  p.bound < 0 ∨ ∃ e, ∀ i, p.incidence e i=false

def emptyCover : Problem where
  Instance := {p : SetInstance // infeasible p}
  Witness p := Fin p.val.rows → Bool
  valid p := Covers p.val

theorem obvious_empty (p : SetInstance) (dead : infeasible p)
    (w : Fin p.rows → Bool) : ¬Covers p w := by
  intro valid
  rcases dead with negative | ⟨e,empty⟩
  · exact (Int.not_lt_of_ge (Int.le_trans (Int.natCast_nonneg _) valid.1)) negative
  · obtain ⟨i,_,hit⟩ := valid.2 e
    simp [empty i] at hit

def emptyWitnesses (p : SetInstance) (no : ∀ w, ¬Covers p w) :
    WitnessEquiv (Solutions coverProblem p) (Solutions BinaryILP.problem falseInstance) where
  encode w := (no w.val w.property).elim
  decode w := (false_empty w).elim
  decode_encode w := (no w.val w.property).elim
  encode_decode w := (false_empty w).elim

def falseWitnesses (p : SetInstance) (dead : infeasible p) :
    WitnessEquiv (Solutions coverProblem p) (Solutions BinaryILP.problem falseInstance) :=
  emptyWitnesses p (obvious_empty p dead)

def falseReduction : ParsimoniousReduction emptyCover BinaryILP.problem where
  map _ := falseInstance
  witnesses p := falseWitnesses p.val p.property

def falseUniform (q : Nat) (positive : 0 < q) : UniformReduction emptyCover BinaryILP.problem where
  map _ := falseInstance
  factor _ := q
  positive _ := positive
  witnesses p :=
    let impossible := obvious_empty p.val p.property
    { encode w := (false_empty w).elim
      decode w := (impossible w.1.val w.1.property).elim
      decode_encode w := (false_empty w).elim
      encode_decode w := (impossible w.1.val w.1.property).elim }

theorem falseMinimum (target : BinaryILP.Instance) (p : SetInstance) (dead : infeasible p)
    (decision : (∃ w, Covers p w) ↔ ∃ w, accepts target w) :
    ILPCosts.Below falseInstance target := by
  apply ILPCosts.false_minimum
  intro w valid
  obtain ⟨s,sourceValid⟩ := decision.mpr ⟨w,valid⟩
  exact obvious_empty p dead s sourceValid

end NPFormal.ResolvedCoverage
