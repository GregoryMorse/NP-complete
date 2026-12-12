import TourEdgeWitnesses
import NPFormal.WeightedRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourArithmetic
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open TourEdgeWitnesses (Bits adj edgeIndex)

/-- The accumulator word width used by the registered Python compiler. -/
def width (g : WeightedTours.Instance) : Nat :=
  g.weightBits+BinaryWidths.width (g.n-1)

theorem max_fits (g : WeightedTours.Instance) (live : 3≤g.n) :
    SortedTourMask.maxMass g.n g.weightBits<2^width g := by
  have size := BinaryWidths.fits (g.n-1)
  have upper : g.n≤2^BinaryWidths.width (g.n-1) := by omega
  have left : g.n*(2^g.weightBits-1)<g.n*2^g.weightBits :=
    Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos g.weightBits; omega) (by omega)
  have right := Nat.mul_le_mul_right (2^g.weightBits) upper
  rw [Nat.mul_comm (2^BinaryWidths.width (g.n-1)),← Nat.pow_add] at right
  exact Nat.lt_of_lt_of_le left right

def term (g : WeightedTours.Instance) {N : Nat} (s : Script (PermutationMatrix.pairs g.n).length N)
    (zero : Signed (Fin N)) (e : Fin g.n × Fin g.n) : WeightedWords.Term N :=
  (if different : e.1≠e.2 then liftLiteral s ⟨edgeIndex e.1 e.2 different,true⟩ else zero,g.weight e.1 e.2)

def terms (g : WeightedTours.Instance) {N : Nat} (s : Script (PermutationMatrix.pairs g.n).length N)
    (zero : Signed (Fin N)) : List (WeightedWords.Term N) :=
  (PermutationMatrix.pairs g.n).map (term g s zero)

theorem term_value (g : WeightedTours.Instance) {N : Nat} (s : Script (PermutationMatrix.pairs g.n).length N)
    (zero : Signed (Fin N)) (bits : Bits g.n) (falseZero : zero.eval (Program.eval (program s) bits)=false)
    (e : Fin g.n × Fin g.n) :
    (term g s zero e).1.eval (Program.eval (program s) bits)=adj bits e.1 e.2 := by
  by_cases different : e.1≠e.2
  · simp only [term,adj,dite_eq_left different,liftLiteral_eval]
    rfl
  · simp [term,adj,different,falseZero]

theorem total (g : WeightedTours.Instance) {N : Nat} (s : Script (PermutationMatrix.pairs g.n).length N)
    (zero : Signed (Fin N)) (bits : Bits g.n) (falseZero : zero.eval (Program.eval (program s) bits)=false) :
    WeightedWords.total (terms g s zero) (Program.eval (program s) bits)=DegreeTwoWeights.edgeCost g (adj bits) := by
  have sum (xs : List (Fin g.n × Fin g.n)) :
      WeightedWords.total (xs.map (term g s zero)) (Program.eval (program s) bits)=
        FiniteRegions.mass (xs.filter fun e => adj bits e.1 e.2) (fun (u,v) => g.weight u v) := by
    induction xs with
    | nil => rfl
    | cons e rest ih =>
      have tail := ih
      simp only [WeightedWords.total,List.map_cons,List.sum_cons,term_value g s zero bits falseZero,
        FiniteRegions.mass,List.map_map,Function.comp_def] at tail ⊢
      cases pick : adj bits e.1 e.2 <;>
        simpa [pick,term,List.map_map,Function.comp_def] using tail
  exact sum _

def append (g : WeightedTours.Instance) {N : Nat} (s : Script (PermutationMatrix.pairs g.n).length N)
    (zero : Signed (Fin N)) : Σ m, Script (PermutationMatrix.pairs g.n).length m :=
  if g.budget<SortedTourMask.maxMass g.n g.weightBits then
    let add := WeightedRows.compile (width g) (terms g s zero) zero g.budget
    ⟨add.dimension,concat s add.script⟩
  else ⟨N,s⟩

theorem append_active (g : WeightedTours.Instance) {N : Nat}
    (s : Script (PermutationMatrix.pairs g.n).length N) (zero : Signed (Fin N))
    (active : g.budget<SortedTourMask.maxMass g.n g.weightBits) :
    append g s zero=⟨_,concat s (WeightedRows.compile (width g) (terms g s zero) zero g.budget).script⟩ :=
  ite_eq_left active

theorem append_inactive (g : WeightedTours.Instance) {N : Nat}
    (s : Script (PermutationMatrix.pairs g.n).length N) (zero : Signed (Fin N))
    (inactive : ¬g.budget<SortedTourMask.maxMass g.n g.weightBits) :
    append g s zero=⟨N,s⟩ :=
  ite_eq_right inactive

theorem append_valid (g : WeightedTours.Instance) (live : 3≤g.n) {N : Nat}
    (s : Script (PermutationMatrix.pairs g.n).length N) (zero : Signed (Fin N)) (bits : Bits g.n)
    (falseZero : zero.eval (Program.eval (program s) bits)=false)
    (validDegrees : valid s bits=true → ∀ u, DegreeTwoWeights.degree (adj bits) u=2) :
    valid (append g s zero).2 bits=(valid s bits && decide (DegreeTwoWeights.edgeCost g (adj bits)≤g.budget)) := by
  by_cases active : g.budget<SortedTourMask.maxMass g.n g.weightBits
  · have budgetFits := Nat.lt_trans active (max_fits g live)
    rw [append_active g s zero active]
    change valid (concat s (WeightedRows.compile (width g) (terms g s zero) zero g.budget).script) bits=_
    rw [concat_valid,WeightedRows.modular_valid _ _ zero g.budget budgetFits _ falseZero,
      total g s zero bits falseZero]
    cases prior : valid s bits
    · rfl
    · have range := DegreeTwoWeights.cost_bound g (adj bits) (TourEdgeWitnesses.symmetric bits) (validDegrees prior)
      simp only [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt range (max_fits g live))]
  · rw [append_inactive g s zero active]
    change valid s bits=_
    cases prior : valid s bits
    · rfl
    · have range := DegreeTwoWeights.cost_bound g (adj bits) (TourEdgeWitnesses.symmetric bits) (validDegrees prior)
      simp [Nat.le_trans range (Nat.le_of_not_gt active)]

theorem append_bounded (g : WeightedTours.Instance) {N : Nat}
    (s : Script (PermutationMatrix.pairs g.n).length N) (zero : Signed (Fin N)) (narrow : Bounded s 3) :
    Bounded (append g s zero).2 3 := by
  by_cases active : g.budget<SortedTourMask.maxMass g.n g.weightBits
  · rw [append_active g s zero active]
    exact concat_bounded s _ 3 narrow (WeightedRows.bounded _ _ _ _)
  · rw [append_inactive g s zero active]
    exact narrow

theorem append_parameters (g : WeightedTours.Instance) {N : Nat}
    (s : Script (PermutationMatrix.pairs g.n).length N) (zero : Signed (Fin N))
    (active : g.budget<SortedTourMask.maxMass g.n g.weightBits) :
    let w := width g
    let cells := w*(PermutationMatrix.pairs g.n).length
    let checks := ConstantComparison.zeroDigits w g.budget
    (append g s zero).1=N+3*cells+(w-1) ∧
    (rows (append g s zero).2).length=(rows s).length+10*cells+3*(w-1)+checks ∧
    ((rows (append g s zero).2).map List.length).sum=
      ((rows s).map List.length).sum+30*cells+7*(w-1)+2*checks := by
  dsimp only
  rw [append_active g s zero active]
  let a := WeightedRows.compile (width g) (terms g s zero) zero g.budget
  change a.dimension=_ ∧ (rows (concat s a.script)).length=_ ∧
    ((rows (concat s a.script)).map List.length).sum=_
  have size := WeightedRows.parameters (width g) (terms g s zero) zero g.budget
  change a.dimension=_ ∧ (rows a.script).length=_ ∧ ((rows a.script).map List.length).sum=_ at size
  simp only [terms,List.length_map,Nat.mul_assoc] at size
  have combined := concat_parameters s a.script
  omega

end NPFormal.TourArithmetic
