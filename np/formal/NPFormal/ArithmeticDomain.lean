import NPFormal.ILPCore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ArithmeticDomain
open BinaryILP

theorem short_light {A : Type} (xs : List A) (weight : A → Nat) (d : Nat)
    (positive : 0<d) (short : xs.length≤1) : WeightedClause.lightMass xs weight d<d := by
  cases xs with
  | nil => simpa [WeightedClause.lightMass,WeightedClause.mass] using positive
  | cons first rest =>
    cases rest with
    | nil =>
      simp only [WeightedClause.lightMass,WeightedClause.mass,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero]
      split <;> omega
    | cons next tail => simp at short

theorem termsFor_light {n : Nat} (r : Row n) (indices : List (Fin n)) (d : Nat) :
    WeightedClause.lightMass (ArithmeticRow.termsFor r indices) Prod.snd d=
      WeightedClause.lightMass indices (RowClauseBridge.weights r) d := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    by_cases zero : r.coefficient i=0
    · simpa [ArithmeticRow.termsFor,zero,WeightedClause.lightMass,WeightedClause.mass,
        RowClauseBridge.weights,RowNormalization.weight] using ih
    · have head : ArithmeticRow.termsFor r (i::rest)=ArithmeticRow.term r i::ArithmeticRow.termsFor r rest := by
        simp [ArithmeticRow.termsFor,zero]
      rw [head]
      change (if (RowNormalization.weight (r.coefficient i)).toNat<d then
        (RowNormalization.weight (r.coefficient i)).toNat else 0)+
        WeightedClause.lightMass (ArithmeticRow.termsFor r rest) Prod.snd d=
        (if (RowNormalization.weight (r.coefficient i)).toNat<d then
        (RowNormalization.weight (r.coefficient i)).toNat else 0)+
        WeightedClause.lightMass rest (RowClauseBridge.weights r) d
      exact congrArg (fun value => (if (RowNormalization.weight (r.coefficient i)).toNat<d then
        (RowNormalization.weight (r.coefficient i)).toNat else 0)+value) ih

theorem nonclausal_support {n : Nat} (r : Row n) (active : 0<RowClauseBridge.degree r)
    (general : ¬WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r)
      (RowClauseBridge.degree r).toNat<(RowClauseBridge.degree r).toNat) :
    2≤(ArithmeticRow.terms r).length := by
  by_cases enough : 2≤(ArithmeticRow.terms r).length
  · exact enough
  · have positive : 0<(RowClauseBridge.degree r).toNat := by omega
    have small := short_light (ArithmeticRow.terms r) Prod.snd (RowClauseBridge.degree r).toNat positive (by omega)
    have converted := termsFor_light r (List.finRange n) (RowClauseBridge.degree r).toNat
    change WeightedClause.lightMass (ArithmeticRow.terms r) Prod.snd _=_ at converted
    rw [converted] at small
    exact False.elim (general small)

theorem terms_positive {n : Nat} (r : Row n) :
    ∀ term∈ArithmeticRow.terms r,0<term.2 := by
  intro term member
  obtain ⟨i,selected,same⟩ := List.mem_map.mp member
  subst term
  have nonzero : r.coefficient i≠0 := of_decide_eq_true (List.mem_filter.mp selected).2
  change 0<(RowNormalization.weight (r.coefficient i)).toNat
  have positive : 0<RowNormalization.weight (r.coefficient i) := by
    unfold RowNormalization.weight
    split <;> omega
  have cast := Int.toNat_of_nonneg (show 0≤RowNormalization.weight (r.coefficient i) by omega)
  omega

theorem length_le_mass {n : Nat} (terms : List (WeightedWords.Term n))
    (positive : ∀ term∈terms,0<term.2) : terms.length≤WeightedWords.mass terms := by
  induction terms with
  | nil => exact Nat.le_refl _
  | cons first rest ih =>
    have head := positive first (by simp)
    have tail := ih (fun term member => positive term (by simp [member]))
    simp only [List.length_cons,WeightedWords.mass,List.map_cons,List.sum_cons] at *
    omega

theorem nonclausal_width {n : Nat} (r : Row n) (active : 0<RowClauseBridge.degree r)
    (general : ¬WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r)
      (RowClauseBridge.degree r).toNat<(RowClauseBridge.degree r).toNat) :
    2≤ArithmeticRow.bitCount r := by
  have support := nonclausal_support r active general
  have mass := length_le_mass (ArithmeticRow.terms r) (terms_positive r)
  have capacity := ArithmeticRow.capacity r
  cases width : ArithmeticRow.bitCount r with
  | zero => rw [width] at capacity;simp at capacity;omega
  | succ bitCount =>
    cases bitCount with
    | zero => rw [width] at capacity;simp at capacity;omega
    | succ bitCount => omega

def Supported {n : Nat} : MixedBlocks.Piece n → Prop
  | .clause _ => True
  | .arithmetic width terms _ _ _ => 2≤width ∧ 2≤terms.length

theorem active_supported {n : Nat} (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) :
    Supported (ILPFrontend.activePiece true r active possible) := by
  unfold ILPFrontend.activePiece
  split
  · trivial
  · next noDirect =>
    have general : ¬WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r)
        (RowClauseBridge.degree r).toNat<(RowClauseBridge.degree r).toNat :=
      fun small => noDirect ⟨rfl,small⟩
    exact ⟨nonclausal_width r active general,nonclausal_support r active general⟩

theorem build_supported {n : Nat} (r : Row n) (piece : MixedBlocks.Piece n)
    (built : ILPFrontend.build true r=some piece) : Supported piece := by
  unfold ILPFrontend.build at built
  split at built
  · cases built
  · next active =>
    split at built
    · next possible => cases built;exact active_supported r (by omega) possible
    · cases built;trivial

theorem pieces_supported (p : Instance) :
    ∀ piece∈ILPFrontend.pieces true p,Supported piece := by
  intro piece member
  obtain ⟨r,_,built⟩ := List.mem_filterMap.mp member
  exact build_supported r piece built

end NPFormal.ArithmeticDomain
