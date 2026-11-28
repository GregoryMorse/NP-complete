import NPFormal.ArithmeticRow
import NPFormal.HybridCompiler
import NPFormal.OrdinaryPadding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPFrontend
open GadgetSubstitution BinaryILP MixedBlocks

def clause {n : Nat} (r : Row n) : List (Signed (Fin n)) :=
  (RowClauseBridge.emittedClause r).map (fun l => ⟨l.index,l.positive⟩)

theorem clause_semantics {n : Nat} (r : Row n) (active : 0<RowClauseBridge.degree r)
    (small : WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r) (RowClauseBridge.degree r).toNat<
      (RowClauseBridge.degree r).toNat) (w : Fin n → Bool) :
    (clause r).any (fun l => l.eval w)=true ↔ r.lhs w≤r.rhs := by
  have evaluation : (clause r).any (fun l => l.eval w)=
      (RowClauseBridge.emittedClause r).any (fun l => l.eval w) := by
    simp [clause,List.any_map,Signed.eval,Literal.eval,Function.comp_def]
  rw [evaluation]
  exact (RowClauseBridge.clause_evaluation r w).trans
    (RowClauseBridge.emitted_clause_semantics r (by omega) small w).symm

def activePiece {n : Nat} (preferDirect : Bool) (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) : Piece n :=
  if _direct : preferDirect=true ∧
      WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r) (RowClauseBridge.degree r).toNat<
        (RowClauseBridge.degree r).toNat then
    .clause (clause r)
  else .arithmetic (ArithmeticRow.bitCount r) (ArithmeticRow.terms r) (ArithmeticRow.bound r)
    (ArithmeticRow.bound_fits r active possible) (ArithmeticRow.capacity r)

theorem active_semantics {n : Nat} (preferDirect : Bool) (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) (w : Fin n → Bool) :
    accepts (activePiece preferDirect r active possible) w=true ↔ r.lhs w≤r.rhs := by
  unfold activePiece
  split
  · next direct => exact clause_semantics r active direct.2 w
  · change decide (WeightedWords.total (ArithmeticRow.terms r) w≤ArithmeticRow.bound r)=true ↔ _
    rw [decide_eq_true_eq]
    exact (ArithmeticRow.integer_semantics r (ArithmeticRow.bound_active r active possible).1 w).symm

theorem active_nondegenerate {n : Nat} (preferDirect : Bool) (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) : Nondegenerate (activePiece preferDirect r active possible) := by
  unfold activePiece
  split
  · trivial
  · change 0<ArithmeticRow.bitCount r*(ArithmeticRow.terms r).length
    have positive : 0<(ArithmeticRow.terms r).length := by
      cases entries : ArithmeticRow.terms r with
      | nil =>
        have mass := (ArithmeticRow.bound_active r active possible).2
        rw [entries] at mass
        simp only [WeightedWords.mass,List.map_nil,List.sum_nil] at mass
        omega
      | cons term rest => simp [entries]
    exact Nat.mul_pos (BinaryWidths.positive _) positive

def build {n : Nat} (preferDirect : Bool) (r : Row n) : Option (Piece n) :=
  if vacuous : RowClauseBridge.degree r≤0 then none
  else if possible : ClausalFrontend.rowImpossible r=false then
    some (activePiece preferDirect r (by omega) possible)
  else some (.clause [])

def optionAccepts {n : Nat} (piece : Option (Piece n)) (w : Fin n → Bool) : Bool :=
  match piece with | none => true | some piece => accepts piece w

theorem build_semantics {n : Nat} (preferDirect : Bool) (r : Row n) (w : Fin n → Bool) :
    optionAccepts (build preferDirect r) w=decide (r.lhs w≤r.rhs) := by
  unfold build
  split
  · next vacuous => simp [optionAccepts,RowClauseBridge.vacuous_row r vacuous w]
  · next active =>
    split
    · next possible =>
      apply Bool.eq_iff_iff.mpr
      change accepts (activePiece preferDirect r (by omega) possible) w=true ↔ decide (r.lhs w≤r.rhs)=true
      rw [decide_eq_true_eq]
      exact active_semantics preferDirect r (by omega) possible w
    · next impossible =>
      have bad : ClausalFrontend.rowImpossible r=true := by
        cases value : ClausalFrontend.rowImpossible r <;> simp_all
      simp [optionAccepts,MixedBlocks.accepts,ClausalFrontend.impossible_row r bad w]

def piecesFor {n : Nat} (preferDirect : Bool) (sourceRows : List (Row n)) : List (Piece n) :=
  sourceRows.filterMap (build preferDirect)

def pieces (preferDirect : Bool) (p : Instance) : List (Piece p.n) := piecesFor preferDirect p.rows

theorem build_nondegenerate {n : Nat} (preferDirect : Bool) (r : Row n) (piece : Piece n)
    (built : build preferDirect r=some piece) : Nondegenerate piece := by
  unfold build at built
  split at built
  · cases built
  · next active =>
    split at built
    · next possible =>
      cases built
      exact active_nondegenerate preferDirect r (by omega) possible
    · cases built
      trivial

theorem pieces_nondegenerate (preferDirect : Bool) (p : Instance) :
    ∀ piece∈pieces preferDirect p,Nondegenerate piece := by
  intro piece member
  obtain ⟨r,_,built⟩ := List.mem_filterMap.mp member
  exact build_nondegenerate preferDirect r piece built

theorem piecesFor_cons {n : Nat} (preferDirect : Bool) (r : Row n) (rest : List (Row n)) :
    piecesFor preferDirect (r::rest)=match build preferDirect r with
      | none => piecesFor preferDirect rest
      | some piece => piece::piecesFor preferDirect rest := by
  cases built : build preferDirect r <;> simp [piecesFor,List.filterMap_cons,built]

theorem piecesFor_semantics {n : Nat} (preferDirect : Bool) (sourceRows : List (Row n)) (w : Fin n → Bool) :
    (piecesFor preferDirect sourceRows).all (fun piece => accepts piece w)=
      sourceRows.all (fun r => decide (r.lhs w≤r.rhs)) := by
  induction sourceRows with
  | nil => rfl
  | cons r rest ih =>
    have first := build_semantics preferDirect r w
    cases built : build preferDirect r with
    | none =>
      rw [built] at first
      change true=decide (r.lhs w≤r.rhs) at first
      rw [piecesFor_cons,built]
      change (piecesFor preferDirect rest).all (fun piece => accepts piece w)=_
      rw [ih]
      simp only [List.all_cons,← first,Bool.true_and]
    | some piece =>
      rw [built] at first
      change accepts piece w=decide (r.lhs w≤r.rhs) at first
      rw [piecesFor_cons,built]
      change (accepts piece w && (piecesFor preferDirect rest).all (fun piece => accepts piece w))=_
      rw [first,ih]
      rfl

theorem pieces_semantics (preferDirect : Bool) (p : Instance) (w : Fin p.n → Bool) :
    (pieces preferDirect p).all (fun piece => accepts piece w)=true ↔ BinaryILP.accepts p w := by
  rw [pieces,piecesFor_semantics]
  rfl

end NPFormal.ILPFrontend
