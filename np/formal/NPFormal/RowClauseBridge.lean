import NPFormal.RowNormalization
import NPFormal.WeightedClause
import NPFormal.PalomarBridge
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

/- Ordinary signed integer rows linked to the complete positive-clause test.
   The Python constructor refinement is a separate pending obligation. -/
namespace NPFormal.RowClauseBridge
open BinaryILP

def weights {n : Nat} (r : Row n) : Fin n → Nat :=
  fun i => (RowNormalization.weight (r.coefficient i)).toNat
def degree {n : Nat} (r : Row n) : Int :=
  RowNormalization.positiveBias (List.finRange n) r.coefficient - r.rhs
def normalized {n : Nat} (r : Row n) (w : Fin n → Bool) : Fin n → Bool :=
  fun i => RowNormalization.geLiteral (r.coefficient i) (w i)

theorem normalized_involution {n : Nat} (r : Row n) (w : Fin n → Bool) :
    normalized r (normalized r w) = w := by
  funext i
  exact RowNormalization.ge_literal_involution _ _

theorem indicator_cast (b : Bool) : (WeightedClause.indicator b : Int) = IntegerSums.bit b := by
  cases b <;> rfl

theorem mass_cast {A : Type} (xs : List A) (f : A → Nat) :
    (WeightedClause.mass xs f : Int) = IntegerSums.total xs (fun i => (f i : Int)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ((f i + WeightedClause.mass xs f : Nat) : Int) = (f i : Int) + IntegerSums.total xs (fun j => (f j : Int))
    rw [Int.natCast_add,ih]

theorem value_cast {n : Nat} (r : Row n) (w : Fin n → Bool) :
    (WeightedClause.value (List.finRange n) (weights r) (normalized r w) : Int) =
      RowNormalization.geValue (List.finRange n) r.coefficient w := by
  unfold WeightedClause.value
  rw [mass_cast]
  apply IntegerSums.total_congr
  intro i _
  change ((weights r i * WeightedClause.indicator (normalized r w i) : Nat) : Int) = _
  rw [Int.natCast_mul,indicator_cast]
  have weight_cast : (weights r i : Int) = RowNormalization.weight (r.coefficient i) :=
    Int.toNat_of_nonneg (RowNormalization.weight_nonnegative _)
  rw [weight_cast]
  rfl

theorem threshold_semantics {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r) (w : Fin n → Bool) :
    r.lhs w ≤ r.rhs ↔ (degree r).toNat ≤ WeightedClause.value (List.finRange n) (weights r) (normalized r w) := by
  have source := RowNormalization.row_ge_semantics r w
  have cast_degree := Int.toNat_of_nonneg nonnegative
  have cast_value := value_cast r w
  have converted := @Int.ofNat_le (degree r).toNat (WeightedClause.value (List.finRange n) (weights r) (normalized r w))
  rw [cast_degree,cast_value] at converted
  exact source.trans converted

theorem emitted_clause_semantics {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r)
    (small : WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat)
    (w : Fin n → Bool) : r.lhs w ≤ r.rhs ↔
      WeightedClause.holds (List.finRange n) (WeightedClause.heavy (weights r) (degree r).toNat) (normalized r w) :=
  (threshold_semantics r nonnegative w).trans (WeightedClause.heavy_equivalence _ _ _ small _)

def clauseWitnesses {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r)
    (small : WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat) :
    WitnessEquiv {w : Fin n → Bool // r.lhs w ≤ r.rhs}
      {w : Fin n → Bool // WeightedClause.holds (List.finRange n) (WeightedClause.heavy (weights r) (degree r).toNat)
        (normalized r w)} where
  encode w := ⟨w.val,(emitted_clause_semantics r nonnegative small w.val).mp w.property⟩
  decode w := ⟨w.val,(emitted_clause_semantics r nonnegative small w.val).mpr w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem complete_signed_support {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r) :
    (∃ support, ∀ w : Fin n → Bool,
      r.lhs w ≤ r.rhs ↔ WeightedClause.holds (List.finRange n) support (normalized r w)) ↔
        WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat := by
  constructor
  · rintro ⟨support,equivalent⟩
    apply (WeightedClause.complete_criterion (List.finRange n) (List.nodup_finRange n) (weights r) (degree r).toNat).mp
    refine ⟨support,?_⟩
    intro bits
    have source := threshold_semantics r nonnegative (normalized r bits)
    have target := equivalent (normalized r bits)
    rw [normalized_involution] at source target
    exact source.symm.trans target
  · intro small
    exact ⟨WeightedClause.heavy (weights r) (degree r).toNat,emitted_clause_semantics r nonnegative small⟩

def emittedLiteral {n : Nat} (r : Row n) (i : Fin n) : Literal n :=
  ⟨i,!(decide (0 < r.coefficient i))⟩

def emittedClause {n : Nat} (r : Row n) : List (Literal n) :=
  ((List.finRange n).filter (WeightedClause.heavy (weights r) (degree r).toNat)).map (emittedLiteral r)

def output {n : Nat} (r : Row n) : CNF := ⟨n,[emittedClause r]⟩

theorem literal_evaluation {n : Nat} (r : Row n) (w : Fin n → Bool) (i : Fin n) :
    (emittedLiteral r i).eval w = normalized r w i := by
  by_cases pos : 0 < r.coefficient i <;>
    simp [emittedLiteral,Literal.eval,normalized,RowNormalization.geLiteral,pos]

theorem clause_evaluation {n : Nat} (r : Row n) (w : Fin n → Bool) :
    (emittedClause r).any (fun l => l.eval w) = true ↔
      WeightedClause.holds (List.finRange n) (WeightedClause.heavy (weights r) (degree r).toNat) (normalized r w) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,member,selected⟩
    obtain ⟨i,inFilter,same⟩ := List.mem_map.mp member
    subst l
    have source := List.mem_filter.mp inFilter
    exact ⟨i,source.1,source.2,(literal_evaluation r w i).symm.trans selected⟩
  · rintro ⟨i,member,large,selected⟩
    exact ⟨emittedLiteral r i,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨member,large⟩,rfl⟩,
      (literal_evaluation r w i).trans selected⟩

theorem output_semantics {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r)
    (small : WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat)
    (w : Fin n → Bool) : (output r).Satisfied w ↔ r.lhs w ≤ r.rhs := by
  refine (PalomarBridge.satisfied_iff_all (output r) w).trans ?_
  change ((emittedClause r).any (fun l => l.eval w) && true) = true ↔ _
  rw [Bool.and_true,clause_evaluation]
  exact (emitted_clause_semantics r nonnegative small w).symm

def ordinaryWitnesses {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r)
    (small : WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat) :
    WitnessEquiv {w : Fin n → Bool // r.lhs w ≤ r.rhs} (Solutions satProblem (output r)) where
  encode w := ⟨w.val,(output_semantics r nonnegative small w.val).mpr w.property⟩
  decode w := ⟨w.val,(output_semantics r nonnegative small w.val).mp w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem output_parameters {n : Nat} (r : Row n) :
    (output r).n = n ∧ (output r).clauses.length = 1 ∧
      (emittedClause r).length = ((List.finRange n).filter (WeightedClause.heavy (weights r) (degree r).toNat)).length := by
  exact ⟨rfl,rfl,List.length_map _⟩

theorem vacuous_row {n : Nat} (r : Row n) (vacuous : degree r ≤ 0) (w : Fin n → Bool) :
    r.lhs w ≤ r.rhs := by
  have cast_value := value_cast r w
  have nonnegative : 0 ≤ RowNormalization.geValue (List.finRange n) r.coefficient w := by
    omega
  apply (RowNormalization.row_ge_semantics r w).mpr
  change degree r ≤ _
  omega

def activeRows (p : Instance) : List (Row p.n) := p.rows.filter (fun r => decide (0 < degree r))
def formula (p : Instance) : CNF := ⟨p.n,(activeRows p).map emittedClause⟩
def Recognized (p : Instance) : Prop := ∀ r ∈ p.rows,
  degree r ≤ 0 ∨ WeightedClause.lightMass (List.finRange p.n) (weights r) (degree r).toNat < (degree r).toNat

theorem active_member (p : Instance) (r : Row p.n) :
    r ∈ activeRows p ↔ r ∈ p.rows ∧ 0 < degree r := by
  simp [activeRows]

theorem formula_semantics (p : Instance) (recognized : Recognized p) (w : Fin p.n → Bool) :
    (formula p).Satisfied w ↔ accepts p w := by
  have target := PalomarBridge.satisfied_iff_all (formula p) w
  change (formula p).Satisfied w ↔
    ((activeRows p).map emittedClause).all (fun c => c.any (fun l => l.eval w)) = true at target
  refine target.trans ?_
  rw [accepts_iff]
  constructor
  · intro clauses r member
    by_cases trivial : degree r ≤ 0
    · exact vacuous_row r trivial w
    · have positive : 0 < degree r := by omega
      have active := (active_member p r).mpr ⟨member,positive⟩
      have target_clause := List.all_eq_true.mp clauses (emittedClause r) (List.mem_map.mpr ⟨r,active,rfl⟩)
      have small := (recognized r member).resolve_left trivial
      exact (emitted_clause_semantics r (by omega) small w).mpr ((clause_evaluation r w).mp target_clause)
  · intro rows
    apply List.all_eq_true.mpr
    intro c member
    obtain ⟨r,active,same⟩ := List.mem_map.mp member
    subst c
    have source := (active_member p r).mp active
    have not_trivial : ¬degree r ≤ 0 := by omega
    have small := (recognized r source.1).resolve_left not_trivial
    exact (clause_evaluation r w).mpr
      ((emitted_clause_semantics r (by omega) small w).mp (rows r source.1))

def formulaWitnesses (p : Instance) (recognized : Recognized p) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (formula p)) where
  encode w := ⟨w.val,(formula_semantics p recognized w.val).mpr w.property⟩
  decode w := ⟨w.val,(formula_semantics p recognized w.val).mp w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem formula_parameters (p : Instance) :
    (formula p).n = p.n ∧ (formula p).clauses.length = (activeRows p).length ∧
      ((formula p).clauses.map List.length).sum =
        ((activeRows p).map (fun r => ((List.finRange p.n).filter (WeightedClause.heavy (weights r) (degree r).toNat)).length)).sum := by
  refine ⟨rfl,List.length_map _,?_⟩
  change (((activeRows p).map emittedClause).map List.length).sum = _
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun r _ => List.length_map _))

def normalizedLiteral {n : Nat} (r : Row n) (l : Literal n) : Fin n × Bool :=
  (l.index,if 0 < r.coefficient l.index then !l.positive else l.positive)

theorem normalized_literal_eval {n : Nat} (r : Row n) (l : Literal n) (bits : Fin n → Bool) :
    WeightedClause.signedLiteral (normalizedLiteral r l) bits = l.eval (normalized r bits) := by
  by_cases pos : 0 < r.coefficient l.index <;> cases sign : l.positive <;>
    simp [WeightedClause.signedLiteral,normalizedLiteral,Literal.eval,normalized,
      RowNormalization.geLiteral,pos,sign]

theorem normalized_clause_eval {n : Nat} (r : Row n) (cs : List (Literal n)) (bits : Fin n → Bool) :
    cs.any (fun l => l.eval (normalized r bits)) = true ↔
      WeightedClause.signedHolds (cs.map (normalizedLiteral r)) bits := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,member,selected⟩
    exact ⟨normalizedLiteral r l,List.mem_map.mpr ⟨l,member,rfl⟩,(normalized_literal_eval r l bits).trans selected⟩
  · rintro ⟨l,member,selected⟩
    obtain ⟨original,inClause,same⟩ := List.mem_map.mp member
    subst l
    exact ⟨original,inClause,(normalized_literal_eval r original bits).symm.trans selected⟩

theorem competing_signed_clause_equivalence {n : Nat} (r : Row n) (nonnegative : 0 ≤ degree r)
    (cs : List (Literal n))
    (equivalent : ∀ w, r.lhs w ≤ r.rhs ↔ cs.any (fun l => l.eval w) = true) (bits : Fin n → Bool) :
    (degree r).toNat ≤ WeightedClause.value (List.finRange n) (weights r) bits ↔
      WeightedClause.signedHolds (cs.map (normalizedLiteral r)) bits := by
  have source := threshold_semantics r nonnegative (normalized r bits)
  rw [normalized_involution] at source
  exact source.symm.trans ((equivalent _).trans (normalized_clause_eval r cs bits))

theorem arbitrary_clause_necessary {n : Nat} (r : Row n) (positive : 0 < degree r)
    (cs : List (Literal n))
    (equivalent : ∀ w, r.lhs w ≤ r.rhs ↔ cs.any (fun l => l.eval w) = true) :
    WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat := by
  apply WeightedClause.arbitrary_signed_necessary (List.finRange n) (List.nodup_finRange n)
    (weights r) (degree r).toNat (by omega) (cs.map (normalizedLiteral r))
  · intro l _
    exact List.mem_finRange l.1
  · exact competing_signed_clause_equivalence r (by omega) cs equivalent

theorem arbitrary_clause_occurrence_minimum {n : Nat} (r : Row n) (positive : 0 < degree r)
    (cs : List (Literal n))
    (equivalent : ∀ w, r.lhs w ≤ r.rhs ↔ cs.any (fun l => l.eval w) = true) :
    (emittedClause r).length ≤ cs.length := by
  have lower := WeightedClause.arbitrary_signed_occurrence_minimum (List.finRange n) (List.nodup_finRange n)
    (weights r) (degree r).toNat (by omega) (cs.map (normalizedLiteral r))
    (fun l _ => List.mem_finRange l.1) (competing_signed_clause_equivalence r (by omega) cs equivalent)
  simpa only [emittedClause,List.length_map] using lower

end NPFormal.RowClauseBridge
