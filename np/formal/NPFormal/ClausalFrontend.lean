import NPFormal.RowClauseBridge
import NPFormal.OrdinaryCNF
import NPFormal.ILPCountBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.ClausalFrontend
open BinaryILP RowClauseBridge

def totalWeight {n : Nat} (r : Row n) : Nat :=
  WeightedClause.mass (List.finRange n) (weights r)
def rowImpossible {n : Nat} (r : Row n) : Bool := decide (totalWeight r < (degree r).toNat)
def anyImpossible (p : Instance) : Bool := p.rows.any rowImpossible

inductive RowKind where
  | vacuous | impossible | clause | arithmetic
  deriving DecidableEq, Repr

def classify {n : Nat} (r : Row n) : RowKind :=
  if degree r ≤ 0 then .vacuous
  else if rowImpossible r then .impossible
  else if WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat
    then .clause else .arithmetic

def recognizedCheck (p : Instance) : Bool := p.rows.all (fun r =>
  decide (degree r ≤ 0) || decide
    (WeightedClause.lightMass (List.finRange p.n) (weights r) (degree r).toNat < (degree r).toNat))

theorem recognized_check_iff (p : Instance) : recognizedCheck p = true ↔ Recognized p := by
  simp [recognizedCheck,Recognized,List.all_eq_true,Bool.or_eq_true]

def Supported (p : Instance) : Prop := anyImpossible p = true ∨ Recognized p
def supportCheck (p : Instance) : Bool := anyImpossible p || recognizedCheck p
theorem support_check_iff (p : Instance) : supportCheck p = true ↔ Supported p := by
  simp only [supportCheck,Bool.or_eq_true,recognized_check_iff,Supported]
def supportDecision (p : Instance) : Decidable (Supported p) :=
  decidable_of_iff (supportCheck p = true) (support_check_iff p)

theorem impossible_recognized {n : Nat} (r : Row n) (impossible : rowImpossible r = true) :
    WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat :=
  Nat.lt_of_le_of_lt (WeightedClause.light_le_total _ _ _) (of_decide_eq_true impossible)

theorem classification_complete {n : Nat} (r : Row n) : classify r ≠ .arithmetic ↔
    degree r ≤ 0 ∨ WeightedClause.lightMass (List.finRange n) (weights r) (degree r).toNat < (degree r).toNat := by
  unfold classify
  split
  · next trivial => simp [trivial]
  · next active =>
    split
    · next impossible => simp [impossible_recognized r impossible]
    · split
      · next small => simp [small]
      · next general => simp [active,general]

theorem impossible_row {n : Nat} (r : Row n) (impossible : rowImpossible r = true)
    (w : Fin n → Bool) : ¬r.lhs w ≤ r.rhs := by
  have tooLarge : totalWeight r < (degree r).toNat := of_decide_eq_true impossible
  have positive : 0 < degree r := by
    have positiveNat : 0 < (degree r).toNat := by omega
    omega
  intro accepted
  have reached := (threshold_semantics r (by omega) w).mp accepted
  exact WeightedClause.impossible _ _ _ tooLarge _ reached

theorem source_empty (p : Instance) (impossible : anyImpossible p = true)
    (w : Solutions problem p) : False := by
  obtain ⟨r,member,bad⟩ := List.any_eq_true.mp impossible
  exact impossible_row r bad w.val ((accepts_iff p w.val).mp w.property r member)

def falseCNF : CNF := ⟨0,[[]]⟩
theorem false_empty (w : Solutions satProblem falseCNF) : False := by
  have accepted := w.property ⟨0,by decide⟩
  exact Bool.false_ne_true accepted

def output (p : Instance) : CNF := if anyImpossible p then falseCNF else formula p

def witnesses (p : Instance) (supported : Supported p) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (output p)) := by
  unfold output
  split
  · next impossible => exact FiniteResolution.empty (source_empty p impossible) false_empty
  · next regular => exact formulaWitnesses p (supported.resolve_left regular)

def sourceProblem : Problem where
  Instance := {p : Instance // Supported p}
  Witness p := Fin p.val.n → Bool
  valid p := accepts p.val

def reduction : ParsimoniousReduction sourceProblem satProblem where
  map p := output p.val
  witnesses p := witnesses p.val p.property

theorem count_eq (p : Instance) (supported : Supported p) :
    ILPCountBounds.models p = EncodingBounds.modelCount (output p).n (PalomarBridge.formula (output p)) := by
  classical
  letI : BEq (Solutions satProblem (output p)) := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq (Solutions satProblem (output p)) :=
    {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  have equal := witness_count_eq (witnesses p supported)
    (ILPCountBounds.modelEnumeration p) (OrdinaryCNF.enumeration (output p))
  simpa only [ILPCountBounds.modelEnumeration_length,OrdinaryCNF.enumeration_length] using equal

def bounded (p : Instance) : Nat × Complexity.SAT.CNF := FlatCompiler.output (output p)

def boundedWitnesses (p : Instance) (supported : Supported p) :
    WitnessEquiv (Solutions problem p) (Solutions FlatCompiler.flatProblem (bounded p)) :=
  (witnesses p supported).trans (FlatCompiler.reduction.witnesses (output p))

theorem bounded_count (p : Instance) (supported : Supported p) :
    EncodingBounds.modelCount (bounded p).1 (bounded p).2 = ILPCountBounds.models p :=
  (FiniteModels.compiled_count (output p)).trans (count_eq p supported).symm

theorem resolved_parameters (p : Instance) (impossible : anyImpossible p = true) :
    (output p).n = 0 ∧ (output p).clauses.length = 1 ∧
      ((output p).clauses.map List.length).sum = 0 := by
  have same : output p = falseCNF := by
    change (if anyImpossible p = true then falseCNF else formula p) = falseCNF
    exact ite_eq_left impossible
  rw [same]
  exact ⟨rfl,rfl,rfl⟩

theorem regular_parameters (p : Instance) (regular : anyImpossible p = false) :
    (output p).n = p.n ∧ (output p).clauses.length = (activeRows p).length ∧
      ((output p).clauses.map List.length).sum =
        ((activeRows p).map (fun r => ((List.finRange p.n).filter
          (WeightedClause.heavy (weights r) (degree r).toNat)).length)).sum := by
  have same : output p = formula p := by simp [output,regular]
  rw [same]
  exact formula_parameters p

def helpers (p : Instance) : Nat := FlatCompiler.auxiliaries (PalomarBridge.formula (output p))

theorem bounded_parameters (p : Instance) :
    (bounded p).1 = (output p).n + helpers p ∧
    (bounded p).2.length = (output p).clauses.length + 3*helpers p ∧
    FlatCompiler.literals (bounded p).2 = ((output p).clauses.map List.length).sum + 6*helpers p ∧
    (∀ c ∈ (bounded p).2, c.length≤3) ∧ FlatCompiler.Below (bounded p).1 (bounded p).2 := by
  have result := FlatCompiler.output_parameters (output p)
  have sourceClauses : (PalomarBridge.formula (output p)).length=(output p).clauses.length := by
    simp [PalomarBridge.formula]
  have sourceOccurrences : FlatCompiler.literals (PalomarBridge.formula (output p)) =
      ((output p).clauses.map List.length).sum := by
    simp [FlatCompiler.literals,PalomarBridge.formula,List.map_map,Function.comp_def]
  dsimp only at result
  rw [sourceClauses,sourceOccurrences] at result
  exact result

end NPFormal.ClausalFrontend
