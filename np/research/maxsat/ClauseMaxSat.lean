import ClauseFrontier
import CNFIndependentTag
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ClauseMaxSat
open ClauseFrontier MaxSatBridge
variable {P Q : Problem}

def forgetWidth : ParsimoniousReduction NumericRoutes.threeSatProblem satProblem :=
  ⟨Subtype.val, fun _ => WitnessEquiv.refl _⟩

/-- The two endpoints use sat and weightedSat. The prefix is fixed throughout. -/
def exactRoute (head : ParsimoniousReduction P satProblem)
    (tail : ParsimoniousReduction satProblem Q) : ParsimoniousReduction P Q :=
  (head.trans reduction).trans tail

def tagged (head : ParsimoniousReduction P satProblem)
    (tail : ParsimoniousReduction satProblem Q) : UniformReduction P Q where
  map p := tail.map (CNFIndependentTag.emit (output (head.map p)))
  factor _ := 2
  positive _ := by decide
  witnesses p :=
    let f := output (head.map p)
    let tags := CNFIndependentTag.lift f ((head.trans reduction).witnesses p)
    ((tail.witnesses (CNFIndependentTag.emit f)).symm.trans tags.symm).trans
      ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)

theorem tag_lengths (f : CNF) :
    (CNFIndependentTag.emit f).clauses.map List.length=f.clauses.map List.length := by
  have base : (CNFIndependentTag.signed f).map List.length=f.clauses.map List.length := by
    simp [CNFIndependentTag.signed,List.map_map,Function.comp_def]
  simp only [CNFIndependentTag.emit,FiniteCNF.formula,List.map_map,Function.comp_def,List.length_map]
  exact (GadgetSubstitution.substitution_sizes _ (CNFIndependentTag.signed f)).2.trans base

def emit (f : CNF) (strict : Bool) : CNF := if strict then CNFIndependentTag.emit f else f

/-- A competitor keeps the same original bits and uses independent tag bits.
    Its ordinary threshold is its row count. The weighted layout requires all rows. -/
structure Costs (f g : CNF) (extra : Nat) : Prop where
  variables : f.n≤g.n+extra
  count : f.clauses.length≤g.clauses.length
  mass : ClauseFrontier.occurrences f.clauses≤ClauseFrontier.occurrences g.clauses
  widest : width f.clauses≤width g.clauses
  signed : thresholdBits (unweighted f)≤thresholdBits (unweighted g)
  payload : weightedPayload (allHard f)≤weightedPayload (allHard g)

theorem endpoints (p : CNF) (ys : Tape p.n) (h : Smaller (rows p) ys)
    (strict : Bool) (extra : Nat) (legal : strict=true → 1<2^extra) :
    Costs (emit (output p) strict) ⟨p.n,ys⟩ extra := by
  have bits : strict.toNat≤extra := by
    cases strict with
    | false => exact Nat.zero_le _
    | true =>
      have pos := legal rfl
      cases extra with
      | zero => simp at pos
      | succ e => exact Nat.succ_pos _
  have lengths : (emit (output p) strict).clauses.map List.length=(rows p).map List.length := by
    cases strict
    · rfl
    · exact tag_lengths (output p)
  have count : (emit (output p) strict).clauses.length≤ys.length := by
    have eq := congrArg List.length lengths
    simp only [List.length_map] at eq
    rw [eq]
    exact h.count
  constructor
  · cases strict <;> exact Nat.add_le_add_left bits p.n
  · exact count
  · unfold ClauseFrontier.occurrences
    rw [lengths]
    exact h.mass
  · unfold width
    rw [lengths]
    exact h.widest
  · apply SignedWidths.minimum _ _ (SignedWidths.positive (ys.length : Int))
    have cap := (SignedWidths.fits_width (ys.length : Int)).2
    have nonneg : 0≤Int.ofNat (2^(SignedWidths.width (ys.length : Int)-1)) := Int.natCast_nonneg _
    simp only [unweighted,SignedWidths.fits] at *
    constructor <;> omega
  · rw [(weighted_parameters _).2.2.2.2.2.2,(weighted_parameters _).2.2.2.2.2.2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 count) 1

theorem local_optimum (p : CNF) (ys : Tape p.n)
    (a : covers (LocalTupleClauses.clauses p) ys) (b : covers ys (LocalTupleClauses.clauses p))
    (strict : Bool) (extra : Nat) (legal : strict=true → 1<2^extra) :
    Costs (emit (output p) strict) ⟨p.n,ys⟩ extra :=
  endpoints p ys (local_minimum p ys a b) strict extra legal

theorem semantic_optimum (p : CNF) (ys : Tape p.n) (point : Row p.n → Fin p.n → Bool)
    (critical : Critical (rows p) point)
    (same : ∀ w, p.Satisfied w ↔ ∀ q∈ys,hit w q=true)
    (strict : Bool) (extra : Nat) (legal : strict=true → 1<2^extra) :
    Costs (emit (output p) strict) ⟨p.n,ys⟩ extra :=
  endpoints p ys (semantic_minimum p ys point critical same) strict extra legal

theorem fixed_prefix (head : ParsimoniousReduction P satProblem) (p : P.Instance) (strict : Bool) :
    Costs (emit (output (head.map p)) strict) (head.map p) strict.toNat := by
  apply endpoints _ _ (raw_dominance (head.map p))
  intro h
  subst strict
  decide

end NPFormal.ClauseMaxSat
