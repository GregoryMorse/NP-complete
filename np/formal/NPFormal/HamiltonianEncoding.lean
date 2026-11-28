import NPFormal.HamiltonianMatrix
import NPFormal.FiniteCNF
set_option linter.unusedSimpArgs false

namespace NPFormal.HamiltonianEncoding
open GadgetSubstitution PermutationMatrix HamiltonianMatrix

/-- The theorem permits any Boolean adjacency table. Python's simple graph
    representation supplies loop-free tables, symmetric when undirected. -/
structure Instance where
  n : Nat
  directed : Bool
  adjacent : Fin n → Fin n → Bool

def accepts (g : Instance) (p : Permutation g.n) : Prop :=
  if large : (if g.directed then 2 else 3)≤g.n then Valid g.adjacent g.directed large p else False

def problem : Problem where
  Instance := Instance
  Witness g := Permutation g.n
  valid := accepts

def coordinate (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) :
    WitnessEquiv (Fin g.n × Fin g.n) (Fin (g.n*g.n)) :=
  WitnessEquiv.finProduct g.n g.n (by
    have bound : 2≤(if g.directed then 2 else 3) := by split <;> decide
    omega)

def largeOutput (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) : NPFormal.CNF :=
  FiniteCNF.formula (g.n*g.n)
    (FiniteCNF.reindex (coordinate g large) (rows g.adjacent g.directed large))

def output (g : Instance) : NPFormal.CNF :=
  if large : (if g.directed then 2 else 3)≤g.n then largeOutput g large else ⟨0,[[]]⟩

def largeWitnesses (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) :
    WitnessEquiv {p : Permutation g.n // Valid g.adjacent g.directed large p}
      (Solutions satProblem (largeOutput g large)) :=
  (matrixWitnesses g.adjacent g.directed large).trans
    (FiniteCNF.matrixToSAT g.n (by
      have bound : 2≤(if g.directed then 2 else 3) := by split <;> decide
      omega) (rows g.adjacent g.directed large))

theorem small_source (g : Instance) (small : ¬(if g.directed then 2 else 3)≤g.n)
    (w : Solutions problem g) : False := by
  have h := w.property
  change accepts g w.val at h
  simp only [accepts,dite_eq_right small] at h

theorem false_target (w : Solutions satProblem (⟨0,[[]]⟩ : NPFormal.CNF)) : False := by
  have bad := (PalomarBridge.satisfied_iff_all (⟨0,[[]]⟩ : NPFormal.CNF) w.val).mp w.property
  simp at bad

def sourceWitnesses (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) :
    WitnessEquiv (Solutions problem g) {p : Permutation g.n // Valid g.adjacent g.directed large p} where
  encode w := ⟨w.val,by
    have h := w.property
    change accepts g w.val at h
    simpa only [accepts,dite_eq_left large] using h⟩
  decode w := ⟨w.val,by
    change accepts g w.val
    simpa only [accepts,dite_eq_left large] using w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

/-- H01's ordinary rooted/canonical position matrix, including the exact
    small-graph false target. Every satisfying full assignment is represented. -/
def reduction : ParsimoniousReduction problem satProblem where
  map := output
  witnesses g := by
    by_cases large : (if g.directed then 2 else 3)≤g.n
    · simpa only [output,dite_eq_left large] using (sourceWitnesses g large).trans (largeWitnesses g large)
    · have target : output g=(⟨0,[[]]⟩ : NPFormal.CNF) := by simp only [output,dite_eq_right large]
      rw [target]
      exact {
        encode w := (small_source g large w).elim
        decode w := (false_target w).elim
        decode_encode w := (small_source g large w).elim
        encode_decode w := (false_target w).elim }

/-- This composition is a proof interface. Python emits the same prefix
    clauses inline and does not dispatch through an intermediate SAT reducer. -/
def threeReduction : ParsimoniousReduction problem FlatCompiler.flatProblem :=
  reduction.trans FlatCompiler.reduction

theorem count_eq (g : Instance) [BEq (Solutions satProblem (output g))]
    [LawfulBEq (Solutions satProblem (output g))]
    (source : Enumeration (Solutions problem g)) (target : Enumeration (Solutions satProblem (output g))) :
    target.values.length=source.values.length :=
  by
    let e : WitnessEquiv (Solutions problem g) (Solutions satProblem (output g)) := reduction.witnesses g
    exact (witness_count_eq e source target).symm

end NPFormal.HamiltonianEncoding
