import NPFormal.Sat3
import Complexity.SAT

/-! Adapter to the reviewed Palomar SAT module. Its total Nat assignments are
used for decision semantics only; counted witnesses remain Fin f.n assignments.
The upstream machine and NP-completeness proofs are not imported here. -/

namespace NPFormal
namespace PalomarBridge

abbrev Upstream := Complexity.SAT.CNF

def literal {n : Nat} (l : Literal n) : Complexity.SAT.Literal :=
  ⟨l.index.val, l.positive⟩

def formula (f : CNF) : Upstream := f.clauses.map (List.map literal)

def restrict (n : Nat) (a : Nat → Bool) : Fin n → Bool := fun i => a i.val

def extend {n : Nat} (a : Fin n → Bool) : Nat → Bool :=
  fun i => if h : i < n then a ⟨i,h⟩ else false

theorem restrict_extend {n : Nat} (a : Fin n → Bool) : restrict n (extend a) = a := by
  funext i
  simp [restrict, extend, i.isLt]

theorem eval_formula (f : CNF) (a : Nat → Bool) :
    Complexity.SAT.evalCNF a (formula f) =
      f.clauses.all (fun c => c.any (fun l => l.eval (restrict f.n a))) := by
  simp only [formula, Complexity.SAT.evalCNF, List.all_map,
    Function.comp_def, Complexity.SAT.evalClause, List.any_map, literal,
    Complexity.SAT.evalLiteral, Literal.eval, restrict]
  rfl

theorem satisfied_iff_all (f : CNF) (a : Fin f.n → Bool) :
    f.Satisfied a ↔ f.clauses.all (fun c => c.any (fun l => l.eval a)) = true := by
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
    simpa only [clauseValues, List.any_map, Function.comp_def, id_eq, hj] using h j
  · intro h j
    have hc : f.clauses.get j ∈ f.clauses := List.mem_iff_get.mpr ⟨j,rfl⟩
    have hh := List.all_eq_true.mp h _ hc
    simpa only [clauseValues, List.any_map, Function.comp_def, id_eq] using hh

theorem eval_iff (f : CNF) (a : Nat → Bool) :
    Complexity.SAT.evalCNF a (formula f) = true ↔ f.Satisfied (restrict f.n a) := by
  rw [eval_formula, satisfied_iff_all]

/-- The encoding bridge preserves decision semantics for every declared n,
including unused variables, empty formulas and empty clauses. It does not
identify the infinite total-assignment space with our finite witness space. -/
theorem satisfiable_iff (f : CNF) :
    Complexity.SAT.Satisfiable (formula f) ↔ Nonempty (Solutions satProblem f) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨⟨restrict f.n a, (eval_iff f a).mp ha⟩⟩
  · rintro ⟨⟨a,ha⟩⟩
    change Fin f.n → Bool at a
    change f.Satisfied a at ha
    refine ⟨extend a, (eval_iff f _).mpr ?_⟩
    simpa only [restrict_extend] using ha

theorem encoded_sat_iff (f : CNF) :
    Complexity.SAT.SAT (Complexity.SAT.encode (formula f)) ↔
      Nonempty (Solutions satProblem f) := by
  rw [Complexity.SAT.SAT_encode_iff, satisfiable_iff]

theorem width_preserved (f : CNF) (k : Nat)
    (h : ∀ c ∈ f.clauses, c.length ≤ k) :
    ∀ c ∈ formula f, c.length ≤ k := by
  intro c hc
  obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hc
  simpa only [List.length_map] using h old hold

theorem encoded_three_sat_iff (f : CNF)
    (h : ∀ c ∈ f.clauses, c.length ≤ 3) :
    Complexity.SAT.ThreeSAT (Complexity.SAT.encode (formula f)) ↔
      Nonempty (Solutions satProblem f) := by
  rw [Complexity.SAT.ThreeSAT_encode_iff, satisfiable_iff]
  exact and_iff_right (width_preserved f 3 h)

end PalomarBridge
end NPFormal
