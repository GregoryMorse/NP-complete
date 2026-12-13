import TileRealize
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal IndexedExactCover NumericRoutes
open SatExactCover (dead deadImpossible)
def impossible (p : Input) := ([] : Row p.val.n) ∈ LocalTupleClauses.clauses p.val

instance (p : Input) : Decidable (impossible p) := by unfold impossible; infer_instance

def target (p : Input) (e t : Bool) := if impossible p then dead else emit p e t

theorem deadLower (q : Instance) (no : ¬Nonempty (Solutions problem q)) :
    (measure dead).le (measure q) := by
  have pos : 1≤q.elements := by
    by_cases small : 1≤q.elements
    · exact small
    exfalso
    refine no ⟨⟨fun _ => false,?_⟩⟩
    intro i
    have := i.isLt
    omega
  exact ⟨Nat.zero_le _,pos,Nat.zero_le _⟩

theorem liveMinimum (p : Input) (e t : Bool) (live : ¬impossible p) (b : Cost)
    (rival : Portfolio e (LocalTupleClauses.clauses p.val) t b) :
    (measure (target p e t)).le ((base p.val.n).plus b) := by
  simp only [target,live,↓reduceIte]
  exact minimum p e t b rival

theorem noWord (p : Input) (h : impossible p) (w : Solutions threeSatProblem p) : False :=
  SatIndependentSet.impossible p.val h w

def solve : DecisionReduction threeSatProblem problem where
  map p := target p false false
  correct p := by
    unfold target
    split
    · next h =>
      exact ⟨fun ⟨w⟩ => (noWord p h w).elim,fun ⟨w⟩ => (deadImpossible w).elim⟩
    exact decision.correct p

def exactReduction : ParsimoniousReduction threeSatProblem problem where
  map p := target p true false
  witnesses p := by
    unfold target
    split
    · next h =>
      exact ⟨fun w => (noWord p h w).elim,fun w => (deadImpossible w).elim,
        fun w => (noWord p h w).elim,fun w => (deadImpossible w).elim⟩
    exact plain.witnesses p

def twice : UniformReduction threeSatProblem problem where
  map p := target p true true
  factor _ := 2
  positive _ := by decide
  witnesses p := by
    unfold target
    split
    · next h =>
      exact ⟨fun w => (deadImpossible w).elim,fun w => (noWord p h w.1).elim,
        fun w => (deadImpossible w).elim,fun w => (noWord p h w.1).elim⟩
    exact doubled.witnesses p

variable {S : Problem} (before : ParsimoniousReduction S threeSatProblem) (p : S.Instance)
def through := before.toUniform.trans twice

theorem decisionPath : Nonempty (Solutions S p) ↔ Nonempty (Solutions problem (target (before.map p) false false)) :=
  (before.preserves_decision p).trans (solve.correct _)

theorem exactCount (a : Enumeration (Solutions S p))
    [BEq (Solutions problem ((before.trans exactReduction).map p))]
    [LawfulBEq (Solutions problem ((before.trans exactReduction).map p))]
    (b : Enumeration (Solutions problem ((before.trans exactReduction).map p))) :
    a.values.length=b.values.length :=
  witness_count_eq ((before.trans exactReduction).witnesses p) a b

theorem twiceCount [BEq (Solutions S p)] [LawfulBEq (Solutions S p)]
    (a : Enumeration (Solutions S p)) (b : Enumeration (Solutions problem ((through before).map p))) :
    b.values.length=a.values.length*2 ∧ b.values.length/2=a.values.length :=
  ⟨uniform_count_eq ((through before).witnesses p) a b,
   uniform_count_recover ((through before).witnesses p) ((through before).positive p) a b⟩

end CoverTiles
