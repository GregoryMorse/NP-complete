import NPFormal.TraversalSymmetry
import NPFormal.FiniteGraphCounts
import NPFormal.SymmetricGraphs
set_option linter.unusedSimpArgs false

namespace NPFormal.BidirectedHamiltonian
open PermutationMatrix HamiltonianMatrix TraversalSymmetry

abbrev Instance := SymmetricGraphs.Instance

def sourceGraph (g : Instance) : HamiltonianEncoding.Instance := SymmetricGraphs.graph g

def targetGraph (g : Instance) : HamiltonianEncoding.Instance :=
  if 3≤g.n then ⟨g.n,true,g.adjacent⟩ else ⟨0,true,fun i => Fin.elim0 i⟩

def problem : Problem := SymmetricGraphs.problem

def sourceWitnesses (g : Instance) (large : 3≤g.n) :
    WitnessEquiv (Solutions problem g) (CanonicalCycles large g.adjacent) :=
  (HamiltonianEncoding.sourceWitnesses (sourceGraph g) large).trans (canonicalWitnesses large g.adjacent)

def targetWitnesses (g : Instance) (large : 3≤g.n) :
    WitnessEquiv (Solutions HamiltonianEncoding.problem (targetGraph g)) (RootedCycles (by omega) g.adjacent) := by
  have same : targetGraph g=(⟨g.n,true,g.adjacent⟩ : HamiltonianEncoding.Instance) := by
    simp only [targetGraph,ite_eq_left large]
  rw [same]
  exact (HamiltonianEncoding.sourceWitnesses _ (by change 2≤g.n; omega)).trans (directedWitnesses (by omega) g.adjacent)

def reduction : UniformReduction problem HamiltonianEncoding.problem where
  map := targetGraph
  factor _ := 2
  positive _ := by decide
  witnesses g := by
    by_cases large : 3≤g.n
    · exact ((targetWitnesses g large).trans (reversalTags large g.adjacent g.symmetric)).trans
        ((sourceWitnesses g large).symm.product (WitnessEquiv.refl (Fin 2)))
    · have sourceEmpty (w : Solutions problem g) : False :=
        HamiltonianEncoding.small_source (sourceGraph g) (by change ¬3≤g.n; exact large) w
      have targetEmpty (w : Solutions HamiltonianEncoding.problem (targetGraph g)) : False := by
        have same : targetGraph g=(⟨0,true,fun i => Fin.elim0 i⟩ : HamiltonianEncoding.Instance) := by
          simp only [targetGraph,ite_eq_right large]
        rw [same] at w
        exact HamiltonianEncoding.small_source _ (by decide) w
      exact {
        encode w := (targetEmpty w).elim
        decode w := (sourceEmpty w.1).elim
        decode_encode w := (targetEmpty w).elim
        encode_decode w := (sourceEmpty w.1).elim }

theorem parameters (g : Instance) (large : 3≤g.n) :
    (targetGraph g).n=g.n ∧
    (HamiltonianBounds.arcs (targetGraph g).adjacent).length=(FiniteGraphCounts.edges g.adjacent).length*2 := by
  have same : targetGraph g=(⟨g.n,true,g.adjacent⟩ : HamiltonianEncoding.Instance) := by
    simp only [targetGraph,ite_eq_left large]
  rw [same]
  exact ⟨rfl,FiniteGraphCounts.doubled g.adjacent g.symmetric⟩

theorem vertex_optimum (g : Instance) (large : 3≤g.n) (N : Nat) (retain : Fin g.n → Fin N)
    (injective : ∀ a b, retain a=retain b → a=b) : (targetGraph g).n≤N := by
  rw [(parameters g large).1]
  exact FiniteGraphCounts.retained_vertices retain injective

theorem recover_count (g : Instance) [BEq (Solutions problem g)] [LawfulBEq (Solutions problem g)]
    (source : Enumeration (Solutions problem g)) (target : Enumeration (Solutions HamiltonianEncoding.problem (targetGraph g))) :
    target.values.length/2=source.values.length := by
  let e : WitnessEquiv (Solutions HamiltonianEncoding.problem (targetGraph g)) (Solutions problem g × Fin 2) :=
    reduction.witnesses g
  exact uniform_count_recover e (by decide) source target

end NPFormal.BidirectedHamiltonian
