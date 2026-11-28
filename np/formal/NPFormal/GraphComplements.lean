import NPFormal.SymmetricGraphs
import NPFormal.FiniteGraphCounts
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphComplements

def complement (g : SymmetricGraphs.Instance) : SymmetricGraphs.Instance where
  n := g.n
  adjacent u v := if u=v then false else !(g.adjacent u v)
  symmetric u v := by
    by_cases same : u=v
    · subst v; simp
    · simp only [ite_eq_right same,ite_eq_right (Ne.symm same),g.symmetric u v]

theorem offdiagonal (g : SymmetricGraphs.Instance) (u v : Fin g.n) (different : u≠v) :
    (complement g).adjacent u v= !(g.adjacent u v) := by
  change (if u=v then false else !(g.adjacent u v))= !(g.adjacent u v)
  exact ite_eq_right different

theorem diagonal (g : SymmetricGraphs.Instance) (u : Fin g.n) :
    (complement g).adjacent u u=false := by simp [complement]

theorem double_offdiagonal (g : SymmetricGraphs.Instance) (u v : Fin g.n) (different : u≠v) :
    (complement (complement g)).adjacent u v=g.adjacent u v := by
  change (if u=v then false else !(if u=v then false else !(g.adjacent u v)))=g.adjacent u v
  simp [different]

theorem double_irreflexive (g : SymmetricGraphs.Instance) (noLoops : ∀ u, g.adjacent u u=false)
    (u v : Fin g.n) : (complement (complement g)).adjacent u v=g.adjacent u v := by
  by_cases same : u=v
  · subst v
    exact (diagonal (complement g) u).trans (noLoops u).symm
  · exact double_offdiagonal g u v same

def edgeCount (g : SymmetricGraphs.Instance) : Nat := (FiniteGraphCounts.edges g.adjacent).length

theorem edge_partition (g : SymmetricGraphs.Instance) :
    edgeCount (complement g)+edgeCount g=g.n*(g.n-1)/2 := by
  have same : ((PermutationMatrix.pairs g.n).filter (fun p => (complement g).adjacent p.1 p.2))=
      ((PermutationMatrix.pairs g.n).filter (fun p => !(g.adjacent p.1 p.2))) := by
    apply List.filter_congr
    intro p member
    have less := (PermutationMatrix.mem_pairs g.n p.1 p.2).mp member
    have different : p.1≠p.2 := by
      intro equal
      have equalValues := congrArg Fin.val equal
      omega
    exact offdiagonal g p.1 p.2 different
  change ((PermutationMatrix.pairs g.n).filter (fun p => (complement g).adjacent p.1 p.2)).length+
    ((PermutationMatrix.pairs g.n).filter (fun p => g.adjacent p.1 p.2)).length=_
  rw [same]
  have total := FiniteRegions.card_complement (PermutationMatrix.pairs g.n) (fun p => g.adjacent p.1 p.2)
  change ((PermutationMatrix.pairs g.n).filter (fun p => !(g.adjacent p.1 p.2))).length+
    ((PermutationMatrix.pairs g.n).filter (fun p => g.adjacent p.1 p.2)).length=_ at total
  exact total.trans (FinitePairCounts.pairs_length g.n)

theorem edge_count (g : SymmetricGraphs.Instance) :
    edgeCount (complement g)=g.n*(g.n-1)/2-edgeCount g := by
  have total := edge_partition g
  omega

theorem edge_bound (g : SymmetricGraphs.Instance) : edgeCount g≤g.n*(g.n-1)/2 := by
  have total := edge_partition g
  omega

end NPFormal.GraphComplements
