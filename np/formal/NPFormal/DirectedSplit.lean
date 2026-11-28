import NPFormal.SplitPathContraction
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.DirectedSplit
open PermutationMatrix HamiltonianMatrix TraversalSymmetry SplitPathGraph SplitPathContraction

structure Instance where
  n : Nat
  adjacent : Fin n → Fin n → Bool

def sourceGraph (g : Instance) : HamiltonianEncoding.Instance := ⟨g.n,true,g.adjacent⟩

def targetGraph (g : Instance) : HamiltonianEncoding.Instance :=
  if 2≤g.n then ⟨g.n*3,false,SplitPathGraph.adjacent g.adjacent⟩
  else ⟨0,false,fun i => Fin.elim0 i⟩

def problem : Problem where
  Instance := Instance
  Witness g := Permutation g.n
  valid g p := HamiltonianEncoding.accepts (sourceGraph g) p

def expandedWitnesses {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool) :
    WitnessEquiv (RootedCycles large source) (CanonicalCycles (by omega : 3≤n*3) (adjacent source)) where
  encode p := ⟨⟨expanded p.val,expanded_rooted large p.val p.property.1,
    expanded_traversal large source p.val p.property.2⟩,expanded_oriented large p.val p.property.1⟩
  decode p :=
    let blocks := all_blocks large source p.val.val p.val.property.1 p.property p.val.property.2
    ⟨contracted p.val.val blocks,contracted_rooted large p.val.val blocks p.val.property.1,
      contracted_traversal large source p.val.val blocks p.val.property.2⟩
  decode_encode p := Subtype.ext (contracted_expansion p.val
    (all_blocks large source (expanded p.val) (expanded_rooted large p.val p.property.1)
      (expanded_oriented large p.val p.property.1) (expanded_traversal large source p.val p.property.2)))
  encode_decode p := Subtype.ext (Subtype.ext (reconstructed p.val.val
    (all_blocks large source p.val.val p.val.property.1 p.property p.val.property.2)))

def sourceWitnesses (g : Instance) (large : 2≤g.n) :
    WitnessEquiv (Solutions problem g) (RootedCycles large g.adjacent) :=
  (HamiltonianEncoding.sourceWitnesses (sourceGraph g) large).trans (directedWitnesses large g.adjacent)

def targetWitnesses (g : Instance) (large : 2≤g.n) :
    WitnessEquiv (Solutions HamiltonianEncoding.problem (targetGraph g))
      (CanonicalCycles (by omega : 3≤g.n*3) (adjacent g.adjacent)) := by
  have same : targetGraph g=(⟨g.n*3,false,adjacent g.adjacent⟩ : HamiltonianEncoding.Instance) := by
    simp only [targetGraph,ite_eq_left large]
  rw [same]
  exact (HamiltonianEncoding.sourceWitnesses _ (by change 3≤g.n*3; omega)).trans
    (canonicalWitnesses (by omega) (adjacent g.adjacent))

def reduction : ParsimoniousReduction problem HamiltonianEncoding.problem where
  map := targetGraph
  witnesses g := by
    by_cases large : 2≤g.n
    · exact ((sourceWitnesses g large).trans (expandedWitnesses large g.adjacent)).trans
        (targetWitnesses g large).symm
    · have sourceEmpty (w : Solutions problem g) : False :=
        HamiltonianEncoding.small_source (sourceGraph g) (by simpa only [sourceGraph,ite_true] using large) w
      have targetEmpty (w : Solutions HamiltonianEncoding.problem (targetGraph g)) : False := by
        have same : targetGraph g=(⟨0,false,fun i => Fin.elim0 i⟩ : HamiltonianEncoding.Instance) := by
          simp only [targetGraph,ite_eq_right large]
        rw [same] at w
        exact HamiltonianEncoding.small_source _ (by decide) w
      exact {
        encode w := (sourceEmpty w).elim
        decode w := (targetEmpty w).elim
        decode_encode w := (sourceEmpty w).elim
        encode_decode w := (targetEmpty w).elim }

theorem vertices (g : Instance) (large : 2≤g.n) : (targetGraph g).n=g.n*3 := by
  simp only [targetGraph,ite_eq_left large]

theorem count_eq (g : Instance)
    [BEq (Solutions HamiltonianEncoding.problem (targetGraph g))]
    [LawfulBEq (Solutions HamiltonianEncoding.problem (targetGraph g))]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (targetGraph g))) :
    source.values.length=target.values.length := by
  let e : WitnessEquiv (Solutions problem g) (Solutions HamiltonianEncoding.problem (targetGraph g)) :=
    reduction.witnesses g
  exact witness_count_eq e source target

end NPFormal.DirectedSplit
