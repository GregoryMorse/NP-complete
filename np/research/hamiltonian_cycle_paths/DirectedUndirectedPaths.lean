import DirectedCyclePaths
import OneLeafCyclePath

namespace NPFormal.DirectedUndirectedPaths

open PermutationMatrix HamiltonianMatrix TraversalSymmetry

/-- In the split graph the canonical root block begins with ports 0 and 1. -/
def seamWitnesses {n : Nat} (live : 2 ≤ n) (source : Fin n → Fin n → Bool) :
    WitnessEquiv (CanonicalCycles (by omega : 3 ≤ n*3) (SplitPathGraph.adjacent source))
      (SeamRotation.AcrossSeam (by omega : 2 ≤ n*3) (SplitPathGraph.adjacent source)) where
  encode p := ⟨p.val.val,p.val.property.1,by
    have block := SplitPathContraction.root_block live source p.val.val
      p.val.property.1 p.property p.val.property.2
    simpa only [SplitPathGraph.first_port live] using block (1 : Fin 3)
    ,p.val.property.2⟩
  decode p := ⟨⟨p.val,p.property.1,p.property.2.2⟩,by
    have short : 2 ≤ n*3 := by omega
    change (p.val.val (first (n*3) short)).val < (p.val.val (last (n*3) short)).val
    rw [p.property.2.1]
    have nonzero : (p.val.val (last (n*3) short)).val ≠ 0 := by
      intro atZero
      have same : p.val.val (last (n*3) short) = p.val.val (zero (n*3) short) :=
        (Fin.ext atZero).trans p.property.1.symm
      have forbidden := congrArg Fin.val (p.val.property.1 _ _ same)
      change n*3-1 = 0 at forbidden
      omega
    have nonone : (p.val.val (last (n*3) short)).val ≠ 1 := by
      intro atOne
      have same : p.val.val (last (n*3) short) = p.val.val (first (n*3) short) :=
        (Fin.ext atOne).trans p.property.2.1.symm
      have forbidden := congrArg Fin.val (p.val.property.1 _ _ same)
      change n*3-1 = 1 at forbidden
      omega
    change 1 < (p.val.val (last (n*3) short)).val
    omega⟩
  decode_encode p := Subtype.ext (Subtype.ext rfl)
  encode_decode p := Subtype.ext rfl

private theorem seam {n : Nat} (live : 2 ≤ n) (source : Fin n → Fin n → Bool) :
    SplitPathGraph.adjacent source (zero (n*3) (by omega)) (first (n*3) (by omega)) = true := by
  rw [← SplitPathGraph.zero_port live, ← SplitPathGraph.first_port live, SplitPathGraph.adjacent_ports]
  simp [SplitPathGraph.portAdjacent, SplitPathGraph.internal]

private theorem seam_neighbors {n : Nat} (live : 2 ≤ n) (source : Fin n → Fin n → Bool)
    (v : Fin (n*3)) (edge : SplitPathGraph.adjacent source (first (n*3) (by omega)) v = true) :
    v = zero (n*3) (by omega) ∨ v = (SplitPathGraph.coordinates n).encode (zero n live,2) := by
  rw [← SplitPathGraph.first_port live] at edge
  simpa only [SplitPathGraph.zero_port live] using
    SplitPathGraph.flat_middle_neighbors source (zero n live) v edge

def nontrivialTarget (g : DirectedSplit.Instance) (live : 2 ≤ g.n) : HamiltonianEncoding.Instance :=
  ⟨g.n*3+1,false,OneLeafCyclePath.adjacent (by omega) (SplitPathGraph.adjacent g.adjacent)⟩

def target (g : DirectedSplit.Instance) : HamiltonianEncoding.Instance :=
  if live : 2 ≤ g.n then nontrivialTarget g live else ⟨2,false,fun _ _ => false⟩

def reduction : ParsimoniousReduction DirectedSplit.problem PathCycleSemantics.problem where
  map := target
  witnesses g := by
    by_cases live : 2 ≤ g.n
    · rw [show target g = nontrivialTarget g live by simp [target,live]]
      exact (DirectedSplit.sourceWitnesses g live).trans <|
        (DirectedSplit.expandedWitnesses live g.adjacent).trans <|
        (seamWitnesses live g.adjacent).trans <|
        OneLeafCyclePath.witnesses (by omega) (SplitPathGraph.adjacent g.adjacent)
          (SplitPathGraph.symmetric g.adjacent) _ (seam_neighbors live g.adjacent) (seam live g.adjacent)
    · rw [show target g = ⟨2,false,fun _ _ => false⟩ by simp [target,live]]
      have sourceEmpty (w : Solutions DirectedSplit.problem g) : False :=
        HamiltonianEncoding.small_source (DirectedSplit.sourceGraph g)
          (by simpa only [DirectedSplit.sourceGraph,ite_true] using live) w
      have targetEmpty (w : Solutions PathCycleSemantics.problem ⟨2,false,fun _ _ => false⟩) : False := by
        have edge := w.property.1 (0 : Fin 2) (1 : Fin 2) rfl
        contradiction
      exact {
        encode w := (sourceEmpty w).elim
        decode w := (targetEmpty w).elim
        decode_encode w := (sourceEmpty w).elim
        encode_decode w := (targetEmpty w).elim }

theorem vertices (g : DirectedSplit.Instance) (live : 2 ≤ g.n) :
    (target g).n = 3*g.n+1 := by
  rw [show target g = nontrivialTarget g live by simp [target,live]]
  change g.n*3+1 = 3*g.n+1
  omega

end NPFormal.DirectedUndirectedPaths
