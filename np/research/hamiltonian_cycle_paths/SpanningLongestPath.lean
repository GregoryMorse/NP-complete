import DirectedCyclePaths
import NPFormal.GraphMap.CompactMapWitnesses

namespace NPFormal.SpanningLongestPath

open PermutationMatrix

structure Instance where
  n : Nat
  adjacent : Fin n → Fin n → Bool
  minimum : Nat

def Simple {len n : Nat} (word : Fin len → Fin n) : Prop :=
  ∀ i j, word i = word j → i = j

def Consecutive {len n : Nat} (adjacent : Fin n → Fin n → Bool) (word : Fin len → Fin n) : Prop :=
  ∀ i j, j.val = i.val+1 → adjacent (word i) (word j) = true

def Forward {len n : Nat} (word : Fin len → Fin n) : Prop :=
  ∀ i j, i.val = 0 → j.val+1 = len → 2 ≤ len → (word i).val < (word j).val

def problem : Problem where
  Instance := Instance
  Witness g := Σ len : Nat, Fin len → Fin g.n
  valid g w := g.minimum ≤ w.1 ∧ w.1 ≤ g.n ∧ Simple w.2 ∧ Consecutive g.adjacent w.2 ∧ Forward w.2

def target (g : HamiltonianEncoding.Instance) : Instance :=
  ⟨g.n,g.adjacent,g.n⟩

theorem spanning_length (g : HamiltonianEncoding.Instance) (w : Solutions problem (target g)) :
    w.val.1 = g.n :=
  Nat.le_antisymm w.property.2.1 w.property.1

private def encode (g : HamiltonianEncoding.Instance) (unoriented : g.directed = false)
    (p : Solutions PathCycleSemantics.problem g) : Solutions problem (target g) :=
  ⟨⟨g.n,p.val.val⟩,Nat.le_refl _,Nat.le_refl _,p.val.property.1,p.property.1,p.property.2 unoriented⟩

private def ofSpanning (g : HamiltonianEncoding.Instance)
    (w : Fin g.n → Fin g.n)
    (valid : problem.valid (target g) ⟨g.n,w⟩) :
    Solutions PathCycleSemantics.problem g :=
  ⟨⟨w,valid.2.2.1,CompactMapWitnesses.endomap_surjective g.n w valid.2.2.1⟩,
    valid.2.2.2.1,fun _ => valid.2.2.2.2⟩

private def decode (g : HamiltonianEncoding.Instance) (w : Solutions problem (target g)) :
    Solutions PathCycleSemantics.problem g := by
  rcases w with ⟨⟨len,word⟩,valid⟩
  have eqLen : len = g.n := spanning_length g ⟨⟨len,word⟩,valid⟩
  subst len
  exact ofSpanning g word valid

/-- For a nonempty undirected graph, setting the Python walk threshold to its
order makes the minimum length equal to the order and leaves the vertex word unchanged. -/
def witnesses (g : HamiltonianEncoding.Instance) (unoriented : g.directed = false) :
    WitnessEquiv (Solutions PathCycleSemantics.problem g) (Solutions problem (target g)) where
  encode := encode g unoriented
  decode := decode g
  decode_encode p := Subtype.ext (Subtype.ext rfl)
  encode_decode w := by
    rcases w with ⟨⟨len,word⟩,valid⟩
    have eqLen : len = g.n := spanning_length g ⟨⟨len,word⟩,valid⟩
    subst len
    rfl

end NPFormal.SpanningLongestPath
