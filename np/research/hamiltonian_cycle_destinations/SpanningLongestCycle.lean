import NPFormal.TraversalSymmetry
import NPFormal.GraphMap.CompactMapWitnesses
import SpanningLongestPath

set_option autoImplicit false

namespace NPFormal.SpanningLongestCycle

open HamiltonianMatrix PermutationMatrix TraversalSymmetry

def around {len n : Nat} (adjacent : Fin n → Fin n → Bool) (word : Fin len → Fin n) : Prop :=
  ∀ i, adjacent (word i) (word (next i)) = true

theorem around_iff {len n : Nat} (large : 3 ≤ len)
    (adjacent : Fin n → Fin n → Bool) (word : Fin len → Fin n) :
    around adjacent word ↔ SpanningLongestPath.Consecutive adjacent word ∧
      adjacent (word (last len (by omega))) (word (zero len (by omega))) = true := by
  have final : next (last len (by omega)) = zero len (by omega) := by
    apply Fin.ext
    change (len-1+1)%len = 0
    rw [show len-1+1=len by omega,Nat.mod_self]
  constructor
  · intro circular
    refine ⟨?_,?_⟩
    · intro i j step
      have advance : next i = j := by
        apply Fin.ext
        change (i.val+1)%len = j.val
        rw [← step,Nat.mod_eq_of_lt j.isLt]
      simpa only [advance] using circular i
    · simpa only [final] using circular (last len (by omega))
  · rintro ⟨linear,closing⟩ i
    by_cases prior : i.val+1 < len
    · let j : Fin len := ⟨i.val+1,prior⟩
      have advance : next i = j := Fin.ext (Nat.mod_eq_of_lt prior)
      rw [advance]
      exact linear i j rfl
    · have finish : i = last len (by omega) := by
        apply Fin.ext
        change i.val = len-1
        have bound := i.isLt
        omega
      rw [finish,final]
      exact closing

/-- In a variable-length tour, the root is the least *visited* label. -/
def canonical {len n : Nat} (large : 3 ≤ len) (word : Fin len → Fin n) : Prop :=
  (∀ i, (word (zero len (by omega))).val ≤ (word i).val) ∧
    (word (first len (by omega))).val < (word (last len (by omega))).val

def problem : Problem where
  Instance := SpanningLongestPath.Instance
  Witness g := Σ len : Nat, Fin len → Fin g.n
  valid g w := ∃ large : 3 ≤ w.1,
    g.minimum ≤ w.1 ∧ w.1 ≤ g.n ∧ SpanningLongestPath.Simple w.2 ∧
      around g.adjacent w.2 ∧ canonical large w.2

def target (g : HamiltonianEncoding.Instance) : SpanningLongestPath.Instance :=
  ⟨g.n,g.adjacent,g.n⟩

theorem spanning_length (g : HamiltonianEncoding.Instance) (w : Solutions problem (target g)) :
    w.val.1 = g.n := by
  obtain ⟨_,lower,upper,_⟩ := w.property
  exact Nat.le_antisymm upper lower

private def encode (g : HamiltonianEncoding.Instance) (large : 3 ≤ g.n)
    (p : CanonicalCycles large g.adjacent) : Solutions problem (target g) :=
  ⟨⟨g.n,p.val.val.val⟩,large,Nat.le_refl _,Nat.le_refl _,p.val.val.property.1,
    p.val.property.2,⟨fun i => by
      have atZero : p.val.val.val (zero g.n (by omega)) = zero g.n (by omega) := p.val.property.1
      change (p.val.val.val (zero g.n (by omega))).val ≤ (p.val.val.val i).val
      rw [atZero]
      exact Nat.zero_le _,
      p.property⟩⟩

private def ofSpanning (g : HamiltonianEncoding.Instance) (large : 3 ≤ g.n)
    (word : Fin g.n → Fin g.n) (valid : problem.valid (target g) ⟨g.n,word⟩) :
    CanonicalCycles large g.adjacent := by
  let facts : (target g).minimum ≤ g.n ∧ g.n ≤ (target g).n ∧
      SpanningLongestPath.Simple word ∧ around g.adjacent word ∧ canonical large word :=
    Exists.elim valid (fun _ facts => facts)
  let covering := CompactMapWitnesses.endomap_surjective g.n word facts.2.2.1
  refine ⟨⟨⟨word,facts.2.2.1,covering⟩,?_,facts.2.2.2.1⟩,facts.2.2.2.2.2⟩
  obtain ⟨i,hit⟩ := covering (zero g.n (by omega))
  have rootLeast := facts.2.2.2.2.1 i
  rw [hit] at rootLeast
  exact Fin.ext (Nat.le_antisymm rootLeast (Nat.zero_le _))

private def decode (g : HamiltonianEncoding.Instance) (large : 3 ≤ g.n)
    (w : Solutions problem (target g)) : CanonicalCycles large g.adjacent := by
  rcases w with ⟨⟨len,word⟩,valid⟩
  have same : len = g.n := spanning_length g ⟨⟨len,word⟩,valid⟩
  subst len
  exact ofSpanning g large word valid

def canonicalWitnesses (g : HamiltonianEncoding.Instance) (large : 3 ≤ g.n) :
    WitnessEquiv (CanonicalCycles large g.adjacent) (Solutions problem (target g)) where
  encode := encode g large
  decode := decode g large
  decode_encode p := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  encode_decode w := by
    rcases w with ⟨⟨len,word⟩,valid⟩
    have same : len = g.n := spanning_length g ⟨⟨len,word⟩,valid⟩
    subst len
    rfl

def witnesses (g : HamiltonianEncoding.Instance) (undirected : g.directed = false) :
    WitnessEquiv (Solutions HamiltonianEncoding.problem g) (Solutions problem (target g)) := by
  by_cases large : 3 ≤ g.n
  · have size : (if g.directed then 2 else 3) ≤ g.n := by simpa [undirected] using large
    have source := HamiltonianEncoding.sourceWitnesses g size
    have normalize : WitnessEquiv {p : Permutation g.n // Valid g.adjacent g.directed size p}
        (CanonicalCycles large g.adjacent) := by
      simpa only [undirected,ite_false] using TraversalSymmetry.canonicalWitnesses large g.adjacent
    exact source.trans (normalize.trans (canonicalWitnesses g large))
  · have sourceEmpty (w : Solutions HamiltonianEncoding.problem g) : False :=
      HamiltonianEncoding.small_source g (by simpa [undirected] using large) w
    have targetEmpty (w : Solutions problem (target g)) : False := by
      obtain ⟨order,_⟩ := w.property
      rw [spanning_length g w] at order
      exact large order
    exact {
      encode w := (sourceEmpty w).elim
      decode w := (targetEmpty w).elim
      decode_encode w := (sourceEmpty w).elim
      encode_decode w := (targetEmpty w).elim }

end NPFormal.SpanningLongestCycle
