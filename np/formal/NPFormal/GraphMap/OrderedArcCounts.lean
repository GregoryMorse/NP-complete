import NPFormal.GraphMap.OrderedGraphMap
import NPFormal.FiniteGraphCounts
import NPFormal.ModelSuccessor
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OrderedArcCounts
open OrderedSpine

abbrev Candidates {s : Nat} (V : Fin s → Type) := Σ i, V i

abbrev Link {s : Nat} {V : Fin s → Type} (links : TypedSpine.Links V) :=
  {p : Candidates V × Candidates V // links p.1.1 p.2.1 p.1.2 p.2.2}

abbrev Arc {s last : Nat} {V : Fin s → Type} (l : Layout s last) (links : TypedSpine.Links V) :=
  {q : Vertex last V × Vertex last V // Edge l links q.1 q.2}

abbrev ArcCode {s : Nat} (last : Nat) {V : Fin s → Type} (links : TypedSpine.Links V) :=
  Fin last ⊕ (Candidates V ⊕ (Candidates V ⊕ Link links))

def fromCode {s last : Nat} {V : Fin s → Type} (l : Layout s last) (links : TypedSpine.Links V) :
    ArcCode last links → Arc l links
  | .inl i => ⟨(.inl i.castSucc,.inl i.succ),rfl⟩
  | .inr (.inl a) => ⟨(.inl (l.attachment a.1).1,.inr a),rfl⟩
  | .inr (.inr (.inl a)) => ⟨(.inr a,.inl (l.attachment a.1).2),rfl⟩
  | .inr (.inr (.inr a)) => ⟨(.inr a.val.1,.inr a.val.2),a.property⟩

def toCode {s last : Nat} {V : Fin s → Type} (l : Layout s last) (links : TypedSpine.Links V) :
    Arc l links → ArcCode last links
  | ⟨(.inl i,.inl j),edge⟩ => .inl ⟨i.val,by
    change j.val=i.val+1 at edge
    have high := j.isLt
    omega⟩
  | ⟨(.inl _,.inr a),_⟩ => .inr (.inl a)
  | ⟨(.inr a,.inl _),_⟩ => .inr (.inr (.inl a))
  | ⟨(.inr a,.inr b),e⟩ => .inr (.inr (.inr ⟨(a,b),e⟩))

def arcCodec {s last : Nat} {V : Fin s → Type} (l : Layout s last) (links : TypedSpine.Links V) :
    WitnessEquiv (Arc l links) (ArcCode last links) where
  encode := toCode l links
  decode := fromCode l links
  encode_decode code := by
    rcases code with i | a | a | ⟨a,b⟩ <;> rfl
  decode_encode arc := by
    obtain ⟨⟨a,b⟩,h⟩ := arc
    apply Subtype.ext
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [fromCode,toCode]
        exact Prod.ext rfl (congrArg Sum.inl (Fin.ext h.symm))
      | inr j =>
        simp only [fromCode,toCode]
        exact Prod.ext (congrArg Sum.inl h.symm) rfl
    | inr i =>
      cases b with
      | inl j =>
        simp only [fromCode,toCode]
        exact Prod.ext rfl (congrArg Sum.inl h.symm)
      | inr j => rfl

def indexedArcs {s last n : Nat} {V : Fin s → Type} (l : Layout s last) (links : TypedSpine.Links V)
    (ids : WitnessEquiv (Vertex last V) (Fin n)) (bits : Fin n → Fin n → Bool)
    (noLoops : ∀ i,bits i i=false)
    (correct : ∀ i j, bits i j=true ↔ Edge l links (ids.decode i) (ids.decode j)) :
    WitnessEquiv (FiniteGraphCounts.Arc bits) (Arc l links) :=
  (ids.symm.product ids.symm).restrict _ _ (fun w => by
    change w.1≠w.2 ∧ bits w.1 w.2=true ↔ Edge l links (ids.decode w.1) (ids.decode w.2)
    constructor
    · intro e
      exact (correct _ _).mp e.2
    · intro edge
      have found := (correct _ _).mpr edge
      exact ⟨fun eq => Bool.noConfusion ((noLoops w.1).symm.trans (eq.symm ▸ found)),found⟩)

theorem arc_count {s last n : Nat} {V : Fin s → Type} (l : Layout s last) (links : TypedSpine.Links V)
    (ids : WitnessEquiv (Vertex last V) (Fin n)) (bits : Fin n → Fin n → Bool)
    (noLoops : ∀ i,bits i i=false)
    (correct : ∀ i j, bits i j=true ↔ Edge l links (ids.decode i) (ids.decode j))
    (candidates : Enumeration (Candidates V)) (relations : Enumeration (Link links)) :
    (HamiltonianBounds.arcs bits).length=last+2*candidates.values.length+relations.values.length := by
  classical
  let equality : DecidableEq (ArcCode last links) := fun a b => Classical.propDecidable (a=b)
  letI : BEq (ArcCode last links) := ⟨fun a b => @decide (a=b) (equality a b)⟩
  letI : LawfulBEq (ArcCode last links) :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (equality _ _),
      rfl := fun {a} => @decide_eq_true _ (equality a a) rfl}
  let count := (finEnumeration last).sum (candidates.sum (candidates.sum relations))
  have same := witness_count_eq ((indexedArcs l links ids bits noLoops correct).trans (arcCodec l links))
    (FiniteGraphCounts.arcEnumeration bits) count
  rw [FiniteGraphCounts.arcEnumeration_length] at same
  simp only [count,Enumeration.sum_length,finEnumeration,List.length_finRange] at same
  omega

end NPFormal.OrderedArcCounts
