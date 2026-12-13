import LayerMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

open OrderedGraphSizes (NoLarger emitted patternIncidences hostIncidences)
open FiniteGraphCounts (Arc arcEnumeration arcEnumeration_length)
open OrderedIncidenceCounts

variable (p : Instance)

def gap : Edges (order p) :=
  fun i j => mandatory p i j && !IncidenceDecisions.neededBit p i j

theorem gap_iff (i j) : gap p i j=true ↔ mandatory p i j=true ∧ ¬needed p i j := by
  simp [gap,← IncidenceDecisions.needed_iff]

theorem distinct (i j) (e : mandatory p i j=true) : i≠j :=
  fun same => Nat.lt_irrefl _ (same ▸ forward p i j e)

def patternCode : WitnessEquiv (Arc (mandatory p)) (NeededLinks p ⊕ Arc (gap p)) where
  encode a := if h : IncidenceDecisions.neededBit p a.val.1 a.val.2=true then
      .inl ⟨(⟨a.val.1,()⟩,⟨a.val.2,()⟩),(IncidenceDecisions.needed_iff _ _ _).mp h⟩
    else .inr ⟨a.val,a.property.1,(gap_iff p _ _).mpr
      ⟨a.property.2,fun e => h ((IncidenceDecisions.needed_iff _ _ _).mpr e)⟩⟩
  decode
    | .inl a => by
      have e := (required p a.val.1.1 a.val.2.1).mpr (.inl a.property)
      exact ⟨(a.val.1.1,a.val.2.1),distinct p _ _ e,e⟩
    | .inr b => ⟨b.val,b.property.1,((gap_iff p _ _).mp b.property.2).1⟩
  decode_encode a := by
    by_cases h : IncidenceDecisions.neededBit p a.val.1 a.val.2=true
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]; rfl
  encode_decode code := by
    rcases code with a|b
    · have h := (IncidenceDecisions.needed_iff p a.val.1.1 a.val.2.1).mpr a.property
      simp only [h,dite_eq_left]
    · have h := mt (IncidenceDecisions.needed_iff p _ _).mp ((gap_iff p _ _).mp b.property.2).2
      simp only [h,dite_eq_right,Bool.false_eq_true,not_false_eq_true]
      rfl

theorem length {A B : Type} (e : WitnessEquiv A B) (a : Enumeration A) (b : Enumeration B) :
    a.values.length=b.values.length := by
  let equality : DecidableEq B := fun x y => Classical.propDecidable (x=y)
  letI : BEq B := ⟨fun x y => @decide (x=y) (equality x y)⟩
  letI : LawfulBEq B :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (equality _ _),
      rfl := fun {x} => @decide_eq_true _ (equality x x) rfl}
  exact witness_count_eq e a b

theorem patternSize (norm : HiddenTableLayout.Normalized p) :
    (HamiltonianBounds.arcs (mandatory p)).length =
      patternIncidences p + (arcEnumeration (gap p)).values.length := by
  have eq := length (patternCode p) (arcEnumeration _) ((patternLinks p norm).sum (arcEnumeration _))
  rwa [arcEnumeration_length,Enumeration.sum_length,pattern_count] at eq

variable (l : Layout p)

abbrev RawArc := {w : Vertex p l × Vertex p l // linked p l w.1 w.2=true}

def asRaw : WitnessEquiv (Arc (graph p l).host) (RawArc p l) :=
  ((ids p l).symm.product (ids p l).symm).restrict _ _ (fun w => by
    change w.1≠w.2 ∧ (graph p l).host w.1 w.2=true ↔ (graph p l).host w.1 w.2=true
    exact ⟨And.right,fun edge => ⟨fun same => Bool.noConfusion
      (((graph p l).host_simple.1 w.1).symm.trans (same.symm ▸ edge)),edge⟩⟩)

abbrev Inc (extra : Fin (order p) → Nat) := Σ e : OrderedArcCounts.Link (links p),
  Fin (extra e.val.1.1+1) × Fin (extra e.val.2.1+1)

abbrev Fill (extra : Fin (order p) → Nat) :=
  Σ e : Arc (gap p), Pick p (base p extra) e.val.1 × Pick p (base p extra) e.val.2

variable (extra : Fin (order p) → Nat)

def pack : RawArc p (base p extra) → Inc p extra ⊕ Fill p extra
  | ⟨(⟨i,u,r⟩,⟨j,v,t⟩),ok⟩ => by
    have e := (linked_iff p (base p extra) _ _).mp ok
    if h : IncidenceDecisions.neededBit p i j=true then
      exact .inl ⟨⟨(⟨i,u⟩,⟨j,v⟩),e.2 ((IncidenceDecisions.needed_iff _ _ _).mp h)⟩,r,t⟩
    else
      exact .inr ⟨⟨(i,j),distinct p i j e.1,(gap_iff p i j).mpr
        ⟨e.1,fun req => h ((IncidenceDecisions.needed_iff _ _ _).mpr req)⟩⟩,(u,r),(v,t)⟩

def expand : Inc p extra ⊕ Fill p extra → RawArc p (base p extra)
  | .inl ⟨⟨(⟨i,u⟩,⟨j,v⟩),link⟩,r,t⟩ =>
    ⟨(⟨i,u,r⟩,⟨j,v,t⟩),(linked_iff _ _ _ _).mpr
      ⟨(required p i j).mpr (.inl (links_needed p i j u v link)),fun _ => link⟩⟩
  | .inr ⟨⟨(i,j),_,edge⟩,a,b⟩ =>
    ⟨(⟨i,a⟩,⟨j,b⟩),(linked_iff _ _ _ _).mpr
      ⟨((gap_iff p i j).mp edge).1,fun h => False.elim (((gap_iff p i j).mp edge).2 h)⟩⟩

def hostCode : WitnessEquiv (RawArc p (base p extra)) (Inc p extra ⊕ Fill p extra) where
  encode := pack p extra
  decode := expand p extra
  decode_encode a := by
    rcases a with ⟨⟨⟨i,u,r⟩,⟨j,v,t⟩⟩,ok⟩
    simp only [pack]
    split <;> rfl
  encode_decode c := by
    rcases c with ⟨⟨⟨⟨i,u⟩,⟨j,v⟩⟩,link⟩,r,t⟩|⟨⟨⟨i,j⟩,_,edge⟩,a,b⟩
    · have h := (IncidenceDecisions.needed_iff p i j).mpr (links_needed p i j u v link)
      simp only [expand,pack]
      erw [dite_eq_left h]
    · have h := mt (IncidenceDecisions.needed_iff p i j).mp ((gap_iff p i j).mp edge).2
      simp only [expand,pack]
      erw [dite_eq_right h]

end Layered
