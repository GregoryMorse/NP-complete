import OptionalCodec
import SatPorts
import NPFormal.PrivateBlocks
import NPFormal.CountedProjection
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OptionalTape
open PortGraph PortTape PortNumbering PortGraphs OptionalTour TypedGraphRoutes

variable (f : CNF) (order : RowOrder f)

def occurrenceOrder (c : Fin f.clauses.length) :
    WitnessEquiv (Fin (owned (tape f order) c).length) (Fin (f.clauses.get c).length) where
  encode := clauseOccurrences f order c
  decode i := (PermutationMatrix.select (finEnumeration _)
    (fun j => decide (clauseOccurrences f order c j=i)) (by
      obtain ⟨j,h⟩ := clauseOccurrences_surjective f order c i
      exact ⟨j,decide_eq_true h⟩)).val
  decode_encode i := by
    apply clauseOccurrences_injective f order c
    exact of_decide_eq_true (PermutationMatrix.select (finEnumeration _)
      (fun j => decide (clauseOccurrences f order c j=clauseOccurrences f order c i))
      ⟨i,decide_eq_true rfl⟩).property
  encode_decode i := by
    obtain ⟨j,h⟩ := clauseOccurrences_surjective f order c i
    exact of_decide_eq_true (PermutationMatrix.select (finEnumeration _)
      (fun k => decide (clauseOccurrences f order c k=i)) ⟨j,decide_eq_true h⟩).property

def hits (w : Fin f.n → Bool) (c : Fin f.clauses.length) :=
  FiniteModels.filterEnumeration (finEnumeration (f.clauses.get c).length)
    (fun i => (literal_at f c i).eval w)

def weight (w : Fin f.n → Bool) : Nat :=
  PrivateBlocks.product f.clauses.length (fun c => (hits f w c).values.length)

theorem product_formula (w : Fin f.n → Bool) :
    weight f w=PrivateBlocks.product f.clauses.length (fun c =>
      ((List.finRange (f.clauses.get c).length).filter (fun i => (literal_at f c i).eval w)).length) := by
  unfold weight hits
  simp only [FiniteModels.filterEnumeration_length,finEnumeration]

abbrev Model (f : CNF) := Solutions satProblem f

theorem hit_positive (w : Model f) (c : Fin f.clauses.length) :
    0 < (hits f w.val c).values.length := by
  obtain ⟨i,h⟩ := (clauses_decision f (WitnessEquiv.refl _) w.val).mpr w.property c
  have found := (lit_at f (WitnessEquiv.refl _) w.val false c i).symm.trans h
  exact List.length_pos_of_mem ((hits f w.val c).complete ⟨_,found⟩)

theorem positive (w : Model f) : 0 < weight f w.val :=
  PrivateBlocks.product_positive _ _ (hit_positive f w)

/-- Local digits are numbered by true literal positions in the input clause. -/
def digits (w : Model f) :
    WitnessEquiv (Picks (tape f order) (rowBits f order w.val)) (Fin (weight f w.val)) :=
  (WitnessEquiv.pi (fun c => ((occurrenceOrder f order c).restrict
    (fun q => (clauseLayout (tape f order) false).lit (rowBits f order w.val) c q=true)
    (fun i => (literal_at f c i).eval w.val=true)
    (fun q => iff_of_eq (congrArg (· = true) (lit_at f order w.val false c q)))).trans
      (hits f w.val c).index)).trans (PrivateBlocks.code _ _ (hit_positive f w))

variable (live : 0<f.n)
abbrev Raw := Tours (liveWidths f order live) (tape f order)

def project (u : Raw f order live) : Model f :=
  let t := tape f order
  let k := liveWidths f order live
  let bits := decodeBits k t false u
  ⟨(bitOrder f order).decode bits,by
    apply (clauses_decision f order _).mp
    change ∀ c,∃ i, (clauseLayout t false).lit
      ((bitOrder f order).encode ((bitOrder f order).decode bits)) c i=true
    rw [(bitOrder f order).encode_decode]
    unfold bits
    rw [decodeBits_eq]
    exact (clauseLayout t false).optional_clauses _⟩

theorem projected (u : Raw f order live) (w : Model f) :
    project f order live u=w ↔
      decodeBits (liveWidths f order live) (tape f order) false u=rowBits f order w.val := by
  let e := bitOrder f order
  let bits := decodeBits (liveWidths f order live) (tape f order) false u
  constructor
  · intro h
    exact (e.encode_decode bits).symm.trans (congrArg e.encode (congrArg Subtype.val h))
  · intro h
    exact Subtype.ext ((congrArg e.decode h).trans (e.decode_encode w.val))

def fiber (w : Model f) :
    WitnessEquiv {u : Raw f order live // project f order live u=w} (Fin (weight f w.val)) :=
  ((WitnessEquiv.refl _).restrict (fun u => project f order live u=w)
    (fun u => decodeBits (liveWidths f order live) (tape f order) false u=rowBits f order w.val)
    (fun u => projected f order live u w)).trans
      ((OptionalTour.fiber _ _ _).symm.trans (digits f order w))

end NPFormal.OptionalTape
