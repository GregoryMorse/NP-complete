import NPFormal.HamiltonianBounds
import NPFormal.InvolutionNormalization
set_option linter.unusedSimpArgs false

namespace NPFormal.FiniteGraphCounts

def Arc {n : Nat} (adjacent : Fin n → Fin n → Bool) :=
  {p : Fin n × Fin n // p.1≠p.2 ∧ adjacent p.1 p.2=true}

def Edge {n : Nat} (adjacent : Fin n → Fin n → Bool) :=
  {p : Fin n × Fin n // p.1.val<p.2.val ∧ adjacent p.1 p.2=true}

def reverseArc {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (p : Arc adjacent) : Arc adjacent :=
  ⟨(p.val.2,p.val.1),Ne.symm p.property.1,(symmetric _ _).trans p.property.2⟩

def arcWitnesses {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) : WitnessEquiv (Arc adjacent) (Edge adjacent × Bool) := by
  let canonical := fun p : Arc adjacent => p.val.1.val<p.val.2.val
  letI : DecidablePred canonical := fun _ => inferInstanceAs (Decidable (_ < _))
  have toggle : ∀ p : Arc adjacent, canonical (reverseArc adjacent symmetric p) ↔ ¬canonical p := by
    intro p
    have different : p.val.1.val≠p.val.2.val := fun same => p.property.1 (Fin.ext same)
    change p.val.2.val<p.val.1.val ↔ ¬p.val.1.val<p.val.2.val
    omega
  let base := InvolutionNormalization.witnesses (reverseArc adjacent symmetric)
    (fun p => by apply Subtype.ext; rfl) canonical toggle
  let edge : WitnessEquiv {p : Arc adjacent // canonical p} (Edge adjacent) := {
    encode p := ⟨p.val.val,p.property,p.val.property.2⟩
    decode p := ⟨⟨p.val,by
      intro same
      have values := congrArg Fin.val same
      have less := p.property.1
      omega,p.property.2⟩,p.property.1⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }
  exact base.trans (edge.product (WitnessEquiv.refl Bool))

def allPairs (n : Nat) : Enumeration (Fin n × Fin n) := (finEnumeration n).product (finEnumeration n)

def arcPredicate {n : Nat} (adjacent : Fin n → Fin n → Bool) (p : Fin n × Fin n) : Bool :=
  (p.1 != p.2) && adjacent p.1 p.2

def edgePredicate {n : Nat} (adjacent : Fin n → Fin n → Bool) (p : Fin n × Fin n) : Bool :=
  (p.1.val<p.2.val) && adjacent p.1 p.2

def arcEnumeration {n : Nat} (adjacent : Fin n → Fin n → Bool) : Enumeration (Arc adjacent) :=
  (FiniteModels.filterEnumeration (allPairs n) (arcPredicate adjacent)).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => by simp [arcPredicate,WitnessEquiv.refl]))

def edgeEnumeration {n : Nat} (adjacent : Fin n → Fin n → Bool) : Enumeration (Edge adjacent) :=
  (FiniteModels.filterEnumeration (allPairs n) (edgePredicate adjacent)).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => by simp [edgePredicate,WitnessEquiv.refl]))

def edges {n : Nat} (adjacent : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (PermutationMatrix.pairs n).filter (fun p => adjacent p.1 p.2)

theorem arcEnumeration_length {n : Nat} (adjacent : Fin n → Fin n → Bool) :
    (arcEnumeration adjacent).values.length=(HamiltonianBounds.arcs adjacent).length := by
  simp only [arcEnumeration,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length]
  congr 1
  simp only [allPairs,Enumeration.product,finEnumeration,List.filter_flatMap,List.filter_map,
    Function.comp_def,arcPredicate,HamiltonianBounds.arcs]

theorem edgeEnumeration_length {n : Nat} (adjacent : Fin n → Fin n → Bool) :
    (edgeEnumeration adjacent).values.length=(edges adjacent).length := by
  simp only [edgeEnumeration,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length]
  congr 1
  simp only [allPairs,Enumeration.product,finEnumeration,List.filter_flatMap,List.filter_map,
    Function.comp_def,edgePredicate,edges,PermutationMatrix.pairs,List.filter_filter]
  simp only [Bool.and_comm]

theorem doubled {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) :
    (HamiltonianBounds.arcs adjacent).length=(edges adjacent).length*2 := by
  classical
  letI : BEq (Edge adjacent × Bool) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Edge adjacent × Bool) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have count := witness_count_eq (arcWitnesses adjacent symmetric) (arcEnumeration adjacent)
    ((edgeEnumeration adjacent).product BooleanGadgets.boolEnumeration)
  simpa only [arcEnumeration_length,Enumeration.product_length,edgeEnumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using count

/-- An explicit injective retained-vertex interface cannot fit n source
    vertices in fewer than n target vertices. Other encodings are separate. -/
theorem retained_vertices {n N : Nat} (retain : Fin n → Fin N)
    (injective : ∀ a b, retain a=retain b → a=b) : n≤N := by
  have unique : ((List.finRange n).map retain).Nodup :=
    (List.nodup_finRange n).map retain (fun a b ne same => ne (injective a b same))
  have bound := unique.length_le_of_subset (l₂:=List.finRange N) (by
    intro a _
    exact List.mem_finRange a)
  simpa only [List.length_map,List.length_finRange] using bound

end NPFormal.FiniteGraphCounts
