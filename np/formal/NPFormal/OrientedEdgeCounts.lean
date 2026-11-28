import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OrientedEdgeCounts

abbrev Orientation {A : Type} (rel : A → A → Prop) :=
  {p : A × A // rel p.1 p.2}

abbrev Both {A : Type} (rel : A → A → Prop) :=
  {p : A × A // rel p.1 p.2 ∨ rel p.2 p.1}

def reverse {A : Type} {rel : A → A → Prop} (p : Both rel) : Both rel :=
  ⟨(p.val.2,p.val.1),p.property.symm⟩

def canonical {A : Type} {rel : A → A → Prop} (rank : A → Nat) (p : Both rel) : Prop :=
  rank p.val.1<rank p.val.2

theorem toggle {A : Type} {rel : A → A → Prop} (rank : A → Nat)
    (increases : ∀ a b, rel a b → rank a<rank b) (p : Both rel) :
    canonical rank (reverse p) ↔ ¬canonical rank p := by
  have off : rank p.val.1≠rank p.val.2 := by
    rcases p.property with left|right
    · exact Nat.ne_of_lt (increases _ _ left)
    · exact Ne.symm (Nat.ne_of_lt (increases _ _ right))
  change rank p.val.2<rank p.val.1 ↔ ¬rank p.val.1<rank p.val.2
  omega

def orient {A : Type} {rel : A → A → Prop} (rank : A → Nat)
    (increases : ∀ a b, rel a b → rank a<rank b) :
    WitnessEquiv {p : Both rel // canonical rank p} (Orientation rel) where
  encode p := ⟨p.val.val,by
    rcases p.val.property with left|right
    · exact left
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (increases _ _ right)) p.property)⟩
  decode p := ⟨⟨p.val,Or.inl p.property⟩,increases _ _ p.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def orientedSymmetry {A : Type} {rel : A → A → Prop} (rank : A → Nat)
    (increases : ∀ a b, rel a b → rank a<rank b) :
    WitnessEquiv (Both rel) (Orientation rel × Bool) := by
  letI : DecidablePred (canonical (rel:=rel) rank) := fun _ => inferInstanceAs (Decidable (_<_))
  let two := InvolutionNormalization.witnesses (reverse (rel:=rel))
    (fun p => Subtype.ext rfl) (canonical rank) (toggle rank increases)
  exact two.trans ((orient rank increases).product (WitnessEquiv.refl Bool))

def indexedArcs {A : Type} {n : Nat} (ids : WitnessEquiv A (Fin n))
    (adjacent : Fin n → Fin n → Bool) (rel : A → A → Prop) (rank : A → Nat)
    (increases : ∀ a b, rel a b → rank a<rank b)
    (represents : ∀ i j, adjacent i j=true ↔
      rel (ids.decode i) (ids.decode j) ∨ rel (ids.decode j) (ids.decode i)) :
    WitnessEquiv (FiniteGraphCounts.Arc adjacent) (Both rel) :=
  (ids.symm.product ids.symm).restrict _ _ (fun p => by
    change p.1≠p.2 ∧ adjacent p.1 p.2=true ↔
      rel (ids.decode p.1) (ids.decode p.2) ∨ rel (ids.decode p.2) (ids.decode p.1)
    constructor
    · intro a
      exact (represents _ _).mp a.2
    · intro relation
      refine ⟨?_,(represents _ _).mpr relation⟩
      intro equal
      have merged : rel (ids.decode p.1) (ids.decode p.1) := by
        simpa only [← equal,or_self] using relation
      exact (Nat.lt_irrefl _) (increases _ _ merged))

/-- The raw identifier order can differ from the orientation rank. Symmetry
    and an ordinary rank for each edge still give the exact undirected count. -/
theorem edge_count {A : Type} {n : Nat} (ids : WitnessEquiv A (Fin n))
    (adjacent : Fin n → Fin n → Bool) (rel : A → A → Prop) (rank : A → Nat)
    (increases : ∀ a b, rel a b → rank a<rank b)
    (represents : ∀ i j, adjacent i j=true ↔
      rel (ids.decode i) (ids.decode j) ∨ rel (ids.decode j) (ids.decode i))
    (symmetric : ∀ i j, adjacent i j=adjacent j i)
    (edges : Enumeration (Orientation rel)) :
    (FiniteGraphCounts.edges adjacent).length=edges.values.length := by
  let e := (indexedArcs ids adjacent rel rank increases represents).trans (orientedSymmetry rank increases)
  let equality : DecidableEq (Orientation rel × Bool) := fun a b => Classical.propDecidable (a=b)
  letI : BEq (Orientation rel × Bool) := ⟨fun a b => @decide (a=b) (equality a b)⟩
  letI : LawfulBEq (Orientation rel × Bool) :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (equality _ _),
      rfl := fun {a} => @decide_eq_true _ (equality a a) rfl}
  have h := witness_count_eq e (FiniteGraphCounts.arcEnumeration adjacent)
    (edges.product BooleanGadgets.boolEnumeration)
  rw [FiniteGraphCounts.arcEnumeration_length,FiniteGraphCounts.doubled adjacent symmetric,
    Enumeration.product_length] at h
  change (FiniteGraphCounts.edges adjacent).length*2=edges.values.length*2 at h
  omega

theorem filtering_balance {A : Type} (xs : List A) (need good : A → Bool)
    (specific : ∀ a, good a=true → need a=true) :
    (xs.filter (fun a => !need a || good a)).length+(xs.filter need).length=
      xs.length+(xs.filter good).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases required : need a <;> cases allowed : good a
    · simp [List.filter,required,allowed]
      omega
    · have impossible := specific a allowed
      rw [required] at impossible
      contradiction
    · simp [List.filter,required,allowed]
      omega
    · simp [List.filter,required,allowed]
      omega

theorem inventory_length {A : Type} (a b : Enumeration A) : a.values.length=b.values.length := by
  let equality : DecidableEq A := fun x y => Classical.propDecidable (x=y)
  letI : BEq A := ⟨fun x y => @decide (x=y) (equality x y)⟩
  letI : LawfulBEq A :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (equality _ _),
      rfl := fun {x} => @decide_eq_true _ (equality x x) rfl}
  exact witness_count_eq (WitnessEquiv.refl _) a b

end NPFormal.OrientedEdgeCounts
