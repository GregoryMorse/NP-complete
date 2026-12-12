import CliqueCoreFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueIndexed
open SubsetDuality (problem Instance)
open SubsetCountBounds (models equivalent_count)
open VertexSubsets (card)

def picks {n : Nat} (w : Fin n → Bool) : List (Fin n) := (List.finRange n).filter w

theorem mem_picks {n : Nat} (w : Fin n → Bool) (i : Fin n) : i∈picks w ↔ w i=true := by
  simp [picks]

def atom {n : Nat} (a : Option (Fin n)) : Fin n → Bool :=
  match a with
  | none => fun _ => false
  | some i => fun j => decide (j=i)

def atomWeight {n : Nat} : Option (Fin n) → Nat
  | none => 0
  | some _ => 1

theorem atom_picks {n : Nat} (a : Option (Fin n)) : picks (atom a)=a.toList := by
  cases a with
  | none => simp [picks,atom]
  | some i =>
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (by simp)).mpr
    intro j
    simp [mem_picks,atom]

theorem atom_card {n : Nat} (a : Option (Fin n)) : card (atom a)=atomWeight a := by
  change (picks (atom a)).length=_
  rw [atom_picks]
  cases a <;> rfl

theorem list_small {A : Type} (xs : List A) (lt : xs.length<2) : xs.head?.toList=xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail => simp at lt; omega

abbrev Atoms (n : Nat) (k : Int) := {a : Option (Fin n) // k≤(atomWeight a : Int)}
def Tiny (n : Nat) (k : Int) := {w : Fin n → Bool // k≤(card w : Int) ∧ card w<2}

def atomCode (n : Nat) (k : Int) : WitnessEquiv (Atoms n k) (Tiny n k) where
  encode a := ⟨atom a.val,by
    rw [atom_card]
    exact ⟨a.property,by cases a.val <;> simp [atomWeight]⟩⟩
  decode w := by
    let a := (picks w.val).head?
    have same := (atom_picks a).trans (list_small (picks w.val) w.property.2)
    have count_eq : atomWeight a=card w.val := (atom_card a).symm.trans (congrArg List.length same)
    exact ⟨a,by rw [count_eq]; exact w.property.1⟩
  decode_encode a := by
    apply Subtype.ext
    change (picks (atom a.val)).head?=_
    rw [atom_picks]
    cases a.val <;> rfl
  encode_decode w := by
    apply Subtype.ext
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [← mem_picks,atom_picks,list_small (picks w.val) w.property.2,mem_picks]

def options (n : Nat) : Enumeration (Option (Fin n)) where
  values := none :: (List.finRange n).map some
  nodup := List.nodup_cons.mpr ⟨by simp,(List.nodup_finRange n).map _
    (fun _ _ ne eq => ne (Option.some.inj eq))⟩
  complete a := by cases a <;> simp

def atomEnumeration (n : Nat) (k : Int) : Enumeration (Atoms n k) :=
  (FiniteModels.filterEnumeration (options n) (fun a => decide (k≤(atomWeight a : Int)))).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

def raiseBound {g : SymmetricGraphs.Instance} {free : Nat} {k : Int}
    (w : Solutions (problem .clique) (CliquePadding.target g free k)) (h : ¬card w.val<2) :
    Solutions (problem .clique) (CliquePadding.target g free (max k 2)) := by
  have fits : k≤(card w.val : Int) := w.property.1
  exact ⟨w.val,⟨by change max k 2≤(card w.val : Int); omega,w.property.2⟩⟩

def solutionSplit (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) :
    WitnessEquiv (Solutions (problem .clique) (CliquePadding.target g free k))
      (Sum (Atoms (g.n+free) k) (Solutions (problem .clique) ⟨g,max k 2⟩)) where
  encode w :=
    if h : card w.val<2 then
      .inl ((atomCode _ _).decode ⟨w.val,w.property.1,h⟩)
    else
      .inr ((CliquePadding.largeCode g free (max k 2) (Int.le_max_right _ _)).decode
        (raiseBound w h))
  decode a :=
    match a with
    | .inl t =>
      let w := (atomCode _ _).encode t
      ⟨w.val,⟨w.property.1,CliqueLowThreshold.small_clique _ _ w.property.2⟩⟩
    | .inr t =>
      let w := (CliquePadding.largeCode g free (max k 2) (Int.le_max_right _ _)).encode t
      ⟨w.val,⟨Int.le_trans (Int.le_max_left _ _) w.property.1,w.property.2⟩⟩
  decode_encode w := by
    by_cases h : card w.val<2
    · simp only [dite_eq_left h]
      exact congrArg (fun t : Tiny (g.n+free) k => (⟨t.val,t.property.1,CliqueLowThreshold.small_clique _ _ t.property.2⟩ :
        Solutions (problem .clique) (CliquePadding.target g free k)))
        ((atomCode _ _).encode_decode ⟨w.val,w.property.1,h⟩)
    · simp only [dite_eq_right h]
      apply Subtype.ext
      exact congrArg (fun z : Solutions (problem .clique) (CliquePadding.target g free (max k 2)) => z.val)
        ((CliquePadding.largeCode g free (max k 2) (Int.le_max_right _ _)).encode_decode (raiseBound w h))
  encode_decode a := by
    cases a with
    | inl t =>
      let w := (atomCode _ _).encode t
      change (if h : card w.val<2 then _ else _)=_
      rw [dite_eq_left w.property.2]
      exact congrArg Sum.inl ((atomCode _ _).decode_encode t)
    | inr t =>
      let e := CliquePadding.largeCode g free (max k 2) (Int.le_max_right _ _)
      let w := e.encode t
      have bound : max k 2≤(card w.val : Int) := w.property.1
      have notSmall : ¬card w.val<2 := by omega
      change (if h : card w.val<2 then _ else _)=_
      rw [dite_eq_right notSmall]
      exact congrArg Sum.inr (e.decode_encode t)

def index (g : SymmetricGraphs.Instance) (free : Nat) (k : Int) :
    WitnessEquiv (Solutions (problem .clique) (CliquePadding.target g free k))
      (Fin (models .clique (CliquePadding.target g free k))) := by
  letI : DecidableEq (Solutions (problem .clique) ⟨g,max k 2⟩) :=
    (inferInstance : DecidableEq {w : Fin g.n → Bool // SubsetDuality.valid .clique ⟨g,max k 2⟩ w})
  let ea := atomEnumeration (g.n+free) k
  let eb := SubsetCountBounds.enumeration .clique ⟨g,max k 2⟩
  let both := ea.sum eb
  let e := solutionSplit g free k
  let eq := equivalent_count .clique (CliquePadding.target g free k) e both
  exact e.trans (both.index.trans (WitnessEquiv.finCast eq.symm))

def exact {P : Problem} (g : P.Instance → SymmetricGraphs.Instance) (free : P.Instance → Nat)
    (k : P.Instance → Int) (q : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (q p)))
    (count : ∀ p, models .clique (CliquePadding.target (g p) (free p) (k p))=q p) :
    ParsimoniousReduction P (problem .clique) where
  map p := CliquePadding.target (g p) (free p) (k p)
  witnesses p := (source p).trans ((WitnessEquiv.finCast (count p).symm).trans (index (g p) (free p) (k p)).symm)

def strict {P : Problem} (g : P.Instance → SymmetricGraphs.Instance) (free : P.Instance → Nat)
    (k : P.Instance → Int) (q d : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (q p)))
    (gt : ∀ p, 1<d p)
    (count : ∀ p, models .clique (CliquePadding.target (g p) (free p) (k p))=q p*d p) :
    UniformReduction P (problem .clique) where
  map p := CliquePadding.target (g p) (free p) (k p)
  factor := d
  positive p := Nat.lt_trans (by decide) (gt p)
  witnesses p := (index (g p) (free p) (k p)).trans ((WitnessEquiv.finCast (count p)).trans
    ((WitnessEquiv.finProduct _ _ (Nat.lt_trans (by decide) (gt p))).symm.trans
      ((source p).symm.product (WitnessEquiv.refl _))))

end NPFormal.CliqueIndexed
