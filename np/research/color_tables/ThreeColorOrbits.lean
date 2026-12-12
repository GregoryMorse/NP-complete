import ThreeColorWords
import NPFormal.CanonicalColumns
import Init.Data.List.Nat.Range
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ThreeColorOrbits
open ThreeColorWords
open PalettePermutations (Tag inverse apply_inverse inverse_apply)

def zeroVertex {g : Graph} (nonempty : 0<g.n) : Fin g.n := ⟨0,nonempty⟩

def Nonconstant {g : Graph} (nonempty : 0<g.n) (w : Word g) : Prop :=
  ∃ v, w v≠w (zeroVertex nonempty)

structure Second {g : Graph} (nonempty : 0<g.n) (w : Word g) where
  vertex : Fin g.n
  distinct : w vertex≠w (zeroVertex nonempty)
  before : ∀ v, v.val<vertex.val → w v=w (zeroVertex nonempty)

theorem Second.unique {g : Graph} {nonempty : 0<g.n} {w : Word g} (a b : Second nonempty w) :
    a.vertex=b.vertex := by
  apply Fin.ext
  rcases Nat.lt_trichotomy a.vertex.val b.vertex.val with lt | eq | gt
  · exact (a.distinct (b.before _ lt)).elim
  · exact eq
  · exact (b.distinct (a.before _ gt)).elim

def secondVertex {g : Graph} (nonempty : 0<g.n) (w : Word g) (nonconstant : Nonconstant nonempty w) :
    Second nonempty w := by
  let distinct (i : Nat) := if h : i<g.n then w ⟨i,h⟩ != w (zeroVertex nonempty) else false
  let hit := (List.range g.n).find? distinct
  have seen : hit.isSome := by
    obtain ⟨v,hv⟩ := nonconstant
    exact List.find?_isSome.mpr ⟨v.val,List.mem_range.mpr v.isLt,by simp [distinct,v.isLt,hv]⟩
  let v := hit.get seen
  have ⟨atV,mem,before⟩ := List.find?_range_eq_some.mp ((Option.some_get seen).symm)
  have fit : v<g.n := List.mem_range.mp mem
  have different : w ⟨v,fit⟩≠w (zeroVertex nonempty) := by
    change distinct v=true at atV
    simpa [distinct,fit] using atV
  refine ⟨⟨v,fit⟩,different,?_⟩
  intro i earlier
  have eq := before i.val earlier
  simpa [distinct,i.isLt] using eq

def third (a b : Color) : Color :=
  if a≠0 ∧ b≠0 then 0 else if a≠1 ∧ b≠1 then 1 else 2

def colorOrder (a b : Color) (c : Color) : Color :=
  if c=0 then a else if c=1 then b else third a b

theorem order_bijective : ∀ a b : Color,a≠b → PermutationMatrix.Bijection 3 (colorOrder a b) := by
  unfold PermutationMatrix.Bijection
  decide +kernel

def perm (a b : Color) (different : a≠b) : Tag := ⟨colorOrder a b,order_bijective a b different⟩

theorem tag_ext (a b : Tag) (zero : a.val 0=b.val 0) (one : a.val 1=b.val 1) : a=b := by
  apply Subtype.ext
  have complete : ∀ f g : Color → Color,PermutationMatrix.Bijection 3 f →
      PermutationMatrix.Bijection 3 g → f 0=g 0 → f 1=g 1 → f 2=g 2 := by
    intro f g hf hg h0 h1
    have x := hf.1 0 2
    have y := hf.1 1 2
    have z := hg.1 0 2
    have t := hg.1 1 2
    have table : ∀ p q r s : Color,p≠r → q≠r → p≠s → q≠s → p≠q → r=s := by decide +kernel
    exact table _ _ _ _ (fun h => (by decide : (0 : Color)≠2) (x h))
      (fun h => (by decide : (1 : Color)≠2) (y h))
      (fun h => (by decide : (0 : Color)≠2) (z (h0.symm.trans h)))
      (fun h => (by decide : (1 : Color)≠2) (t (h1.symm.trans h)))
      (fun h => (by decide : (0 : Color)≠1) (hf.1 0 1 h))
  funext i
  rcases (by decide : ∀ i : Color,i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact zero
  · exact one
  · exact complete _ _ a.property b.property zero one

def tag {g : Graph} (hn : 0<g.n) (w : Word g) (nonconstant : Nonconstant hn w) : Tag :=
  let s := secondVertex hn w nonconstant
  perm (w (zeroVertex hn)) (w s.vertex) s.distinct.symm

theorem first_label {g : Graph} (hn : 0<g.n) (w : Word g) (growth : PalettePermutations.growth w) :
    w (zeroVertex hn)=0 := by
  apply Fin.ext
  change (w (zeroVertex hn)).val=0
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨j,prior,_⟩ := growth (zeroVertex hn) 0 h
  exact (Nat.not_lt_zero _) prior

theorem second_label {g : Graph} (hn : 0<g.n) (w : Word g) (growth : PalettePermutations.growth w)
    (s : Second hn w) : w s.vertex=1 := by
  have first := first_label hn w growth
  have pos : 0<(w s.vertex).val := Nat.pos_of_ne_zero (fun h => s.distinct ((Fin.ext h).trans first.symm))
  apply Fin.ext
  change (w s.vertex).val=1
  by_cases high : 1<(w s.vertex).val
  · obtain ⟨j,before,atJ⟩ := growth s.vertex 1 high
    have eq := (s.before j before).trans first
    exact ((by decide : (1 : Color)≠0) (atJ.symm.trans eq)).elim
  · omega

def paint (g : Graph) (t : Tag) (w : Models g) : Models g :=
  ⟨fun i => t.val (w.val i),fun a b order edge eq =>
    w.property a b order edge (congrArg Fin.val (t.property.1 _ _ (Fin.ext eq)))⟩

def canonical (g : Graph) (hn : 0<g.n) (w : Models g) (different : Nonconstant hn w.val) :
    Normalized g := by
  let s := secondVertex hn w.val different
  let t := tag hn w.val different
  let word := fun i => inverse t (w.val i)
  have zero : word (zeroVertex hn)=0 := inverse_apply t 0
  have one : word s.vertex=1 := inverse_apply t 1
  have before (i : Fin g.n) (early : i.val<s.vertex.val) : word i=0 := by
    change inverse t (w.val i)=0
    rw [s.before i early]
    exact zero
  refine ⟨word,fun a b order edge eq => ?_,fun i c low => ?_⟩
  · have eqColor : inverse t (w.val a)=inverse t (w.val b) := Fin.ext eq
    have restored := congrArg t.val eqColor
    rw [apply_inverse,apply_inverse] at restored
    exact w.property a b order edge (congrArg Fin.val restored)
  · by_cases cZero : c=0
    · subst c
      refine ⟨zeroVertex hn,?_,zero⟩
      change 0<i.val
      apply Nat.pos_of_ne_zero
      intro atZero
      have eq : i=zeroVertex hn := Fin.ext atZero
      rw [eq,zero] at low
      omega
    · have value : c=1 := Fin.ext (by
        have pos : 0<c.val := Nat.pos_of_ne_zero (fun h => cZero (Fin.ext h))
        have cap := (word i).isLt
        omega)
      subst c
      refine ⟨s.vertex,?_,one⟩
      rcases Nat.lt_trichotomy i.val s.vertex.val with lt | eq | gt
      · rw [before i lt] at low
        omega
      · rw [show i=s.vertex from Fin.ext eq,one] at low
        omega
      · exact gt

theorem colored_nonconstant {g : Graph} (hn : 0<g.n) (w : Models g) (u v : Fin g.n) (ne : u≠v)
    (edge : g.adjacent u v=true) : Nonconstant hn w.val := by
  have different := edge_ne g w u v ne edge
  by_cases first : w.val u=w.val (zeroVertex hn)
  · exact ⟨v,fun second => different (first.trans second.symm)⟩
  · exact ⟨u,first⟩

theorem tag_paint (g : Graph) (hn : 0<g.n) (t : Tag) (w : Normalized g)
    (live : Nonconstant hn w.val) (paintedLive : Nonconstant hn (paint g t ⟨w.val,w.property.1⟩).val) :
    tag hn (paint g t ⟨w.val,w.property.1⟩).val paintedLive=t := by
  let s := secondVertex hn w.val live
  let painted := paint g t ⟨w.val,w.property.1⟩
  have first := first_label hn w.val w.property.2
  have second := second_label hn w.val w.property.2 s
  let chosen : Second hn painted.val := ⟨s.vertex,
    fun eq => s.distinct (t.property.1 _ _ eq),fun v early => congrArg t.val (s.before v early)⟩
  have same := Second.unique (secondVertex hn painted.val paintedLive) chosen
  apply tag_ext
  · change t.val (w.val (zeroVertex hn))=t.val 0
    rw [first]
  · change t.val (w.val (secondVertex hn painted.val paintedLive).vertex)=t.val 1
    rw [same]
    exact congrArg t.val second

abbrev NonconstantRaw (g : Graph) (hn : 0<g.n) := {w : Models g // Nonconstant hn w.val}
abbrev NonconstantNorm (g : Graph) (hn : 0<g.n) := {w : Normalized g // Nonconstant hn w.val}

def canonicalNonconstant (g : Graph) (hn : 0<g.n) (w : NonconstantRaw g hn) : NonconstantNorm g hn :=
  ⟨canonical g hn w.val w.property,by
    obtain ⟨v,h⟩ := w.property
    refine ⟨v,fun eq => ?_⟩
    let t := tag hn w.val.val w.property
    have same := congrArg t.val eq
    change t.val (inverse t (w.val.val v))=t.val (inverse t (w.val.val (zeroVertex hn))) at same
    rw [apply_inverse,apply_inverse] at same
    exact h same⟩

def paintNonconstant (g : Graph) (hn : 0<g.n) (t : Tag) (w : NonconstantNorm g hn) :
    NonconstantRaw g hn :=
  ⟨paint g t ⟨w.val.val,w.val.property.1⟩,by
    obtain ⟨v,h⟩ := w.property
    exact ⟨v,fun eq => h (t.property.1 _ _ eq)⟩⟩

def nonconstantOrbit (g : Graph) (hn : 0<g.n) :
    WitnessEquiv (NonconstantRaw g hn) (NonconstantNorm g hn × Fin 6) where
  encode w := (canonicalNonconstant g hn w, (PermutationRanks.rank 3).encode (tag hn w.val.val w.property))
  decode w := paintNonconstant g hn ((PermutationRanks.rank 3).decode w.2) w.1
  decode_encode w := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    let t := tag hn w.val.val w.property
    change ((PermutationRanks.rank 3).decode ((PermutationRanks.rank 3).encode t)).val
      (inverse t (w.val.val v))=w.val.val v
    rw [WitnessEquiv.decode_encode,apply_inverse]
  encode_decode w := by
    let t := (PermutationRanks.rank 3).decode w.2
    let colored := paintNonconstant g hn t w.1
    have same : tag hn colored.val.val colored.property=t :=
      tag_paint g hn t w.1.val w.1.property colored.property
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext v
      change inverse (tag hn colored.val.val colored.property) (t.val (w.1.val.val v))=w.1.val.val v
      rw [same,inverse_apply]
    · change (PermutationRanks.rank 3).encode (tag hn colored.val.val colored.property)=w.2
      rw [same]
      exact (PermutationRanks.rank 3).encode_decode w.2

def evidence {A : Type} {P : A → Prop} (proof : ∀ w,P w) : WitnessEquiv A {w // P w} where
  encode w := ⟨w,proof w⟩
  decode w := w.val
  decode_encode _ := rfl
  encode_decode _ := rfl

def hasPaletteOrbit (g : Graph) (hn : 0<g.n)
    (different : ∀ w : Models g,Nonconstant hn w.val) : WitnessEquiv (Models g) (Normalized g × Fin 6) :=
  (evidence different).trans ((nonconstantOrbit g hn).trans
    ((evidence (fun w : Normalized g => different ⟨w.val,w.property.1⟩)).symm.product (WitnessEquiv.refl _)))

instance {n : Nat} (w : Fin n → Color) : Decidable (PalettePermutations.growth w) := by
  unfold PalettePermutations.growth
  infer_instance

def normalizedEnumeration (g : Graph) : Enumeration (Normalized g) :=
  (FiniteModels.filterEnumeration
    ((finEnumeration (3^g.n)).map (RawColorRank.rank 3 (by decide) g.n).symm)
    (fun w => decide (proper g w ∧ PalettePermutations.growth w))).map
      ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

def normalizedCount (g : Graph) := (normalizedEnumeration g).values.length

theorem count_with_edge (g : Graph) (u v : Fin g.n) (ne : u≠v)
    (edge : g.adjacent u v=true) : count g=6*normalizedCount g := by
  classical
  let raw := (enumeration g).map ((WitnessEquiv.refl _).restrict (fun w => decide (proper g w)=true)
    (proper g) (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))
  let hn := Nat.zero_lt_of_lt u.isLt
  have size := witness_count_eq (hasPaletteOrbit g hn (fun w => colored_nonconstant hn w u v ne edge))
    raw ((normalizedEnumeration g).product (finEnumeration 6))
  simpa only [count,normalizedCount,raw,Enumeration.map,List.length_map,Enumeration.product_length,
    finEnumeration,List.length_finRange,Nat.mul_comm] using size

instance {g : Graph} (hn : 0<g.n) (w : Word g) : Decidable (Nonconstant hn w) := by
  unfold Nonconstant
  infer_instance

def selectProp {A : Type} (e : Enumeration A) (p : A → Prop) [DecidablePred p] : Enumeration {w // p w} :=
  (FiniteModels.filterEnumeration e (fun w => decide (p w))).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

theorem split_count {A : Type} (e : Enumeration A) (p : A → Prop) [DecidablePred p] :
    (selectProp e p).values.length+(selectProp e (fun w => ¬p w)).values.length=e.values.length := by
  simpa only [selectProp,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length,decide_not]
    using CanonicalColumns.filter_partition_length (fun w => decide (p w)) e.values

def labeledEnumeration (g : Graph) : Enumeration (Models g) :=
  (enumeration g).map ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

def Edgeless (g : Graph) : Prop := ∀ u v, u.val<v.val → g.adjacent u v=false

theorem constant_word {g : Graph} {hn : 0<g.n} {w : Word g}
    (h : ¬Nonconstant hn w) (i : Fin g.n) : w i=w (zeroVertex hn) :=
  Classical.byContradiction (fun neq => h ⟨i,neq⟩)

def constantRaw (g : Graph) (hn : 0<g.n) (empty : Edgeless g) :
    WitnessEquiv {w : Models g // ¬Nonconstant hn w.val} Color where
  encode w := w.val.val (zeroVertex hn)
  decode c := ⟨⟨fun _ => c,fun u v lt edge => by rw [empty u v lt] at edge; cases edge⟩,
    fun ⟨_,ne⟩ => ne rfl⟩
  decode_encode w := Subtype.ext (Subtype.ext (funext fun i => (constant_word w.property i).symm))
  encode_decode _ := rfl

def constantNorm (g : Graph) (hn : 0<g.n) (empty : Edgeless g) :
    WitnessEquiv {w : Normalized g // ¬Nonconstant hn w.val} (Fin 1) where
  encode _ := 0
  decode _ := ⟨⟨fun _ => 0,⟨(fun u v lt edge => by rw [empty u v lt] at edge; cases edge),
    (fun _ _ low => (Nat.not_lt_zero _ low).elim)⟩⟩,fun ⟨_,ne⟩ => ne rfl⟩
  decode_encode w := Subtype.ext (Subtype.ext (funext fun i =>
    ((constant_word w.property i).trans (first_label hn w.val.val w.val.property.2)).symm))
  encode_decode a := Fin.ext (by have fit := a.isLt; omega)

theorem edgeless_labeled_count (g : Graph) (empty : Edgeless g) : count g=3^g.n := by
  unfold count enumeration
  rw [FiniteModels.filterEnumeration_length,List.filter_eq_self.mpr]
  · simp [Enumeration.map,finEnumeration]
  · intro w _
    exact decide_eq_true (fun u v lt e => by rw [empty u v lt] at e; cases e)

theorem edgeless_formula (g : Graph) (hn : 0<g.n) (empty : Edgeless g) :
    3^g.n+3=6*normalizedCount g := by
  classical
  let a := fun w : Models g => Nonconstant hn w.val
  let b := fun w : Normalized g => Nonconstant hn w.val
  let ar := labeledEnumeration g
  let br := normalizedEnumeration g
  letI : BEq (NonconstantNorm g hn × Fin 6) := ⟨fun x y => decide (x=y)⟩
  letI : LawfulBEq (NonconstantNorm g hn × Fin 6) :=
    {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  have nonconstant := witness_count_eq (nonconstantOrbit g hn) (selectProp ar a)
    ((selectProp br b).product (finEnumeration 6))
  have rawConst := witness_count_eq (constantRaw g hn empty) (selectProp ar (fun w => ¬a w)) (finEnumeration 3)
  have normConst := witness_count_eq (constantNorm g hn empty) (selectProp br (fun w => ¬b w)) (finEnumeration 1)
  have rawMass := split_count ar a
  have normMass := split_count br b
  have mass : ar.values.length=3^g.n := by
    simpa only [ar,labeledEnumeration,Enumeration.map,List.length_map,count] using edgeless_labeled_count g empty
  change (selectProp br b).values.length+(selectProp br (fun w => ¬b w)).values.length=normalizedCount g at normMass
  simp only [Enumeration.product_length,finEnumeration,List.length_finRange] at nonconstant rawConst normConst
  omega

theorem zero_normalized_count (g : Graph) (empty : g.n=0) : normalizedCount g=1 := by
  let no : Fin g.n → False := fun i => by have fit := i.isLt; omega
  let e : WitnessEquiv (Normalized g) (Fin 1) := {
    encode _ := 0
    decode _ := ⟨fun i => (no i).elim,⟨fun i => (no i).elim,fun i => (no i).elim⟩⟩
    decode_encode _ := Subtype.ext (funext fun i => (no i).elim)
    encode_decode i := Fin.ext (by have fit := i.isLt; omega) }
  simpa only [normalizedCount,finEnumeration,List.length_finRange] using
    witness_count_eq e (normalizedEnumeration g) (finEnumeration 1)

theorem edgeless_not_divisible (g : Graph) (empty : Edgeless g) : ¬3∣normalizedCount g := by
  by_cases zero : g.n=0
  · rw [zero_normalized_count g zero]
    decide
  · have formula := edgeless_formula g (Nat.pos_of_ne_zero zero) empty
    intro divisible
    obtain ⟨k,same⟩ := divisible
    rw [same] at formula
    by_cases one : g.n=1
    · rw [one] at formula
      omega
    · have eq : g.n=2+(g.n-2) := by omega
      have power : 3^g.n=9*3^(g.n-2) := by
        calc
          3^g.n = 3^(2+(g.n-2)) := congrArg (fun n : Nat => 3^n) eq
          _ = 9*3^(g.n-2) := Nat.pow_add _ _ _
      rw [power] at formula
      omega

end NPFormal.ThreeColorOrbits
