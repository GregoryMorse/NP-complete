import SatPaletteCompiler
import NPFormal.GraphMap.PermutationRanks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PalettePermutations
open PaletteLayout
open PaletteOR (Color)
open PermutationMatrix (Permutation Bijection select vertices)

abbrev Tag := Permutation 3

def triangle {n : Nat} (pins : 3≤n) : List (PaletteLayout.Edge n) :=
  [⟨anchor pins 0,anchor pins 1,by change 0<1; decide⟩,
   ⟨anchor pins 0,anchor pins 2,by change 0<2; decide⟩,
   ⟨anchor pins 1,anchor pins 2,by change 1<2; decide⟩]

theorem palette_bijective : ∀ a b c : Color,a≠b → a≠c → b≠c →
    ∀ x : Color,x=a ∨ x=b ∨ x=c := by decide

def palette {n : Nat} (pins : 3≤n) (w : Fin n → Color) (ok : proper (triangle pins) w) : Tag :=
  ⟨fun i => w (anchor pins i),by
    let f := fun i => w (anchor pins i)
    have a : f 0≠f 1 := ok _ (List.mem_cons_self)
    have b : f 0≠f 2 := ok _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have c : f 1≠f 2 := ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨?_,?_⟩
    · intro i j same
      have small : ∀ u : Color,u=0 ∨ u=1 ∨ u=2 := by decide
      rcases small i with rfl|rfl|rfl <;> rcases small j with rfl|rfl|rfl
      · rfl
      · exact (a same).elim
      · exact (b same).elim
      · exact (a same.symm).elim
      · rfl
      · exact (c same).elim
      · exact (b same.symm).elim
      · exact (c same.symm).elim
      · rfl
    · intro x
      rcases palette_bijective _ _ _ a b c x with h|h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩⟩

def inverseEntry (tag : Tag) (c : Color) : {i : Color // (tag.val i==c)=true} :=
  select (vertices 3) (fun i => tag.val i==c) (by obtain ⟨i,h⟩ := tag.property.2 c; exact ⟨i,by simp [h]⟩)

def inverse (tag : Tag) (c : Color) : Color := (inverseEntry tag c).val

@[simp] theorem apply_inverse (tag : Tag) (c : Color) : tag.val (inverse tag c)=c :=
  eq_of_beq (inverseEntry tag c).property

@[simp] theorem inverse_apply (tag : Tag) (c : Color) : inverse tag (tag.val c)=c :=
  tag.property.1 _ _ (apply_inverse tag (tag.val c))

abbrev Anchored {n : Nat} (pins : 3≤n) (es : List (PaletteLayout.Edge n)) := {w // accepted pins es w}

abbrev Raw {n : Nat} (pins : 3≤n) (es : List (PaletteLayout.Edge n)) := {w // proper (triangle pins++es) w}

def tagOf {n : Nat} {pins : 3≤n} {es : List (PaletteLayout.Edge n)} (w : Raw pins es) : Tag :=
  palette pins w.val ((proper_append _ _ _).mp w.property).1

def normalize {n : Nat} {pins : 3≤n} {es : List (PaletteLayout.Edge n)} (w : Raw pins es) : Anchored pins es :=
  let t := tagOf w
  ⟨fun i => inverse t (w.val i),⟨fun c => inverse_apply t c,by
    intro edge present equal
    have h := congrArg t.val equal
    simp only [apply_inverse] at h
    exact ((proper_append _ _ _).mp w.property).2 edge present h⟩⟩

def recolor {n : Nat} {pins : 3≤n} {es : List (PaletteLayout.Edge n)} (w : Anchored pins es) (t : Tag) : Raw pins es :=
  ⟨fun i => t.val (w.val i),(proper_append _ _ _).mpr ⟨by
    have fixed (i : Color) := w.property.1 i
    have a := t.property.1 0 1
    have b := t.property.1 0 2
    have c := t.property.1 1 2
    simp only [proper,triangle,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,fixed]
    exact ⟨fun e => (by decide : (0 : Color)≠1) (a e),fun e => (by decide : (0 : Color)≠2) (b e),
      fun e => (by decide : (1 : Color)≠2) (c e)⟩,
    fun e present eq => w.property.2 e present (t.property.1 _ _ eq)⟩⟩

theorem recolor_tag {n : Nat} {pins : 3≤n} {es : List (PaletteLayout.Edge n)} (w : Anchored pins es) (t : Tag) :
    tagOf (recolor w t)=t := by
  apply Subtype.ext
  funext i
  change t.val (w.val (anchor pins i))=t.val i
  rw [w.property.1]

def factorSix {n : Nat} (pins : 3≤n) (es : List (PaletteLayout.Edge n)) :
    WitnessEquiv (Raw pins es) (Anchored pins es × Fin 6) where
  encode w := (normalize w,(PermutationRanks.rank 3).encode (tagOf w))
  decode w := recolor w.1 ((PermutationRanks.rank 3).decode w.2)
  decode_encode w := by
    change recolor (normalize w) ((PermutationRanks.rank 3).decode ((PermutationRanks.rank 3).encode (tagOf w)))=w
    rw [WitnessEquiv.decode_encode]
    exact Subtype.ext (funext fun i => apply_inverse (tagOf w) (w.val i))
  encode_decode w := by
    let t := (PermutationRanks.rank 3).decode w.2
    have same := recolor_tag w.1 t
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change inverse (tagOf (recolor w.1 t)) (t.val (w.1.val i))=w.1.val i
      rw [same,inverse_apply]
    · change (PermutationRanks.rank 3).encode (tagOf (recolor w.1 t))=w.2
      rw [same]
      exact (PermutationRanks.rank 3).encode_decode w.2

structure Frame where
  dim : Nat
  pins : 3≤dim
  body : List (PaletteLayout.Edge dim)

def frame (p : CNF) : Frame :=
  if []∈p.clauses then ⟨4,by decide,SatPaletteCompiler.impossibleEdges⟩
  else ⟨(plan p).dim,(plan p).pins,(plan p).edges⟩
where plan := PaletteTape.plan

def frameCodec (p : CNF) : WitnessEquiv (Solutions satProblem p) (Anchored (frame p).pins (frame p).body) := by
  by_cases h : []∈p.clauses
  · rw [frame,ite_eq_left h]
    exact FiniteResolution.empty (SatPaletteCompiler.empty_no_model p h)
      (fun w => SatPaletteCompiler.impossible_raw w.val w.property)
  · rw [frame,ite_eq_right h]
    exact SatPaletteCompiler.liveCodec p h

def rawProblem : Problem :=
  ⟨ColorTableBridge.Graph,fun g => Fin g.n → Color,
    fun g w => ColorTableBridge.proper g (fun i => (w i).val)⟩

def graph (f : Frame) : ColorTableBridge.Graph := PaletteTrim.graph (triangle f.pins++f.body)

def rawCodec (f : Frame) : WitnessEquiv (Solutions rawProblem (graph f)) (Raw f.pins f.body) :=
  (WitnessEquiv.refl _).restrict _ _ (PaletteTrim.graph_proper _)

def rawSat : UniformReduction satProblem rawProblem where
  map p := graph (frame p)
  factor _ := 6
  positive _ := by decide
  witnesses p := ((rawCodec (frame p)).trans (factorSix _ _)).trans
    ((frameCodec p).symm.product (WitnessEquiv.refl (Fin 6)))

def rawThree : UniformReduction NumericRoutes.threeSatProblem rawProblem where
  map p := rawSat.map p.val
  factor _ := 6
  positive _ := by decide
  witnesses p := rawSat.witnesses p.val

def growth {n : Nat} (w : Fin n → Color) : Prop :=
  ∀ i c,c.val<(w i).val → ∃ j : Fin n,j.val<i.val ∧ w j=c

theorem growth_of_frame {n : Nat} {pins : 3≤n} {w : Fin n → Color}
    (fixed : ∀ i,w (anchor pins i)=i) : growth w := by
  intro i c low
  refine ⟨anchor pins c,?_ ,fixed c⟩
  change c.val<i.val
  by_cases earlier : i.val<3
  · have eq : anchor pins ⟨i.val,earlier⟩=i := Fin.ext rfl
    have v := congrArg Fin.val (fixed ⟨i.val,earlier⟩)
    rw [eq] at v
    change (w i).val=i.val at v
    omega
  · have fit := c.isLt
    omega

theorem frame_of_growth {n : Nat} {pins : 3≤n} {w : Fin n → Color}
    (proper : PaletteLayout.proper (triangle pins) w) (grows : growth w) : ∀ i,w (anchor pins i)=i := by
  let t := palette pins w proper
  have zero : t.val 0=0 := by
    by_cases h : 0<(t.val 0).val
    · obtain ⟨i,less,_⟩ := grows (anchor pins 0) 0 h
      change i.val<0 at less
      omega
    · exact Fin.ext (by change (t.val 0).val=0; omega)
  have one : t.val 1=1 := by
    have differs : t.val 1≠0 := fun eq => (by decide : (1 : Color)≠0) (t.property.1 _ _ (eq.trans zero.symm))
    by_cases h : 1<(t.val 1).val
    · obtain ⟨i,less,atI⟩ := grows (anchor pins 1) 1 h
      change i.val<1 at less
      have eq : i=anchor pins 0 := Fin.ext (by change i.val=0; omega)
      rw [eq] at atI
      exact ((by decide : (0 : Color)≠1) (zero.symm.trans atI)).elim
    · have diff : (t.val 1).val≠0 := fun eq => differs (Fin.ext eq)
      exact Fin.ext (by change (t.val 1).val=1; omega)
  have two : t.val 2=2 := by
    have a : t.val 2≠0 := fun h => (by decide : (2 : Color)≠0) (t.property.1 _ _ (h.trans zero.symm))
    have b : t.val 2≠1 := fun h => (by decide : (2 : Color)≠1) (t.property.1 _ _ (h.trans one.symm))
    exact (by decide : ∀ u : Color,u≠0 → u≠1 → u=2) _ a b
  intro i
  have all : ∀ c : Color,c=0 ∨ c=1 ∨ c=2 := by decide
  rcases all i with rfl|rfl|rfl
  · exact zero
  · exact one
  · exact two

theorem normalized_iff {n : Nat} (pins : 3≤n) (es : List (PaletteLayout.Edge n)) (w : Fin n → Color) :
    accepted pins es w ↔ proper (triangle pins++es) w ∧ growth w := by
  rw [proper_append]
  constructor
  · intro h
    have fixed := h.1
    have triangleOk : proper (triangle pins) w := by
      simp only [proper,triangle,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,fixed]
      decide
    exact ⟨⟨triangleOk,h.2⟩,growth_of_frame h.1⟩
  · exact fun ⟨⟨base,rest⟩,grows⟩ => ⟨frame_of_growth base grows,rest⟩

def normalizedProblem : Problem :=
  ⟨ColorTableBridge.Graph,fun g => Fin g.n → Color,
    fun g w => ColorTableBridge.proper g (fun i => (w i).val) ∧ growth w⟩

def normalizedCodec (f : Frame) : WitnessEquiv (Anchored f.pins f.body) (Solutions normalizedProblem (graph f)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w =>
    (normalized_iff f.pins f.body w).trans (and_congr_left' (PaletteTrim.graph_proper _ w).symm))

def normalizedSat : ParsimoniousReduction satProblem normalizedProblem where
  map p := graph (frame p)
  witnesses p := (frameCodec p).trans (normalizedCodec (frame p))

def normalizedThree : ParsimoniousReduction NumericRoutes.threeSatProblem normalizedProblem where
  map p := normalizedSat.map p.val
  witnesses p := normalizedSat.witnesses p.val

end NPFormal.PalettePermutations
