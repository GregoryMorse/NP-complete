import NPFormal.GraphMap.AnchorHeight
import NPFormal.GraphMap.TypedIncidence
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OrderedSpine
open TypedSpine (Links)

structure Layout (s last : Nat) where
  attachment : Fin s → Fin (last+1) × Fin (last+1)
  gap : ∀ i, (attachment i).1.val+3≤(attachment i).2.val
  distinct : ∀ i j, attachment i=attachment j → i=j

abbrev Vertex {s : Nat} (last : Nat) (V : Fin s → Type) := Sum (Fin (last+1)) (Σ i, V i)
abbrev Pattern (s last : Nat) := Vertex last (fun _ : Fin s => Unit)

def Edge {s last : Nat} {V : Fin s → Type} (layout : Layout s last) (links : Links V) :
    Vertex last V → Vertex last V → Prop
  | .inl i,.inl j => j.val=i.val+1
  | .inl i,.inr j => i=(layout.attachment j.1).1
  | .inr i,.inl j => j=(layout.attachment i.1).2
  | .inr i,.inr j => links i.1 j.1 i.2 j.2

def height {s last : Nat} {V : Fin s → Type} (layout : Layout s last) : Vertex last V → Nat
  | .inl i => i.val
  | .inr i => (layout.attachment i.1).1.val+1

def OnSpine {s last : Nat} {V : Fin s → Type} : Vertex last V → Prop
  | .inl _ => True
  | .inr _ => False

theorem increases {s last : Nat} {V : Fin s → Type} {l : Layout s last} {links : Links V}
    (ordered : ∀ i j a b, links i j a b → (l.attachment i).1.val<(l.attachment j).1.val)
    {a b : Vertex last V} (edge : Edge l links a b) : height l a<height l b := by
  cases a with
  | inl i =>
    cases b with
    | inl j => change j.val=i.val+1 at edge; change i.val<j.val; omega
    | inr j => change i=(l.attachment j.1).1 at edge; subst i; exact Nat.lt_succ_self _
  | inr i =>
    cases b with
    | inl j =>
      change j=(l.attachment i.1).2 at edge
      subst j
      have gap := l.gap i.1
      change (l.attachment i.1).1.val+1 < (l.attachment i.1).2.val
      omega
    | inr j => exact Nat.succ_lt_succ (ordered _ _ _ _ edge)

theorem anchors_fixed {s last : Nat} {V : Fin s → Type} {l : Layout s last} {links : Links V}
    (ordered : ∀ i j a b, links i j a b → (l.attachment i).1.val<(l.attachment j).1.val)
    {f : Fin (last+1) → Vertex last V} (walk : NPFormal.AnchorHeight.Walk last (Edge l links) f)
    (i : Fin (last+1)) : f i=.inl i := by
  have bounded (v : Vertex last V) : height l v≤last := by
    cases v with
    | inl j => exact Nat.le_of_lt_succ j.isLt
    | inr j =>
      have gap := l.gap j.1
      have inside := (l.attachment j.1).2.isLt
      change (l.attachment j.1).1.val+1≤last
      omega
  have atTop (v : Vertex last V) (top : height l v=last) : OnSpine v := by
    cases v with
    | inl _ => trivial
    | inr j =>
      have gap := l.gap j.1
      have inside := (l.attachment j.1).2.isLt
      change (l.attachment j.1).1.val+1=last at top
      omega
  have noJump {a b : Vertex last V} (e : Edge l links a b)
      (unit : height l b=height l a+1) (on : OnSpine b) : OnSpine a := by
    cases b with
    | inr _ => exact on.elim
    | inl k =>
      cases a with
      | inl _ => trivial
      | inr j =>
        change k=(l.attachment j.1).2 at e
        subst k
        change (l.attachment j.1).2.val=(l.attachment j.1).1.val+1+1 at unit
        have gap := l.gap j.1
        omega
  refine NPFormal.AnchorHeight.anchors_fixed bounded (increases ordered) OnSpine atTop
    noJump Sum.inl ?_ walk i
  intro j v on eq
  cases v with
  | inl _ => exact congrArg Sum.inl (Fin.ext eq)
  | inr _ => exact on.elim

def readBlock {s last : Nat} {V : Fin s → Type} {l : Layout s last} {links : Links V}
    (i : Fin s) (v : Vertex last V)
    (enter : Edge l links (.inl (l.attachment i).1) v)
    (exit : Edge l links v (.inl (l.attachment i).2)) : {w : V i // v=.inr ⟨i,w⟩} := by
  cases v with
  | inl j =>
    change j.val=(l.attachment i).1.val+1 at enter
    change (l.attachment i).2.val=j.val+1 at exit
    have gap := l.gap i
    omega
  | inr p =>
    obtain ⟨j,w⟩ := p
    have equal : i=j := l.distinct _ _ (Prod.ext enter exit)
    subst j
    exact ⟨w,rfl⟩

def Preserves {s last : Nat} {V : Fin s → Type} (layout : Layout s last)
    (req : TypedIncidence.Required s) (links : Links V) (f : Pattern s last → Vertex last V) : Prop :=
  ∀ a b, Edge layout (TypedIncidence.patternLinks req) a b → Edge layout links (f a) (f b)

def Agrees {s : Nat} {V : Fin s → Type} (req : TypedIncidence.Required s) (links : Links V)
    (w : (i : Fin s) → V i) : Prop :=
  ∀ i j, req i j → links i j (w i) (w j)

def withValues {s last : Nat} {V : Fin s → Type} (w : (i : Fin s) → V i) :
    Pattern s last → Vertex last V
  | .inl i => .inl i
  | .inr i => .inr ⟨i.1,w i.1⟩

theorem preserves {s last : Nat} {V : Fin s → Type} (l : Layout s last)
    (req : TypedIncidence.Required s) (links : Links V) (w : (i : Fin s) → V i)
    (ok : Agrees req links w) : Preserves l req links (withValues w) := by
  intro a b edge
  cases a <;> cases b
  · exact edge
  · exact edge
  · exact edge
  · exact ok _ _ edge

theorem pinned {s last : Nat} {V : Fin s → Type} {l : Layout s last}
    {req : TypedIncidence.Required s} {links : Links V}
    (ordered : ∀ i j a b, links i j a b → (l.attachment i).1.val<(l.attachment j).1.val)
    (f : {f : Pattern s last → Vertex last V // Preserves l req links f}) (i : Fin (last+1)) :
    f.val (.inl i)=.inl i :=
  anchors_fixed ordered (fun a b e => f.property (.inl a) (.inl b) e) i

def valuesAt {s last : Nat} {V : Fin s → Type} {l : Layout s last}
    {req : TypedIncidence.Required s} {links : Links V}
    (ordered : ∀ i j a b, links i j a b → (l.attachment i).1.val<(l.attachment j).1.val)
    (f : {f : Pattern s last → Vertex last V // Preserves l req links f}) (i : Fin s) :
    {w : V i // f.val (.inr ⟨i,()⟩)=.inr ⟨i,w⟩} := by
  have enter := f.property (.inl (l.attachment i).1) (.inr ⟨i,()⟩) rfl
  have exit := f.property (.inr ⟨i,()⟩) (.inl (l.attachment i).2) rfl
  rw [pinned ordered f] at enter exit
  exact readBlock i _ enter exit

def homWitnesses {s last : Nat} {V : Fin s → Type} (l : Layout s last)
    (req : TypedIncidence.Required s) (links : Links V)
    (ordered : ∀ i j a b, links i j a b → (l.attachment i).1.val<(l.attachment j).1.val) :
    WitnessEquiv {w : (i : Fin s) → V i // Agrees req links w}
      {f : Pattern s last → Vertex last V // Preserves l req links f} where
  encode w := ⟨withValues w.val,preserves l req links w.val w.property⟩
  decode f := ⟨fun i => (valuesAt ordered f i).val,fun i j needs => by
    have edge := f.property (.inr ⟨i,()⟩) (.inr ⟨j,()⟩) needs
    rw [(valuesAt ordered f i).property,(valuesAt ordered f j).property] at edge
    exact edge⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    have equal := (valuesAt ordered ⟨withValues w.val,preserves l req links w.val w.property⟩ i).property
    change (Sum.inr ⟨i,w.val i⟩ : Vertex last V)=Sum.inr ⟨i,_⟩ at equal
    cases equal
    rfl
  encode_decode f := by
    apply Subtype.ext
    funext x
    cases x with
    | inl i => exact (pinned ordered f i).symm
    | inr i => obtain ⟨i,⟨⟩⟩ := i; exact (valuesAt ordered f i).property.symm

theorem injective_values {s last : Nat} {V : Fin s → Type} (w : (i : Fin s) → V i)
    (a b : Pattern s last) (equal : withValues w a=withValues w b) : a=b := by
  let forget : Vertex last V → Pattern s last
    | .inl i => .inl i
    | .inr i => .inr ⟨i.1,()⟩
  have inverse (x : Pattern s last) : forget (withValues w x)=x := by
    cases x with
    | inl _ => rfl
    | inr t => obtain ⟨_,⟨⟩⟩ := t; rfl
  simpa only [inverse] using congrArg forget equal

theorem reflects_values {s last : Nat} {V : Fin s → Type} (l : Layout s last)
    (req : TypedIncidence.Required s) (links : Links V)
    (only : ∀ i j a b, links i j a b → req i j) (w : (i : Fin s) → V i)
    (a b : Pattern s last) (edge : Edge l links (withValues w a) (withValues w b)) :
    Edge l (TypedIncidence.patternLinks req) a b := by
  cases a <;> cases b
  · exact edge
  · exact edge
  · exact edge
  · exact only _ _ _ _ edge

end NPFormal.OrderedSpine
