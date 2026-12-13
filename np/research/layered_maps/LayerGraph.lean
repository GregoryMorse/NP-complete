import LayerWalk
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

open GraphMapRelations (Mode)

variable (p : Instance)

structure Layout (p : Instance) where
  edge : Edges (order p)
  increasing : ∀ i j, edge i j=true → i.val<j.val
  keep : ∀ i j, needed p i j → edge i j=true
  rigid : Rigid edge
  extra : Fin (order p) → Nat

def base (extra : Fin (order p) → Nat) : Layout p :=
  ⟨mandatory p,forward p,fun i j h => (required p i j).mpr (.inl h),rigidity p,extra⟩

variable (l : Layout p)

abbrev Pick (i : Fin (order p)) := labelType p i × Fin (l.extra i+1)
abbrev Vertex := Σ i, Pick p l i

def width (i : Fin (order p)) := GraphVertexCodec.capacities p i * (l.extra i+1)
def size := SequentialSlots.size (order p) (width p l)

def ids : WitnessEquiv (Vertex p l) (Fin (size p l)) :=
  let e (i : Fin (order p)) : WitnessEquiv (Pick p l i) (Fin (width p l i)) :=
    ((GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p i)).product
      (WitnessEquiv.refl _)).trans (WitnessEquiv.finProduct _ _ (by omega))
  let packed : WitnessEquiv (Vertex p l) (Σ i, Fin (width p l i)) :=
    ⟨fun a => ⟨a.1,(e a.1).encode a.2⟩,fun a => ⟨a.1,(e a.1).decode a.2⟩,
      fun a => congrArg (Sigma.mk a.1) ((e a.1).decode_encode a.2),
      fun a => congrArg (Sigma.mk a.1) ((e a.1).encode_decode a.2)⟩
  packed.trans (BlockRanks.orderedBlocks (order p) (width p l))

def linked (a b : Vertex p l) : Bool :=
  l.edge a.1 b.1 && (!IncidenceDecisions.neededBit p a.1 b.1 ||
    IncidenceDecisions.linksBit p a.1 b.1 a.2.1 b.2.1)

theorem linked_iff (a b : Vertex p l) :
    linked p l a b=true ↔ l.edge a.1 b.1=true ∧
      (needed p a.1 b.1 → links p a.1 b.1 a.2.1 b.2.1) := by
  simp only [linked,Bool.and_eq_true,GraphMapData.implies_iff,IncidenceDecisions.needed_iff,
    IncidenceDecisions.links_iff]

def graph : GraphMapData.Instance where
  sources := order p
  targets := size p l
  directed := true
  pattern := l.edge
  host a b := linked p l ((ids p l).decode a) ((ids p l).decode b)
  pattern_simple := ⟨fun i => Bool.eq_false_iff.mpr (fun e =>
    (Nat.lt_irrefl _) (l.increasing i i e)),fun h => by contradiction⟩
  host_simple := ⟨fun i => Bool.eq_false_iff.mpr (fun e =>
    (Nat.lt_irrefl _) (l.increasing _ _ ((linked_iff p l _ _).mp e).1)),fun h => by contradiction⟩

abbrev Good := {w : (i : Fin (order p)) → labelType p i //
    TypedIncidence.Agrees (needed p) (links p) w}
abbrev Tags := (i : Fin (order p)) → Fin (l.extra i+1)

def place (x : Good p × Tags p l) (i : Fin (order p)) : Vertex p l := ⟨i,x.1.val i,x.2 i⟩

variable (mode : Mode)

def send (x : Good p × Tags p l) : Solutions (GraphMapData.problem mode) (graph p l) := by
  refine ⟨fun i => (ids p l).encode (place p l x i),?_,?_,?_⟩
  · intro i j e
    change linked p l ((ids p l).decode ((ids p l).encode (place p l x i)))
      ((ids p l).decode ((ids p l).encode (place p l x j)))=true
    rw [(ids p l).decode_encode,(ids p l).decode_encode,linked_iff]
    exact ⟨e,x.1.property i j (l.increasing i j e)⟩
  · intro _ i j eq
    have read := congrArg (ids p l).decode eq
    simp only [(ids p l).decode_encode] at read
    exact congrArg Sigma.fst read
  · intro _ i j e
    change linked p l ((ids p l).decode ((ids p l).encode (place p l x i)))
      ((ids p l).decode ((ids p l).encode (place p l x j)))=true at e
    rw [(ids p l).decode_encode,(ids p l).decode_encode,linked_iff] at e
    exact e.1

def readAt (i : Fin (order p)) (a : Vertex p l) (h : a.1=i) : Pick p l i :=
  h ▸ a.2

theorem restore (i : Fin (order p)) (a : Vertex p l) (h : a.1=i) :
    Sigma.mk i (readAt p l i a h)=a := by subst i; rfl

def unpack (y : Solutions (GraphMapData.problem mode) (graph p l)) :
    {x : Good p × Tags p l // ∀ i, place p l x i=(ids p l).decode (y.val i)} := by
  let f := fun i => (ids p l).decode (y.val i)
  have preserves (i j) (h : l.edge i j=true) : linked p l (f i) (f j)=true :=
    y.property.1 i j h
  have fixed := l.rigid (fun i => (f i).1) (fun i j e =>
    l.increasing _ _ ((linked_iff p l _ _).mp (preserves i j e)).1)
  let a := fun i => readAt p l i (f i) (fixed i)
  have orig (i) : Sigma.mk i (a i)=f i := restore p l i (f i) (fixed i)
  refine ⟨(⟨fun i => (a i).1,?_⟩,fun i => (a i).2),orig⟩
  intro i j _ h
  have e := preserves i j (l.keep i j h)
  rw [← orig i,← orig j,linked_iff] at e
  exact e.2 h

def choices : WitnessEquiv (Good p × Tags p l) (Solutions (GraphMapData.problem mode) (graph p l)) where
  encode := send p l mode
  decode y := (unpack p l mode y).val
  encode_decode y := by
    apply Subtype.ext
    funext i
    exact (congrArg (ids p l).encode ((unpack p l mode y).property i)).trans ((ids p l).encode_decode _)
  decode_encode x := by
    let y := unpack p l mode (send p l mode x)
    have same (i) : (y.val.1.val i,y.val.2 i)=(x.1.val i,x.2 i) := by
      have e : place p l y.val i=place p l x i := (y.property i).trans ((ids p l).decode_encode _)
      exact eq_of_heq (Sigma.mk.inj e).2
    exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (same i)))
      (funext fun i => congrArg Prod.snd (same i))

end Layered
