import ChoiceRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions LocalTupleGraph OrCubeBounds LocalTupleClauses

/- Duplicate the sole choice in a one-vertex block. Only the tag is new.
    The following equivalence works for any incidence relation. -/
namespace Plan
variable (p : Plan) (u : Fin p.m) (unit : p.d u=1)

def copies (j : Fin p.m) := if j=u then 2 else p.d j

def collapse (j : Fin p.m) (k : Fin (p.copies u j)) : Fin (p.d j) :=
  if h : j=u then ⟨0,by rw [h,unit]; decide⟩
  else Fin.cast (ite_eq_right h : p.copies u j=p.d j) k

def clone : Plan where
  n := p.n
  m := p.m
  d := p.copies u
  fits x y := p.fits x ⟨y.1,p.collapse u unit y.1 y.2⟩

def expand (a : p.Picks) (t : Fin 2) : (p.clone u unit).Picks :=
  (a.1,fun j : Fin p.m => if h : j=u then Fin.cast (ite_eq_left h : p.copies u j=2).symm t
   else Fin.cast (ite_eq_right h : p.copies u j=p.d j).symm (a.2 j))

def reduce (a : (p.clone u unit).Picks) : p.Picks :=
  (a.1,fun j => p.collapse u unit j (a.2 j))

def readTag (a : (p.clone u unit).Picks) : Fin 2 :=
  Fin.cast (ite_eq_left rfl : p.copies u u=2) (a.2 u)

theorem reduce_expand (a : p.Picks) (t : Fin 2) :
    p.reduce u unit (p.expand u unit a t)=a := by
  refine Prod.ext rfl ?_
  refine funext (fun j : Fin p.m => ?_)
  apply Fin.ext
  by_cases same : j=u
  · subst j
    have le := (a.2 u).isLt
    simp [reduce,collapse]
    omega
  · simp [reduce,collapse,expand,same]; rfl

theorem expand_reduce (a : (p.clone u unit).Picks) :
    p.expand u unit (p.reduce u unit a) (p.readTag u unit a)=a := by
  refine Prod.ext rfl ?_
  refine funext (fun j : Fin p.m => ?_)
  apply Fin.ext
  by_cases same : j=u
  · subst j
    simp [expand,readTag]; rfl
  · simp [expand,reduce,collapse,dite_eq_right same]; rfl

def clonePicks : WitnessEquiv {a // (p.clone u unit).legal a} ({a // p.legal a} × Fin 2) where
  encode a := (⟨p.reduce u unit a.val,a.property⟩,p.readTag u unit a.val)
  decode w := ⟨p.expand u unit w.1.val w.2,by
    change p.legal (p.reduce u unit (p.expand u unit w.1.val w.2))
    rw [reduce_expand]
    exact w.1.property⟩
  decode_encode a := Subtype.ext (p.expand_reduce u unit a.val)
  encode_decode w := by
    refine Prod.ext (Subtype.ext (p.reduce_expand u unit w.1.val w.2)) ?_
    change p.readTag u unit (p.expand u unit w.1.val w.2)=w.2
    simp [readTag,expand]; rfl

def blockCost (j : Fin p.m) :=
  pairs (p.d j) + mass (List.finRange (p.d j)) (fun k => p.pinsAt ⟨j,k⟩)

theorem blockEdges :
    GraphComplements.edgeCount p.output.graph = p.n+mass (List.finRange p.m) p.blockCost := by
  rw [edges,rightMass,Nat.add_assoc,← mass_add]
  rfl

theorem cloneCost (j : Fin p.m) :
    (p.clone u unit).blockCost j=p.blockCost j+
      (if u=j then 1+p.pinsAt ⟨u,⟨0,by omega⟩⟩ else 0) := by
  have onPins (j : Fin p.m) (k : Fin (p.copies u j)) :
      (p.clone u unit).pinsAt ⟨j,k⟩=p.pinsAt ⟨j,p.collapse u unit j k⟩ := rfl
  change pairs (p.copies u j)+mass (List.finRange (p.copies u j))
    (fun k => (p.clone u unit).pinsAt ⟨j,k⟩)=_
  simp only [onPins,blockCost]
  by_cases h : j=u
  · subst j
    have unique (k : Fin (p.d u)) : k=⟨0,by omega⟩ := Fin.ext (by simp; omega)
    have one : ∀ k : Fin (p.d u),p.pinsAt ⟨u,k⟩=p.pinsAt ⟨u,⟨0,by omega⟩⟩ :=
      fun k => congrArg (fun a => p.pinsAt ⟨u,a⟩) (unique k)
    simp only [one,mass_const,List.length_finRange,copies,ite_eq_left rfl,unit,↓reduceIte]
    have small : pairs 1=0 ∧ pairs 2=1 := by decide
    omega
  · have eq := Ne.symm h
    simp only [ite_eq_right eq,Nat.add_zero,collapse,dite_eq_right h]
    have move {m n : Nat} (e : m=n) (f : Fin n → Nat) :
        pairs m + mass (List.finRange m) (fun k => f (Fin.cast e k)) =
        pairs n + mass (List.finRange n) f := by subst m; rfl
    exact move (ite_eq_right h : p.copies u j=p.d j) (fun k => p.pinsAt ⟨j,k⟩)
theorem cloneSizes :
    (p.clone u unit).output.graph.n = p.output.graph.n+1 ∧
    GraphComplements.edgeCount (p.clone u unit).output.graph =
      GraphComplements.edgeCount p.output.graph + (1+p.pinsAt ⟨u,⟨0,by omega⟩⟩) := by
  constructor
  · have tally (j : Fin p.m) : p.copies u j=p.d j+(if u=j then 1 else 0) := by
      by_cases same : j=u
      · subst j; simp [copies,unit]
      · simp [copies,same,Ne.symm same]
    change p.n*2+SequentialSlots.size p.m (p.copies u)=p.order+1
    unfold order
    rw [SequentialSlots.size_eq_sum,SequentialSlots.size_eq_sum]
    change p.n*2+mass (List.finRange p.m) (p.copies u)=p.n*2+mass (List.finRange p.m) p.d+1
    rw [mass_congr _ _ _ tally,mass_add,blockMass u (fun _ => 1),Nat.add_assoc]
  · rw [blockEdges,blockEdges]
    change p.n + mass (List.finRange p.m) (p.clone u unit).blockCost=_
    rw [mass_congr _ _ _ (p.cloneCost u unit),mass_add,
        blockMass u (fun _ => 1+p.pinsAt ⟨u,⟨0,by omega⟩⟩),Nat.add_assoc]

end Plan

variable (p : CNF) (u : Index p) (h : width p u=1)
abbrev unitGraph := ((layout p true 0).clone u h).output

def unitWitnesses :
    WitnessEquiv (Solutions IS (unitGraph p u h)) (Solutions satProblem p × Fin 2) :=
  let fixed : WitnessEquiv (Legal p true 0) (Solutions satProblem p) :=
    (uniquePicks p 0).symm.trans
      ⟨Prod.fst,fun x => (x,Fin.elim0),fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i),fun _ => rfl⟩
  let base := layout p true 0
  (((base.clone u h).witnesses.symm.trans (base.clonePicks u h))).trans
    (fixed.product (WitnessEquiv.refl _))

theorem unitVector :
    vector (unitGraph p u h)=(sizes p 0+1,costs p true 0+2,((p.n+(clauses p).length : Nat) : Int)) := by
  obtain ⟨nodes,links⟩ := (layout p true 0).cloneSizes u h
  have one (d : Nat) (i : Fin d) (eq : d=1) : pins (cube true i)=1 := by
    subst d
    have same : i=0 := by omega
    subst i
    decide
  have cnt (i : Fin (width p u)) : (layout p true 0).pinsAt ⟨u,i⟩=1 :=
    (distinctPins _ _ _ _ _).trans (one _ _ h)
  rw [order] at nodes
  rw [edges] at links
  have amount := congrArg (fun z => costs p true 0 + (1+z)) (cnt ⟨0,by omega⟩)
  have exactLinks := links.trans amount
  unfold vector unitGraph
  rw [nodes,exactLinks]
  rfl

theorem unitDominates (f : Family p) (c : Index p → Nat)
    (pos : ∀ i,0<c i) (law : ∀ i,Uniform (f i) (c i))
    (j : Index p) (live : 0<width p j) (strict : 2≤c j) :
    (unitGraph p u h).graph.n≤Nodes p f ∧
      GraphComplements.edgeCount (unitGraph p u h).graph≤Edges p f := by
  have eq := unitVector p u h
  unfold vector at eq
  obtain ⟨v,e⟩ := internalCost p f c pos law j live strict
  rw [(plusTag p).2] at e
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj (Prod.mk.inj eq).2).1]
  omega

end SubsetChoices
