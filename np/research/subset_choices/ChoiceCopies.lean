import ChoiceRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions LocalTupleGraph OrCubeBounds

/- Each layer may carry its own tag. Copies are consecutive within a row. -/
namespace Plan
variable (p : Plan) (c : Fin p.m → Nat) (pos : ∀ i,0<c i)

abbrev code (i : Fin p.m) := WitnessEquiv.finProduct (p.d i) (c i) (pos i)
abbrev Tags := (i : Fin p.m) → Fin (c i)

def copies : Plan where
  n := p.n
  m := p.m
  d i := p.d i*c i
  fits x y := p.fits x ⟨y.1,((p.code c pos y.1).decode y.2).1⟩

def expand (a : p.Picks) (t : p.Tags c) : (p.copies c pos).Picks :=
  (a.1,fun j => (p.code c pos j).encode (a.2 j,t j))

def reduce (a : (p.copies c pos).Picks) : p.Picks :=
  (a.1,fun j => ((p.code c pos j).decode (a.2 j)).1)

def readTags (a : (p.copies c pos).Picks) : p.Tags c :=
  fun j => ((p.code c pos j).decode (a.2 j)).2

theorem reduce_expand (a : p.Picks) (t : p.Tags c) :
    p.reduce c pos (p.expand c pos a t)=a := by
  refine Prod.ext rfl (funext fun j => ?_)
  exact congrArg Prod.fst ((p.code c pos j).decode_encode (a.2 j,t j))

theorem expand_reduce (a : (p.copies c pos).Picks) :
    p.expand c pos (p.reduce c pos a) (p.readTags c pos a)=a := by
  refine Prod.ext rfl (funext fun j => ?_)
  exact (p.code c pos j).encode_decode _

def clonePicks : WitnessEquiv {a // (p.copies c pos).legal a} ({a // p.legal a} × p.Tags c) where
  encode a := (⟨p.reduce c pos a.val,a.property⟩,p.readTags c pos a.val)
  decode w := ⟨p.expand c pos w.1.val w.2,by
    change p.legal (p.reduce c pos (p.expand c pos w.1.val w.2))
    rw [reduce_expand]
    exact w.1.property⟩
  decode_encode a := Subtype.ext (p.expand_reduce c pos a.val)
  encode_decode w := by
    refine Prod.ext (Subtype.ext (p.reduce_expand c pos w.1.val w.2)) (funext fun j => ?_)
    exact congrArg Prod.snd ((p.code c pos j).decode_encode (w.1.val.2 j,w.2 j))

def pinMass (j : Fin p.m) := mass (List.finRange (p.d j)) (fun k => p.pinsAt ⟨j,k⟩)

theorem copyMass (j : Fin p.m) :
    (p.copies c pos).pinMass j=c j*p.pinMass j := by
  let e := p.code c pos j
  let enum := ((finEnumeration (p.d j)).product (finEnumeration (c j))).map e
  have perm : enum.values.Perm (List.finRange (p.d j*c j)) :=
    (List.perm_ext_iff_of_nodup enum.nodup (List.nodup_finRange _)).mpr
      (fun a => iff_of_true (enum.complete a) (List.mem_finRange a))
  let cost := fun k => p.pinsAt ⟨j,(e.decode k).1⟩
  change mass (List.finRange (p.d j*c j)) cost=_
  rw [← permMass perm]
  have pull {A B : Type} (xs : List A) (f : A → B) (g : B → Nat) :
      mass (xs.map f) g=mass xs (fun x => g (f x)) := by
    simp [mass,List.map_map,Function.comp_def]
  unfold enum Enumeration.map Enumeration.product
  rw [pull,overList]
  simp only [pull,cost,e.decode_encode,mass_const,finEnumeration,List.length_finRange,
    Nat.mul_comm _ (c j),mass_mul,pinMass]

theorem cloneSizes :
    (p.copies c pos).output.graph.n = p.n*2+mass (List.finRange p.m) (fun j => p.d j*c j) ∧
    GraphComplements.edgeCount (p.copies c pos).output.graph =
      p.n+mass (List.finRange p.m) (fun j => pairs (p.d j*c j)+c j*p.pinMass j) := by
  constructor
  · exact congrArg (p.n*2+·) (SequentialSlots.size_eq_sum _ (fun j => p.d j*c j))
  · rw [edges,rightMass,Nat.add_assoc,← mass_add]
    apply congrArg (p.n+·)
    apply mass_congr
    intro j
    exact congrArg (pairs (p.d j*c j)+·) (p.copyMass c pos j)

end Plan

variable (p : CNF) (c : Index p → Nat) (pos : ∀ j,0<c j)
abbrev copied := ((layout p true 0).copies c pos).output

def copiedWitnesses : WitnessEquiv (Solutions IS (copied p c pos))
    (Solutions satProblem p × ((i : Index p) → Fin (c i))) :=
  let fixed : WitnessEquiv (Legal p true 0) (Solutions satProblem p) :=
    (uniquePicks p 0).symm.trans
      ⟨Prod.fst,fun x => (x,Fin.elim0),fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i),fun _ => rfl⟩
  let base := layout p true 0
  ((base.copies c pos).witnesses.symm.trans (base.clonePicks c pos)).trans
    (fixed.product (WitnessEquiv.refl _))

theorem rowPins (j : Index p) :
    (layout p true 0).pinMass j=width p j+pairs (width p j) := by
  have h := mass_congr (List.finRange (width p j)) _ _ (distinctPins p true 0 j)
  have eq := prefix_cost (width p j) 1
  rw [← prefixOne,Nat.one_mul] at eq
  simp only [rows,mass,List.map_map,Function.comp_def] at eq
  exact h.trans eq

end SubsetChoices
