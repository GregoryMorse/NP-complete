import PaletteOR
import NPFormal.PermutationMatrix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

namespace NPFormal.PaletteHelperBound
open PaletteOR (Color bit)

abbrev Edge := Fin 8 × Fin 8

def allEdges : List Edge := PermutationMatrix.pairs 8

abbrev Mask := BitVec allEdges.length

def word (a b z : Bool) (x y : Color) (i : Fin 8) : Color :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => bit a
  | 4 => bit b
  | 5 => bit z
  | 6 => x
  | _ => y

def conflicts (w : Fin 8 → Color) : Mask :=
  (BitVec.ofBoolListLE (allEdges.map (fun e => w e.1 == w e.2))).cast (List.length_map _)

theorem conflict_bit (w : Fin 8 → Color) (i : Fin allEdges.length) :
    (conflicts w).getLsbD i.val=(w (allEdges.get i).1 == w (allEdges.get i).2) := by
  simp only [conflicts,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  have fit : i.val<(allEdges.map (fun e => w e.1 == w e.2)).length := by simp
  rw [← List.getElem_eq_getD (h:=fit) false,List.getElem_map]
  rfl

def wrongWords : List (Bool × Bool × Color × Color) :=
  [false,true].flatMap (fun a => [false,true].flatMap (fun b =>
    (List.finRange 3).flatMap (fun x => (List.finRange 3).map (fun y => (a,b,x,y)))))

def wrongMask (t : Bool × Bool × Color × Color) : Mask :=
  conflicts (word t.1 t.2.1 (!(t.1 || t.2.1)) t.2.2.1 t.2.2.2)

def omitted (a b c d e f : Color) : Mask :=
  conflicts (word false false false a b) ||| conflicts (word false true true c d) |||
    conflicts (word true false true e f)

def unavoidable (a b c d e f : Color) : Bool :=
  let bad := wrongWords.map wrongMask
  let exclude := omitted a b c d e f
  bad.any (fun m => m &&& exclude == m)

theorem census : ∀ a b c d e f : Color,unavoidable a b c d e f=true := by decide +kernel

def valid (es : List Edge) (w : Fin 8 → Color) : Prop := ∀ e∈es,w e.1≠w e.2

theorem two_helpers_impossible (es : List Edge) (ordered : ∀ k∈es,k.1.val<k.2.val)
    (complete : ∀ (a b : Bool),∃ x y,valid es (word a b (a || b) x y)) :
    ∃ (a b : Bool) (x y : Color),valid es (word a b (!(a || b)) x y) := by
  obtain ⟨a,b,ff⟩ := complete false false
  obtain ⟨c,d,ft⟩ := complete false true
  obtain ⟨e,f,tf⟩ := complete true false
  have hit := census a b c d e f
  unfold unavoidable at hit
  obtain ⟨m,hm,isBad⟩ := List.any_eq_true.mp hit
  obtain ⟨⟨u,v,x,y⟩,_,rfl⟩ := List.mem_map.mp hm
  have inclusion := eq_of_beq isBad
  refine ⟨u,v,x,y,?_⟩
  intro edge member equal
  have present : edge∈allEdges := by
    cases edge
    exact (PermutationMatrix.mem_pairs _ _ _).mpr (ordered _ member)
  obtain ⟨i,found⟩ := List.mem_iff_get.mp present
  have same := congrArg (fun q : Mask => q.getLsbD i.val) inclusion
  change ((wrongMask (u,v,x,y)) &&& omitted a b c d e f).getLsbD i.val=(wrongMask (u,v,x,y)).getLsbD i.val at same
  simp only [BitVec.getLsbD_and,wrongMask,omitted,BitVec.getLsbD_or,conflict_bit] at same
  rw [found] at same
  have f₁ : word false false false a b edge.1≠word false false false a b edge.2 := ff _ member
  have f₂ : word false true true c d edge.1≠word false true true c d edge.2 := ft _ member
  have f₃ : word true false true e f edge.1≠word true false true e f edge.2 := tf _ member
  rw [beq_iff_eq.mpr equal,beq_eq_false_iff_ne.mpr f₁,beq_eq_false_iff_ne.mpr f₂,beq_eq_false_iff_ne.mpr f₃] at same
  contradiction

end NPFormal.PaletteHelperBound
