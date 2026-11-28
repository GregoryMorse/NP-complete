import DeletionDirectedInit
import DeletionFan
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionParityWalk
open DeletionBidirectedView (Walk)
open DeletionDirectedInit (walk_map)

def port {n : Nat} (i : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨2*i.val+b.toNat,by have bound := i.isLt; cases b <;> simp <;> omega⟩

def vertex {n : Nat} (i : Fin (2*n)) : Fin n := ⟨i.val/2,by have h := i.isLt; omega⟩

def parity {n : Nat} (i : Fin (2*n)) : Bool := decide (i.val%2=1)

@[simp] theorem vertex_port {n : Nat} (i : Fin n) (b : Bool) : vertex (port i b)=i := by
  apply Fin.ext
  cases b <;> simp [vertex,port] <;> omega

@[simp] theorem parity_port {n : Nat} (i : Fin n) (b : Bool) : parity (port i b)=b := by
  cases b <;> simp [parity,port] <;> omega

@[simp] theorem port_vertex {n : Nat} (i : Fin (2*n)) : port (vertex i) (parity i)=i := by
  apply Fin.ext
  unfold port vertex parity
  by_cases h : i.val%2=1 <;> simp [h] <;> omega

def Lifted {n : Nat} (arc : Fin n → Fin n → Prop) (a b : Fin (2*n)) : Prop :=
  arc (vertex a) (vertex b) ∧ parity a≠parity b

abbrev Path {n : Nat} (arc : Fin n → Fin n → Prop) := Walk (Lifted arc) (fun _ => false)

def Joined {n : Nat} (arc : Fin n → Fin n → Prop) (a b : Fin (2*n)) : Prop := a=b ∨ Path arc a b

theorem joined_trans {n : Nat} {arc : Fin n → Fin n → Prop} {a b c : Fin (2*n)}
    (left : Joined arc a b) (right : Joined arc b c) : Joined arc a c := by
  rcases left with rfl | left
  · exact right
  · rcases right with rfl | right
    · exact Or.inr left
    · exact Or.inr (Walk.append left right)

theorem joined_reverse {n : Nat} {arc : Fin n → Fin n → Prop} (symm : ∀ i j,arc i j → arc j i)
    {a b : Fin (2*n)} (h : Joined arc a b) : Joined arc b a := by
  rcases h with eq | walk
  · exact Or.inl eq.symm
  · apply Or.inr
    induction walk with
    | @step i j edge _ _ => exact Walk.step ⟨symm _ _ edge.1,Ne.symm edge.2⟩ rfl rfl
    | append _ _ left right => exact Walk.append right left

theorem join_step {n : Nat} {arc : Fin n → Fin n → Prop} {a b : Fin n} (edge : arc a b) (bit : Bool) :
    Joined arc (port a bit) (port b (!bit)) := by
  apply Or.inr
  apply Walk.step _ rfl rfl
  simp only [Lifted,vertex_port,parity_port]
  exact ⟨edge,by cases bit <;> decide⟩

def Separated {n : Nat} (arc : Fin n → Fin n → Prop) : Prop :=
  ∀ v,¬Path arc (port v false) (port v true)

theorem unique_phase {n : Nat} {arc : Fin n → Fin n → Prop} (symm : ∀ i j,arc i j → arc j i)
    (ok : Separated arc) (r v : Fin n) (a b : Bool)
    (left : Joined arc (port r false) (port v a)) (right : Joined arc (port r false) (port v b)) : a=b := by
  have impossible : ¬Joined arc (port v false) (port v true) := by
    intro h
    rcases h with same | path
    · have eq := congrArg parity same
      simp at eq
    · exact ok v path
  cases a <;> cases b
  · rfl
  · exact False.elim (impossible (joined_trans (joined_reverse symm left) right))
  · exact False.elim (impossible (joined_trans (joined_reverse symm right) left))
  · rfl

def Root {n : Nat} (arc : Fin n → Fin n → Prop) (v r : Fin n) : Prop :=
  ∃ b,Joined arc (port r false) (port v b)

theorem root_adjacent {n : Nat} {arc : Fin n → Fin n → Prop} (symm : ∀ i j,arc i j → arc j i)
    {a b : Fin n} (edge : arc a b) : Root arc a=Root arc b := by
  funext r
  apply propext
  exact ⟨fun ⟨v,found⟩ => ⟨!v,joined_trans found (join_step edge v)⟩,
    fun ⟨v,found⟩ => ⟨!v,joined_trans found (join_step (symm _ _ edge) v)⟩⟩

theorem root_exists {n : Nat} (arc : Fin n → Fin n → Prop) (v : Fin n) : ∃ r,Root arc v r :=
  ⟨v,false,Or.inl rfl⟩

theorem choose_congr {V : Type} {p q : V → Prop} (a : ∃ v,p v) (b : ∃ v,q v) (eq : p=q) :
    Classical.choose a=Classical.choose b := by
  subst q
  rfl

theorem separated_color {n : Nat} {arc : Fin n → Fin n → Prop} (symm : ∀ i j,arc i j → arc j i)
    (ok : Separated arc) : DeletionFan.Bipartite arc (fun _ => false) := by
  let root := fun v => Classical.choose (root_exists arc v)
  have good (v : Fin n) : Root arc v (root v) := Classical.choose_spec (root_exists arc v)
  let color := fun v => Classical.choose (good v)
  have has (v : Fin n) : Joined arc (port (root v) false) (port v (color v)) :=
    Classical.choose_spec (good v)
  refine ⟨color,?_⟩
  intro a b _ _ edge
  have sameRoot : root a=root b :=
    choose_congr (root_exists arc a) (root_exists arc b) (root_adjacent symm edge)
  have atB : Joined arc (port (root a) false) (port b (color b)) := sameRoot.symm ▸ has b
  have other : Joined arc (port (root a) false) (port b (!(color a))) :=
    joined_trans (has a) (join_step edge (color a))
  have eq := unique_phase symm ok _ _ _ _ other atB
  intro same
  rw [←same] at eq
  cases val : color a <;> simp [val] at eq

theorem color_separated {n : Nat} {arc : Fin n → Fin n → Prop}
    (bip : DeletionFan.Bipartite arc (fun _ => false)) : Separated arc := by
  obtain ⟨color,good⟩ := bip
  have invariant {a b : Fin (2*n)} (walk : Path arc a b) :
      (color (vertex a) != parity a)=(color (vertex b) != parity b) := by
    induction walk with
    | @step i j edge _ _ =>
      have different := good _ _ rfl rfl edge.1
      have other := edge.2
      cases hi : color (vertex i) <;> cases hj : color (vertex j) <;>
        cases pi : parity i <;> cases pj : parity j <;> simp_all
    | append _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro i path
  have same := invariant path
  simp only [vertex_port,parity_port] at same
  cases b : color i <;> simp [b] at same

theorem bipartite_iff {n : Nat} (arc : Fin n → Fin n → Prop) (symm : ∀ i j,arc i j → arc j i) :
    Separated arc ↔ DeletionFan.Bipartite arc (fun _ => false) :=
  ⟨separated_color symm,color_separated⟩

end NPFormal.DeletionParityWalk
