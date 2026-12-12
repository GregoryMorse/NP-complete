import Std
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

namespace MatchingChoices

abbrev Slots := List (Fin 3)
abbrev Word := Fin 3 × Fin 3 × Fin 3

def perm (p : Word) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

instance (p : Word) : Decidable (perm p) := by unfold perm; infer_instance

def fits (x y z : Slots) (p : Word) : Prop :=
  perm p ∧ p.1 ∈ x ∧ p.2.1 ∈ y ∧ p.2.2 ∈ z

instance (x y z : Slots) (p : Word) : Decidable (fits x y z p) := by unfold fits; infer_instance

def live (x y z : Slots) := ∃ p, fits x y z p
def multiple (x y z : Slots) := ∃ p q, fits x y z p ∧ fits x y z q ∧ p ≠ q

theorem single {x : Slots} (len : x.length ≤ 1) {u v : Fin 3} (a : u ∈ x) (b : v ∈ x) :
    u = v := by
  match x with
  | [] => simp at a
  | [i] => simp at a b; exact a.trans b.symm
  | _::_::_ => simp at len

theorem positive {x y z : Slots} (h : live x y z) :
    0 < x.length ∧ 0 < y.length ∧ 0 < z.length := by
  obtain ⟨_,_,a,b,c⟩ := h
  exact ⟨List.length_pos_of_mem a,List.length_pos_of_mem b,List.length_pos_of_mem c⟩

/-- All six local truth ports may have arbitrary allowed coordinate lists.
Only four of the eight truth patterns are needed for the decision bound. -/
theorem minimum (x y z a b c : Slots) (reject : ¬ live x y z)
    (u : live a y z) (v : live x b z) (w : live x y c) :
    7 ≤ x.length + y.length + z.length + a.length + b.length + c.length := by
  have h1 := positive u
  have h2 := positive v
  have h3 := positive w
  apply Classical.byContradiction
  intro small
  obtain ⟨p,hp,_,py,pz⟩ := u
  obtain ⟨q,hq,qx,_,qz⟩ := v
  obtain ⟨r,hr,rx,ry,_⟩ := w
  have one := single (x:=x) (by omega) qx rx
  have two := single (x:=y) (by omega) py ry
  have three := single (x:=z) (by omega) pz qz
  apply reject
  refine ⟨(q.1,p.2.1,p.2.2),⟨?_,?_,hp.2.2⟩,qx,py,pz⟩
  · exact one.symm ▸ two.symm ▸ hr.1
  · exact three.symm ▸ hq.2.1

theorem diff {x : Slots} {a b : Fin 3} (ne : a ≠ b) (ha : a ∈ x) (hb : b ∈ x) :
    2 ≤ x.length := by
  by_cases low : x.length ≤ 1
  · exact False.elim (ne (single low ha hb))
  · omega

/-- Two permutations that agree in any two positions agree everywhere. -/
theorem distance : ∀ i j k l m n : Fin 3, perm (i,j,k) → perm (l,m,n) →
    (i,j,k) ≠ (l,m,n) → (i≠l ∧ j≠m) ∨ (i≠l ∧ k≠n) ∨ (j≠m ∧ k≠n) := by
  decide +kernel

theorem two_ports {x y z : Slots} (h : multiple x y z) :
    1 ≤ x.length ∧ 1 ≤ y.length ∧ 1 ≤ z.length ∧
    ((2 ≤ x.length ∧ 2 ≤ y.length) ∨ (2 ≤ x.length ∧ 2 ≤ z.length) ∨
     (2 ≤ y.length ∧ 2 ≤ z.length)) := by
  obtain ⟨p,q,hp,hq,ne⟩ := h
  obtain ⟨a,b,c⟩ := positive (show live x y z from ⟨p,hp⟩)
  obtain ⟨ok,i,j,k⟩ := hp
  obtain ⟨valid,l,m,n⟩ := hq
  refine ⟨a,b,c,?_⟩
  rcases distance _ _ _ _ _ _ ok valid ne with h | h | h
  · exact Or.inl ⟨diff h.1 i l,diff h.2 j m⟩
  · exact Or.inr (Or.inl ⟨diff h.1 i l,diff h.2 k n⟩)
  · exact Or.inr (Or.inr ⟨diff h.1 j m,diff h.2 k n⟩)

theorem strict_minimum (x y z a b c : Slots)
    (u : multiple a y z) (v : multiple x b z) (w : multiple x y c) :
    9 ≤ x.length + y.length + z.length + a.length + b.length + c.length := by
  have := two_ports u
  have left := two_ports v
  have right := two_ports w
  omega

def words : List Word := [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

theorem complete : words.Nodup ∧ ∀ x y z : Fin 3, (x,y,z) ∈ words ↔ perm (x,y,z) := by
  decide +kernel

def outcomes (x y z : Slots) := words.filter fun p => decide (fits x y z p)

def exactTable (s i j k : Bool) :=
  outcomes (if i then [0] else if s then [1,2] else [1])
           (if j then [0] else [1,2])
           (if k then [0] else if s then [1,2] else [2])

theorem achieved : ∀ s i j k : Bool, (exactTable s i j k).length =
    if i.toNat+j.toNat+k.toNat = 1 then 1+s.toNat else 0 := by
  decide +kernel

end MatchingChoices
