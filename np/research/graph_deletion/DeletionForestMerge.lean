import DeletionDirectedInit
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionForestMerge
open DeletionBidirectedView (Walk)

def Connected {V : Type} (edge : V → V → Prop) (a b : V) : Prop :=
  a=b ∨ Walk edge (fun _ => false) a b

theorem connection {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) : Equivalence (Connected edge) := by
  constructor
  · intro a
    exact Or.inl rfl
  · intro a b h
    rcases h with same | path
    · exact Or.inl same.symm
    · apply Or.inr
      induction path with
      | step e _ _ => exact Walk.step (undirected _ _ e) rfl rfl
      | append _ _ ab bc => exact Walk.append bc ab
  · intro a b c left right
    rcases left with rfl | left
    · exact right
    · rcases right with rfl | right
      · exact Or.inr left
      · exact Or.inr (Walk.append left right)

def Merge {V : Type} (r : V → V → Prop) (u v a b : V) : Prop :=
  r a b ∨ (r a u ∧ r v b) ∨ (r a v ∧ r u b)

theorem merge_equivalence {V : Type} {r : V → V → Prop} (old : Equivalence r) (u v : V) :
    Equivalence (Merge r u v) := by
  constructor
  · intro a
    exact Or.inl (old.refl a)
  · intro a b h
    rcases h with ab | ⟨au,vb⟩ | ⟨av,ub⟩
    · exact Or.inl (old.symm ab)
    · exact Or.inr (Or.inr ⟨old.symm vb,old.symm au⟩)
    · exact Or.inr (Or.inl ⟨old.symm ub,old.symm av⟩)
  · intro a b c ab bc
    rcases ab with ab | ⟨au,vb⟩ | ⟨av,ub⟩
    · rcases bc with bc | ⟨bu,vc⟩ | ⟨bv,uc⟩
      · exact Or.inl (old.trans ab bc)
      · exact Or.inr (Or.inl ⟨old.trans ab bu,vc⟩)
      · exact Or.inr (Or.inr ⟨old.trans ab bv,uc⟩)
    · rcases bc with bc | ⟨_,vc⟩ | ⟨_,uc⟩
      · exact Or.inr (Or.inl ⟨au,old.trans vb bc⟩)
      · exact Or.inr (Or.inl ⟨au,vc⟩)
      · exact Or.inl (old.trans au uc)
    · rcases bc with bc | ⟨_,vc⟩ | ⟨_,uc⟩
      · exact Or.inr (Or.inr ⟨av,old.trans ub bc⟩)
      · exact Or.inl (old.trans av vc)
      · exact Or.inr (Or.inr ⟨av,uc⟩)

def Insert {V : Type} (edge : V → V → Prop) (u v a b : V) : Prop :=
  edge a b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u)

theorem insert_undirected {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) (u v a b : V) :
    Insert edge u v a b → Insert edge u v b a := by
  rintro (before | ⟨au,bv⟩ | ⟨av,bu⟩)
  · exact Or.inl (undirected a b before)
  · exact Or.inr (Or.inr ⟨bv,au⟩)
  · exact Or.inr (Or.inl ⟨bu,av⟩)

theorem insert_connection {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) (u v a b : V) :
    Connected (Insert edge u v) a b ↔ Merge (Connected edge) u v a b := by
  let old := connection undirected
  let next := connection (insert_undirected undirected u v)
  let merged := merge_equivalence old u v
  constructor
  · intro h
    rcases h with same | path
    · exact Or.inl (Or.inl same)
    · induction path with
      | step e _ _ =>
        rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl (Or.inr (Walk.step e rfl rfl))
        · exact Or.inr (Or.inl ⟨old.refl _,old.refl _⟩)
        · exact Or.inr (Or.inr ⟨old.refl _,old.refl _⟩)
      | append _ _ ab bc => exact merged.trans ab bc
  · have embed {a b : V} (h : Connected edge a b) : Connected (Insert edge u v) a b := by
      rcases h with same | path
      · exact Or.inl same
      · exact Or.inr (DeletionDirectedInit.walk_map (fun _ _ e _ _ => ⟨Or.inl e,rfl,rfl⟩) path)
    have crossing : Connected (Insert edge u v) u v :=
      Or.inr (Walk.step (Or.inr (Or.inl ⟨rfl,rfl⟩)) rfl rfl)
    rintro (before | ⟨au,vb⟩ | ⟨av,ub⟩)
    · exact embed before
    · exact next.trans (embed au) (next.trans crossing (embed vb))
    · exact next.trans (embed av) (next.trans (next.symm crossing) (embed ub))

def insertIf {V : Type} (edge : V → V → Prop) (active : Bool) (u v : V) : V → V → Prop :=
  if active then Insert edge u v else edge

def update {V : Type} (r : V → V → Bool) (active : Bool) (u v a b : V) : Bool :=
  r a b || (active && ((r a u && r v b) || (r a v && r u b)))

theorem update_truth {V : Type} {edge : V → V → Prop} {r : V → V → Bool}
    (undirected : ∀ a b,edge a b → edge b a)
    (meaning : ∀ a b,r a b=true ↔ Connected edge a b) (active : Bool) (u v a b : V) :
    update r active u v a b=true ↔ Connected (insertIf edge active u v) a b := by
  cases active
  · simpa only [update,insertIf,Bool.false_eq_true,ite_false,Bool.false_and,Bool.or_false] using meaning a b
  · rw [show insertIf edge true u v=Insert edge u v from rfl,insert_connection undirected]
    simp only [update,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,meaning,Merge]

theorem insert_if_undirected {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) (active : Bool) (u v a b : V) :
    insertIf edge active u v a b → insertIf edge active u v b a := by
  cases active
  · exact undirected a b
  · exact insert_undirected undirected u v a b

/-- If a new edge creates a route around an old edge, the old edge
    gives a route between the new endpoints through the previous graph. -/
theorem merge_detects {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) {u v a b : V}
    (oldEdge : Connected edge a b) {r : V → V → Prop} (sub : ∀ a b,r a b → Connected edge a b)
    (route : Merge r u v a b) (noOldRoute : ¬r a b) : Connected edge u v := by
  let old := connection undirected
  rcases route with before | ⟨au,vb⟩ | ⟨av,ub⟩
  · exact False.elim (noOldRoute before)
  · exact old.trans (old.symm (sub _ _ au)) (old.trans oldEdge (old.symm (sub _ _ vb)))
  · exact old.trans (sub _ _ ub) (old.trans (old.symm oldEdge) (sub _ _ av))

end NPFormal.DeletionForestMerge
