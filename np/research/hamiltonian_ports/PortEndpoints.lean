import PortTraversal
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortEndpoints
open PortTraversal

structure Ends {V : Type} (arc : V → V → Prop) (before after l r a b : V) : Prop where
  entrance : ∀ u,arc before u → u=l ∨ u=r
  departure : ∀ u,arc u after → u=l ∨ u=r
  leftIn : ∀ u,arc u l → u=before ∨ u=a
  leftOut : ∀ u,arc l u → u=after ∨ u=a
  rightIn : ∀ u,arc u r → u=before ∨ u=b
  rightOut : ∀ u,arc r u → u=after ∨ u=b
  apart : l≠r

theorem exit_inside {V : Type} {arc : V → V → Prop} (t : Tour arc) {u v anchor neighbor : V}
    (out : ∀ x,arc u x → x=anchor ∨ x=neighbor) (used : t.prevOf anchor=v) (other : u≠v) :
    t.nextOf u=neighbor := by
  rcases out _ (t.follows u) with goes|inside
  · exact (other (((t.prev_iff_next u anchor).mpr goes).symm.trans used)).elim
  · exact inside

theorem entry_inside {V : Type} {arc : V → V → Prop} (t : Tour arc) {u v anchor neighbor : V}
    (into : ∀ x,arc x u → x=anchor ∨ x=neighbor) (used : t.nextOf anchor=v) (other : u≠v) :
    t.prevOf u=neighbor := by
  rcases into _ (t.incoming u) with comes|inside
  · exact (other (((t.prev_iff_next anchor u).mp comes).symm.trans used)).elim
  · exact inside

theorem ordered_row {V : Type} {arc : V → V → Prop} (t : Tour arc) {before after l r a b : V}
    (ends : Ends arc before after l r a b) :
    (t.nextOf before=l ∧ t.nextOf l=a ∧ t.nextOf b=r ∧ t.nextOf r=after) ∨
    (t.nextOf before=r ∧ t.nextOf r=b ∧ t.nextOf a=l ∧ t.nextOf l=after) := by
  rcases ends.entrance _ (t.follows before) with inL|inR <;>
    rcases ends.departure _ (t.incoming after) with outL|outR
  · have fromB := entry_inside t ends.rightIn inL ends.apart.symm
    have toB := exit_inside t ends.rightOut outL ends.apart.symm
    exact (t.distinct r (toB.trans fromB.symm)).elim
  · exact Or.inl ⟨inL,exit_inside t ends.leftOut outR ends.apart,
      (t.prev_iff_next b r).mp (entry_inside t ends.rightIn inL ends.apart.symm),
      (t.prev_iff_next r after).mp outR⟩
  · exact Or.inr ⟨inR,exit_inside t ends.rightOut outL ends.apart.symm,
      (t.prev_iff_next a l).mp (entry_inside t ends.leftIn inR ends.apart),
      (t.prev_iff_next l after).mp outL⟩
  · have fromA := entry_inside t ends.leftIn inR ends.apart
    have toA := exit_inside t ends.leftOut outR ends.apart
    exact (t.distinct l (toA.trans fromA.symm)).elim

end NPFormal.PortEndpoints
