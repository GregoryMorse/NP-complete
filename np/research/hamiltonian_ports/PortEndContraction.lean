import PortEndpoints
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortEndContraction
open PortTraversal PortEndpoints

/-- In the original row, the final guard lies on the same oriented segment
as the right endpoint and its neighboring port. -/
theorem original_segment {V : Type} {arc : V → V → Prop} (t : Tour arc)
    {before after left right inner guard port : V} (ends : Ends arc before after left right inner guard)
    (into : ∀ u,arc u guard → u=port ∨ u=right)
    (out : ∀ u,arc guard u → u=port ∨ u=right) :
    (t.nextOf port=guard ∧ t.nextOf guard=right ∧ t.nextOf right=after) ∨
    (t.nextOf before=right ∧ t.nextOf right=guard ∧ t.nextOf guard=port) := by
  have localRule := PortTraversal.guard t guard port right into out
  rcases ordered_row t ends with forward|backward
  · refine Or.inl ⟨?_,forward.2.2.1,forward.2.2.2⟩
    rcases localRule with ⟨pred,_⟩|⟨pred,_⟩
    · exact (t.prev_iff_next port guard).mp pred
    · exact (t.distinct _ (forward.2.2.1.trans pred.symm)).elim
  · refine Or.inr ⟨backward.1,backward.2.1,?_⟩
    rcases localRule with ⟨_,succ⟩|⟨_,succ⟩
    · exact (t.no_two right ((congrArg t.nextOf backward.2.1).trans succ)).elim
    · exact succ

/-- A contracted endpoint still has one exterior and one interior neighbor
in every tour. Hence the deleted guard's insertion side is determined. -/
theorem compact_segment {V : Type} {arc : V → V → Prop} (t : Tour arc)
    {before after left right inner port : V} (ends : Ends arc before after left right inner port) :
    (t.nextOf port=right ∧ t.nextOf right=after) ∨
    (t.nextOf before=right ∧ t.nextOf right=port) := by
  rcases ordered_row t ends with forward|backward
  · exact Or.inl ⟨forward.2.2.1,forward.2.2.2⟩
  · exact Or.inr ⟨backward.1,backward.2.1⟩

theorem directed_savings (vertices arcs occupied : Nat) (room : occupied≤vertices) (links : 2*occupied≤arcs) :
    (vertices-occupied)+occupied=vertices ∧ (arcs-2*occupied)+2*occupied=arcs := by omega

theorem split_savings (vertices arcs occupied : Nat) (room : occupied≤vertices) (links : 2*occupied≤arcs) :
    3*(vertices-occupied)+3*occupied=3*vertices ∧
      (2*(vertices-occupied)+(arcs-2*occupied))+4*occupied=2*vertices+arcs := by omega

end NPFormal.PortEndContraction
