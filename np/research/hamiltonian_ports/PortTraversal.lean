import NPFormal.TraversalNeighbors
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortTraversal
open HamiltonianMatrix TraversalNeighbors

/-- A Hamiltonian cycle, viewed at its vertex labels. The local laws only
need its prescribed directed edges and the exclusion of proper two-cycles. -/
structure Tour {V : Type} (arc : V → V → Prop) where
  nextOf : V → V
  prevOf : V → V
  prev_next : ∀ v, prevOf (nextOf v)=v
  next_prev : ∀ v, nextOf (prevOf v)=v
  follows : ∀ v, arc v (nextOf v)
  no_two : ∀ v, nextOf (nextOf v)≠v

theorem Tour.incoming {V : Type} {arc : V → V → Prop} (t : Tour arc) (v : V) : arc (t.prevOf v) v := by
  have seen := t.follows (t.prevOf v)
  rwa [t.next_prev] at seen

theorem Tour.distinct {V : Type} {arc : V → V → Prop} (t : Tour arc) (v : V) : t.nextOf v≠t.prevOf v := by
  intro same
  exact t.no_two v ((congrArg t.nextOf same).trans (t.next_prev v))

theorem Tour.prev_iff_next {V : Type} {arc : V → V → Prop} (t : Tour arc) (x y : V) :
    t.prevOf y=x ↔ t.nextOf x=y :=
  ⟨fun h => (congrArg t.nextOf h).symm.trans (t.next_prev y),
   fun h => (congrArg t.prevOf h).symm.trans (t.prev_next x)⟩

def ofOrder {V : Type} {arc : V → V → Prop} {n : Nat} (large : 3≤n)
    (order : WitnessEquiv (Fin n) V) (follows : ∀ i,arc (order.encode i) (order.encode (next i))) : Tour arc where
  nextOf v := order.encode (next (order.decode v))
  prevOf v := order.encode (previous (order.decode v))
  prev_next v := by rw [order.decode_encode,previous_next (by omega),order.encode_decode]
  next_prev v := by rw [order.decode_encode,next_previous (by omega),order.encode_decode]
  follows v := by simpa only [order.encode_decode] using follows (order.decode v)
  no_two v := by
    rw [order.decode_encode]
    intro same
    have position := congrArg order.decode same
    rw [order.decode_encode] at position
    exact next_next_ne large _ position

def position {n : Nat} (p : PermutationMatrix.Permutation n) (v : Fin n) : {i // p.val i=v} := by
  exact
    let choice : {i // (p.val i==v)=true} :=
      PermutationMatrix.select (PermutationMatrix.vertices n) (fun i => p.val i==v)
        (by obtain ⟨i,h⟩ := p.property.2 v; exact ⟨i,by simp [h]⟩)
    ⟨choice.val,eq_of_beq choice.property⟩

def permutationOrder {n : Nat} (p : PermutationMatrix.Permutation n) : WitnessEquiv (Fin n) (Fin n) where
  encode := p.val
  decode v := (position p v).val
  decode_encode i := p.property.1 _ _ (position p (p.val i)).property
  encode_decode v := (position p v).property

def fromTraversal {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (p : PermutationMatrix.Permutation n) (valid : Traversal adjacent p.val) :
    Tour (fun u v => adjacent u v=true) := ofOrder large (permutationOrder p) valid

/-- A guard or row end must use both of its two permitted neighbors. The
incoming and outgoing edge sets may be asymmetric. -/
theorem guard {V : Type} {arc : V → V → Prop} (t : Tour arc) (v l r : V)
    (into : ∀ u,arc u v → u=l ∨ u=r) (out : ∀ u,arc v u → u=l ∨ u=r) :
    (t.prevOf v=l ∧ t.nextOf v=r) ∨ (t.prevOf v=r ∧ t.nextOf v=l) := by
  rcases into _ (t.incoming v) with before|before <;> rcases out _ (t.follows v) with after|after
  · exact (t.distinct v (after.trans before.symm)).elim
  · exact Or.inl ⟨before,after⟩
  · exact Or.inr ⟨before,after⟩
  · exact (t.distinct v (after.trans before.symm)).elim

def touching {V : Type} {arc : V → V → Prop} (t : Tour arc) (a b : V) : Prop :=
  t.nextOf a=b ∨ t.nextOf b=a

theorem guard_touches {V : Type} {arc : V → V → Prop} (t : Tour arc) (v l r : V)
    (into : ∀ u,arc u v → u=l ∨ u=r) (out : ∀ u,arc v u → u=l ∨ u=r) :
    touching t l v ∧ touching t v r := by
  rcases guard t v l r into out with ⟨left,right⟩|⟨right,left⟩
  · exact ⟨Or.inl ((t.prev_iff_next l v).mp left),Or.inl right⟩
  · exact ⟨Or.inr left,Or.inr ((t.prev_iff_next r v).mp right)⟩

/-- The two ports of a positive slot. For a negative slot, read this same
specification in the opposite row direction. -/
structure Slot {V : Type} (arc : V → V → Prop) (l a b r c : V) : Prop where
  aIn : ∀ u,arc u a → u=l ∨ u=b
  aOut : ∀ u,arc a u → u=l ∨ u=b ∨ u=c
  bIn : ∀ u,arc u b → u=a ∨ u=r ∨ u=c
  bOut : ∀ u,arc b u → u=a ∨ u=r
  leftNotB : l≠b
  rightNotA : r≠a
  clauseNotB : c≠b

/-- Guards force either a backward traversal or a forward traversal with
this slot's paired detour or direct bypass. No assumption is made on how
many other slots meet the same clause vertex. -/
theorem slot {V : Type} {arc : V → V → Prop} (t : Tour arc) {l a b r c : V}
    (s : Slot arc l a b r c) (left : touching t l a) (right : touching t b r) :
    (t.nextOf l=a ∧ t.nextOf b=r ∧
      (t.nextOf a=b ∨ (t.nextOf a=c ∧ t.nextOf c=b))) ∨
    (t.nextOf r=b ∧ t.nextOf b=a ∧ t.nextOf a=l) := by
  rcases left with enter|leave
  · have pred := (t.prev_iff_next l a).mpr enter
    have noLeft : t.nextOf a≠l := fun h => t.distinct a (h.trans pred.symm)
    obtain outgoing|outgoing|outgoing := s.aOut _ (t.follows a)
    · exact (noLeft outgoing).elim
    · have before := (t.prev_iff_next a b).mpr outgoing
      have after : t.nextOf b=r := by
        rcases right with after|reverse
        · exact after
        · exact (s.rightNotA (((t.prev_iff_next r b).mpr reverse).symm.trans before)).elim
      exact Or.inl ⟨enter,after,Or.inl outgoing⟩
    · have after : t.nextOf b=r := by
        rcases right with after|reverse
        · exact after
        · have previous := (t.prev_iff_next r b).mpr reverse
          rcases s.bOut _ (t.follows b) with toA|toR
          · exact (s.leftNotB (pred.symm.trans ((t.prev_iff_next b a).mpr toA))).elim
          · exact (t.distinct b (toR.trans previous.symm)).elim
      have previous : t.prevOf b=c := by
        rcases s.bIn _ (t.incoming b) with fromA|fromR|fromC
        · exact (s.clauseNotB (outgoing.symm.trans ((t.prev_iff_next a b).mp fromA))).elim
        · exact (t.distinct b (after.trans fromR.symm)).elim
        · exact fromC
      exact Or.inl ⟨enter,after,Or.inr ⟨outgoing,(t.prev_iff_next c b).mp previous⟩⟩
  · have before : t.prevOf a=b := by
      rcases s.aIn _ (t.incoming a) with fromL|fromB
      · exact (t.distinct a (leave.trans fromL.symm)).elim
      · exact fromB
    have toA := (t.prev_iff_next b a).mp before
    have fromR : t.nextOf r=b := by
      rcases right with toR|fromR
      · exact (s.rightNotA (toR.symm.trans toA)).elim
      · exact fromR
    exact Or.inr ⟨fromR,toA,leave⟩

theorem mandatory_slot {V : Type} {arc : V → V → Prop} (t : Tour arc) {l a b r c : V}
    (s : Slot arc l a b r c) (left : touching t l a) (right : touching t b r) (noBypass : ¬arc a b) :
    (t.nextOf l=a ∧ t.nextOf a=c ∧ t.nextOf c=b ∧ t.nextOf b=r) ∨
    (t.nextOf r=b ∧ t.nextOf b=a ∧ t.nextOf a=l) := by
  rcases slot t s left right with ⟨enter,leave,bypass|⟨toC,toB⟩⟩|reverse
  · exact (noBypass (bypass ▸ t.follows a)).elim
  · exact Or.inl ⟨enter,toC,toB,leave⟩
  · exact Or.inr reverse

end NPFormal.PortTraversal
