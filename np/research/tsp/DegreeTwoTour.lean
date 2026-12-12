import DegreeTwoWalk
import WalkComponents
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DegreeTwoTour
open DegreeTwoWalk (Graph Simple visit first_return)
open PermutationMatrix HamiltonianMatrix TraversalNeighbors
open WalkComponents (Connected)

def word {n : Nat} (g : Graph n) (root : Fin n) (k : Nat) (i : Fin k) : Fin n :=
  visit g root i.val

theorem around {n : Nat} (g : Graph n) (root : Fin n) {k : Nat} (closes : visit g root k=root)
    (i : Fin k) : g.adjacent (word g root k i) (word g root k (next i))=true := by
  have linear := DegreeTwoWalk.step g root i.val
  change g.adjacent (visit g root i.val) (visit g root ((i.val+1)%k))=true
  by_cases before : i.val+1<k
  · rw [Nat.mod_eq_of_lt before]
    exact linear
  · have ends : i.val+1=k := by have := i.isLt; omega
    rw [ends,closes] at linear
    simpa only [ends,Nat.mod_self,DegreeTwoWalk.at_zero] using linear

theorem neighbor_in_word {n : Nat} (g : Graph n) (root : Fin n) {k : Nat} (large : 3≤k)
    (simple : Simple g root k) (closes : visit g root k=root) (i : Fin k) (v : Fin n)
    (edge : g.adjacent (word g root k i) v=true) : ∃ j,word g root k j=v := by
  have back := around g root closes (previous i)
  rw [next_previous (by omega),g.symmetric] at back
  have two : word g root k (next i)≠word g root k (previous i) := by
    intro same
    apply next_ne_previous large i
    exact Fin.ext (simple _ _ (next i).isLt (previous i).isLt same)
  rcases DegreeTwoWalk.two_neighbors g (around g root closes i) back two v edge with h | h
  · exact ⟨next i,h.symm⟩
  · exact ⟨previous i,h.symm⟩

theorem contains_connected {n : Nat} (g : Graph n) (root : Fin n) {k : Nat} (large : 3≤k)
    (simple : Simple g root k) (closes : visit g root k=root) {u v : Fin n}
    (path : Connected g.adjacent u v) : (∃ i,word g root k i=u) → (∃ j,word g root k j=v) := by
  induction path with
  | self _ => exact id
  | edge edge =>
    rintro ⟨i,rfl⟩
    exact neighbor_in_word g root large simple closes i _ edge
  | join _ _ hd tl => exact fun member => tl (hd member)

theorem closed_spanning {n : Nat} (g : Graph n) (root : Fin n) (connected : ∀ v,Connected g.adjacent root v)
    {k : Nat} (large : 3≤k) (simple : Simple g root k) (closes : visit g root k=root) :
    ∀ v,∃ i : Fin k,word g root k i=v := by
  intro v
  exact contains_connected g root large simple closes (connected v) ⟨⟨0,by omega⟩,rfl⟩

theorem span_size {n k : Nat} (order : Fin k → Fin n) (onto : ∀ v,∃ i,order i=v) : n≤k := by
  let preimage := fun v => select (vertices k) (fun i => order i==v)
    ((onto v).imp fun _ h => beq_iff_eq.mpr h)
  exact FiniteGraphCounts.retained_vertices (fun v => (preimage v).val) (fun a b same =>
    (beq_iff_eq.mp (preimage a).property).symm.trans
      ((congrArg order same).trans (beq_iff_eq.mp (preimage b).property)))

theorem spans {n : Nat} (g : Graph n) (root : Fin n) (connected : ∀ v,Connected g.adjacent root v) :
    Bijection n (word g root n) ∧ visit g root n=root := by
  obtain ⟨k,large,le,simple,closes⟩ := first_return g root
  have onto := closed_spanning g root connected large simple closes
  have ge := span_size (word g root k) onto
  have eq : k=n := by omega
  subst k
  exact ⟨⟨fun a b same => Fin.ext (simple _ _ a.isLt b.isLt same),onto⟩,closes⟩

def decode {n : Nat} (g : Graph n) (root : Fin n) (connected : ∀ v,Connected g.adjacent root v) : Permutation n :=
  ⟨word g root n,(spans g root connected).1⟩

theorem decode_traverses {n : Nat} (g : Graph n) (root : Fin n) (connected : ∀ v,Connected g.adjacent root v) :
    Traversal g.adjacent (decode g root connected).val :=
  around g root (spans g root connected).2

theorem rooted {n : Nat} (large : 3≤n) (g : Graph n)
    (connected : ∀ v,Connected g.adjacent (zero n (by omega)) v) :
    Rooted (by omega) (decode g (zero n (by omega)) connected).val := rfl

theorem oriented {n : Nat} (large : 3≤n) (g : Graph n) (root : Fin n)
    (connected : ∀ v,Connected g.adjacent root v) :
    Oriented (by omega) (decode g root connected).val := by
  let p := decode g root connected
  let i := last n (by omega)
  have edge := decode_traverses g root connected i
  have zeroIndex : next i=zero n (by omega) :=
    Fin.ext (by change (n-1+1)%n=0; rw [show n-1+1=n by omega,Nat.mod_self])
  rw [zeroIndex,g.symmetric] at edge
  have different : DegreeTwoWalk.first g root≠p.val i := by
    intro same
    have eq := p.property.1 (first n (by omega)) i same
    have values := congrArg Fin.val eq
    change 1=n-1 at values
    omega
  exact DegreeTwoWalk.first_min g root _ edge different

theorem decode_edges {n : Nat} (large : 3≤n) (g : Graph n) (root : Fin n)
    (connected : ∀ v,Connected g.adjacent root v) :
    SortedTourMask.adjacent (decode g root connected)=g.adjacent := by
  let p := decode g root connected
  have around := decode_traverses g root connected
  funext u v
  obtain ⟨i,atU⟩ := p.property.2 u
  subst u
  apply Bool.eq_iff_iff.mpr
  rw [SortedTourMask.neighbors large]
  have back := traversal_previous (by omega) g.adjacent g.symmetric p around i
  have distinct : p.val (next i)≠p.val (previous i) := fun h =>
    next_ne_previous large i (p.property.1 _ _ h)
  exact ⟨fun h => h.elim (fun f => f.symm ▸ around i) (fun b => b.symm ▸ back),
    fun h => DegreeTwoWalk.two_neighbors g (around i) back distinct v h⟩

end NPFormal.DegreeTwoTour
