import DeletionPortInventory
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortSwitches
open TightCoverBudget DeletionPorts DeletionPortInventory
open DeletionFan (Fan edge)

/-- A marked component has one connector in each direction. Each of its
    two vertices is incident to that edge alone. -/
structure Islands {n : Nat} (p : Fan n) where
  marked : Fin p.edges.length → Bool
  thin : ∀ i,marked i=true → p.width i=1
  separate : ∀ a b : Direction p,marked a.1=true → origin p a=origin p b → a=b

def opposite {n : Nat} {p : Fan n} (s : Direction p) : Direction p := (s.1,!s.2)

theorem opposite_origin {n : Nat} (p : Fan n) (s : Direction p) :
    origin p (opposite s)=destination p s := by
  obtain ⟨i,side⟩ := s
  cases side <;> rfl

theorem oriented_edge_injective {n : Nat} (p : Fan n) (distinct : p.edges.Nodup)
    (sorted : ∀ i,(edge p i).1.val<(edge p i).2.val) (a b : Direction p)
    (sameStart : origin p a=origin p b) (sameEnd : destination p a=destination p b) : a=b := by
  obtain ⟨i,side⟩ := a
  obtain ⟨j,rev⟩ := b
  have indexed (equal : edge p i=edge p j) : i=j :=
    Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)
  cases side <;> cases rev
  · exact Prod.ext (indexed (Prod.ext sameStart sameEnd)) rfl
  · have first : (edge p i).1.val=(edge p j).2.val := congrArg Fin.val sameStart
    have last : (edge p i).2.val=(edge p j).1.val := congrArg Fin.val sameEnd
    have left := sorted i
    have right := sorted j
    omega
  · have first : (edge p i).2.val=(edge p j).1.val := congrArg Fin.val sameStart
    have last : (edge p i).1.val=(edge p j).2.val := congrArg Fin.val sameEnd
    have left := sorted i
    have right := sorted j
    omega
  · exact Prod.ext (indexed (Prod.ext sameEnd sameStart)) rfl

def locate {n : Nat} {p : Fan n} (b : Islands p) (v : Fin n) : Option (Direction p) :=
  (directions p).find? (fun d => b.marked d.1 && decide (origin p d=v))

theorem locate_facts {n : Nat} {p : Fan n} (b : Islands p) (v : Fin n) (d : Direction p)
    (h : locate b v=some d) : b.marked d.1=true ∧ origin p d=v := by
  have found := List.find?_some h
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using found

theorem locate_origin {n : Nat} {p : Fan n} (b : Islands p) (d : Direction p) (marked : b.marked d.1=true) :
    locate b (origin p d)=some d := by
  cases outcome : locate b (origin p d) with
  | none =>
    have absent := List.find?_eq_none.mp outcome d (direction_member p d)
    simp [marked] at absent
  | some found =>
    have atOrigin := (locate_facts b _ found outcome).2
    exact congrArg some (b.separate d found marked atOrigin.symm).symm

theorem unmarked_origin {n : Nat} {p : Fan n} (b : Islands p) (d : Direction p) (absent : b.marked d.1=false) :
    locate b (origin p d)=none := by
  cases outcome : locate b (origin p d) with
  | none => rfl
  | some found =>
    obtain ⟨marked,same⟩ := locate_facts b _ found outcome
    have equal := b.separate found d marked same
    rw [equal,absent] at marked
    contradiction

theorem detour_unmarked {n : Nat} {p : Fan n} (b : Islands p) (d : Detour p) : b.marked d.1.1=false := by
  apply Bool.eq_false_iff.mpr
  intro marked
  have fit := d.2.isLt
  have unit := b.thin d.1.1 marked
  omega

/-- On a tagged isolated component, move an internal cut to the outgoing
    connector for the same endpoint. The exchange is its own inverse. -/
def exchange {n : Nat} {p : Fan n} (b : Islands p) (tags : Fin p.edges.length → Bool) : Arc p → Arc p
  | .internal v =>
    match locate b v with
    | none => .internal v
    | some d => if tags d.1 then .direct d else .internal v
  | .direct d => if b.marked d.1 && tags d.1 then .internal (origin p d) else .direct d
  | .first d => .first d
  | .last d => .last d

theorem exchange_twice {n : Nat} {p : Fan n} (b : Islands p) (tags : Fin p.edges.length → Bool) (a : Arc p) :
    exchange b tags (exchange b tags a)=a := by
  cases a with
  | internal v =>
    cases h : locate b v with
    | none => simp [exchange,h]
    | some d =>
      obtain ⟨marked,originAt⟩ := locate_facts b v d h
      cases flip : tags d.1 <;> simp [exchange,h,marked,flip,originAt]
  | direct d =>
    cases marked : b.marked d.1 <;> cases flip : tags d.1 <;>
      simp [exchange,marked,flip,locate_origin b d]
  | first _ => rfl
  | last _ => rfl

theorem directions_nodup {n : Nat} (p : Fan n) : (directions p).Nodup := by
  unfold directions List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    simp
  · apply (List.nodup_finRange _).imp
    intro i j distinct a one c two same
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one two
    have first : a.1=i := by rcases one with rfl | rfl <;> rfl
    have last : c.1=j := by rcases two with rfl | rfl <;> rfl
    exact distinct (first.symm.trans ((congrArg Prod.fst same).trans last))

def connectorSide {n : Nat} {p : Fan n} : Arc p → Option (Direction p)
  | .internal _ => none
  | .direct side => some side
  | .first path | .last path => some path.1

theorem connector_side {n : Nat} (p : Fan n) (side : Direction p) (a : Arc p)
    (mem : a∈connectors p side) : connectorSide a=some side := by
  rcases List.mem_cons.mp mem with rfl | detours
  · rfl
  · obtain ⟨_,_,position⟩ := List.mem_flatMap.mp detours
    simp only [List.mem_cons,List.not_mem_nil,or_false] at position
    rcases position with rfl | rfl <;> rfl

theorem connectors_nodup {n : Nat} (p : Fan n) (side : Direction p) : (connectors p side).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro same
    obtain ⟨_,_,slot⟩ := List.mem_flatMap.mp same
    simp at slot
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      simp
    · apply (List.nodup_finRange _).imp
      intro i j distinct a left b right same
      have index (i : Fin (p.width side.1-1)) (c : Arc p)
          (slot : c∈[.first ⟨side,i⟩,.last ⟨side,i⟩]) : detourIndex c=some i.val := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at slot
        rcases slot with rfl | rfl <;> rfl
      rw [same] at left
      have equal : some i.val=some j.val := (index i b left).symm.trans (index j b right)
      exact distinct (Fin.ext (Option.some.inj equal))

theorem arcs_list_once {n : Nat} (p : Fan n) : (emittedArcs p).Nodup := by
  have clean : (auxiliary p).Nodup := by
    unfold auxiliary List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro side _
      exact connectors_nodup p side
    · apply (directions_nodup p).imp
      intro a b different x left y right same
      have eq : some a=some b := (connector_side p a x left).symm.trans
        (same.symm ▸ connector_side p b y right)
      exact different (Option.some.inj eq)
  rw [emittedArcs,List.nodup_append]
  refine ⟨(List.nodup_finRange _).map _ (fun _ _ ne eq => ne (Arc.internal.inj eq)),clean,?_⟩
  intro x first y second same
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
  obtain ⟨side,_,member⟩ := List.mem_flatMap.mp second
  have eq := connector_side p side y member
  rw [← same] at eq
  cases eq

theorem arc_listed {n : Nat} (p : Fan n) (a : Arc p) : a∈emittedArcs p := by
  rw [emittedArcs,List.mem_append]
  cases a with
  | internal v => exact Or.inl (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩)
  | direct d => exact Or.inr (direct_member p d)
  | first d => exact Or.inr (detour_members p d).1
  | last d => exact Or.inr (detour_members p d).2

def cutCount {n : Nat} (p : Fan n) (w : Arc p → Bool) : Nat := ((emittedArcs p).filter w).length

theorem cut_count {n : Nat} (p : Fan n) (w : Arc p → Bool) :
    cutCount p w=selectedCount (coreMask w)+(deletedAux p w).length := by
  simp only [cutCount,emittedArcs,List.filter_append,List.filter_map,List.length_append,List.length_map,
    Function.comp_def,selectedCount,coreMask,deletedAux] <;> rfl

theorem exchange_count {n : Nat} {p : Fan n} (b : Islands p) (tags : Fin p.edges.length → Bool)
    (w : Arc p → Bool) : cutCount p (w ∘ exchange b tags)=cutCount p w := by
  have bound (mask : Arc p → Bool) : cutCount p (mask ∘ exchange b tags)≤cutCount p mask := by
    let selected := (emittedArcs p).filter (mask ∘ exchange b tags)
    let paid := selected.map (exchange b tags)
    have once : paid.Nodup := ((arcs_list_once p).filter _).map _ (fun a c ne eq => ne (by
      have same := congrArg (exchange b tags) eq
      simpa only [exchange_twice] using same))
    have subset : paid ⊆ (emittedArcs p).filter mask := by
      intro a member
      obtain ⟨c,incoming,rfl⟩ := List.mem_map.mp member
      exact List.mem_filter.mpr ⟨arc_listed p _,(List.mem_filter.mp incoming).2⟩
    have cost := once.length_le_of_subset subset
    simpa only [paid,selected,List.length_map,cutCount] using cost
  have inverse : (w ∘ exchange b tags) ∘ exchange b tags=w := by
    funext a
    change w (exchange b tags (exchange b tags a))=w a
    rw [exchange_twice]
  have reverse := bound (w ∘ exchange b tags)
  rw [inverse] at reverse
  exact Nat.le_antisymm (bound w) reverse

end NPFormal.DeletionPortSwitches
