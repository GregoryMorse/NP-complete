import WalkComponents
import NPFormal.HamiltonianBounds
import NPFormal.CanonicalColumns
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkForestCount
open WalkComponents WalkRejection

def members {n : Nat} (labels : Fin n → Fin n) (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun a => labels a == r)

def roots {n : Nat} (labels : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun a => labels a == a)

def children {n : Nat} (labels : Fin n → Fin n) (r : Fin n) : List (Fin n) :=
  (members labels r).filter (fun a => a != r)

theorem mem_members {n : Nat} (labels : Fin n → Fin n) (r a : Fin n) :
    a∈members labels r ↔ labels a=r := by simp [members]

theorem mem_roots {n : Nat} (labels : Fin n → Fin n) (r : Fin n) :
    r∈roots labels ↔ labels r=r := by simp [roots]

theorem mem_children {n : Nat} (labels : Fin n → Fin n) (r a : Fin n) :
    a∈children labels r ↔ labels a=r ∧ a≠r := by simp [children,mem_members]

theorem children_count {n : Nat} (labels : Fin n → Fin n) (r : Fin n) (root : labels r=r) :
    (children labels r).length=(members labels r).length-1 := by
  have listed := (mem_members labels r r).mpr root
  let retained := (members labels r).filter (fun a => a==r)
  have distinct : retained.Nodup :=
    ((List.nodup_finRange n).filter (fun a => labels a==r)).filter (fun a => a==r)
  have included : retained ⊆ [r] := by
    intro a found
    exact List.mem_singleton.mpr (eq_of_beq (List.mem_filter.mp found).2)
  have there : r∈retained := List.mem_filter.mpr ⟨listed,by simp⟩
  have one : ((members labels r).filter (fun a => a==r)).length=1 := by
    have upper := distinct.length_le_of_subset included
    have lower := List.length_pos_of_mem there
    change 0<retained.length at lower
    change retained.length≤1 at upper
    change retained.length=1
    omega
  have sizes := CanonicalColumns.filter_partition_length (fun a : Fin n => a==r) (members labels r)
  rw [one] at sizes
  change 1 + (children labels r).length = (members labels r).length at sizes
  omega

def parentArcs {n : Nat} (labels parent : Fin n → Fin n) (r : Fin n) : List (Fin n × Fin n) :=
  (children labels r).map (fun v => (v,parent v)) ++ (children labels r).map (fun v => (parent v,v))

theorem mem_parent_arcs {n : Nat} (labels parent : Fin n → Fin n) (r a b : Fin n) :
    (a,b)∈parentArcs labels parent r ↔
      (a∈children labels r ∧ parent a=b) ∨ (b∈children labels r ∧ parent b=a) := by
  simp only [parentArcs,List.mem_append,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro (⟨v,m,rfl,rfl⟩ | ⟨v,m,rfl,rfl⟩)
    · exact Or.inl ⟨m,rfl⟩
    · exact Or.inr ⟨m,rfl⟩
  · rintro (⟨m,rfl⟩ | ⟨m,rfl⟩)
    · exact Or.inl ⟨a,m,rfl,rfl⟩
    · exact Or.inr ⟨b,m,rfl,rfl⟩

theorem parent_arcs_nodup {n : Nat} (labels parent : Fin n → Fin n) (depth : Fin n → Nat) (r : Fin n)
    (decreasing : ∀ a∈children labels r,depth (parent a)<depth a) : (parentArcs labels parent r).Nodup := by
  have one : (children labels r).Nodup :=
    ((List.nodup_finRange n).filter (fun a => labels a==r)).filter (fun a => a != r)
  apply List.nodup_append.mpr
  refine ⟨one.map _ (fun _ _ ne eq => ne (congrArg Prod.fst eq)),
          one.map _ (fun _ _ ne eq => ne (congrArg Prod.snd eq)),?_⟩
  intro a forward b backward same
  obtain ⟨v,left,rfl⟩ := List.mem_map.mp forward
  obtain ⟨w,right,rfl⟩ := List.mem_map.mp backward
  have x := decreasing v left
  have y := decreasing w right
  have pv := congrArg Prod.snd same
  have pw := congrArg Prod.fst same
  change parent v=w at pv
  change v=parent w at pw
  rw [pv] at x
  rw [← pw] at y
  omega

theorem parent_arcs_count {n : Nat} (labels parent : Fin n → Fin n) (r : Fin n) (root : labels r=r) :
    (parentArcs labels parent r).length=2*((members labels r).length-1) := by
  simp [parentArcs,children_count labels r root,Nat.two_mul]

def internalArcs {n : Nat} (adj : Adj n) (labels : Fin n → Fin n) (r : Fin n) : List (Fin n × Fin n) :=
  (HamiltonianBounds.arcs adj).filter (fun e => labels e.1 == r)

theorem mem_internal {n : Nat} (adj : Adj n) (labels : Fin n → Fin n) (r a b : Fin n) :
    (a,b)∈internalArcs adj labels r ↔ (a≠b ∧ adj a b=true) ∧ labels a=r := by
  simp [internalArcs,HamiltonianBounds.arcs]

theorem covers_from_size {A : Type} (small large : List A) (unique : small.Nodup) (included : small⊆large)
    (size : small.length=large.length) : large⊆small := by
  classical
  intro a there
  by_cases found : a∈small
  · exact found
  exfalso
  have oneMore := (List.nodup_cons.mpr ⟨found,unique⟩).length_le_of_subset (l₂:=large) (by
    intro x seen
    rcases List.mem_cons.mp seen with rfl | old
    · exact there
    · exact included old)
  simp only [List.length_cons,size] at oneMore
  omega

theorem exact_at_root {n : Nat} (adj : Adj n) (labels parent : Fin n → Fin n) (depth : Fin n → Nat)
    (symm : ∀ a b,adj a b=adj b a) (r : Fin n) (root : labels r=r)
    (chosen : ∀ a∈children labels r,labels (parent a)=r ∧ adj (parent a) a=true ∧ depth (parent a)<depth a)
    (tight : (internalArcs adj labels r).length=2*((members labels r).length-1)) :
    (internalArcs adj labels r)⊆parentArcs labels parent r := by
  apply covers_from_size _ _ (parent_arcs_nodup labels parent depth r (fun a mem => (chosen a mem).2.2))
  · intro edge appears
    obtain ⟨a,b⟩ := edge
    rcases (mem_parent_arcs labels parent r a b).mp appears with ⟨member,eq⟩ | ⟨member,eq⟩
    · have ⟨_,arc,decreasing⟩ := chosen a member
      have diff : a≠parent a := fun yes => (Nat.lt_irrefl _) (by simpa only [← yes] using decreasing)
      subst b
      exact (mem_internal adj labels r _ _).mpr ⟨⟨diff,(symm _ _).trans arc⟩,(mem_children labels r a).mp member |>.1⟩
    · have ⟨owner,arc,decreasing⟩ := chosen b member
      have diff : parent b≠b := fun yes => (Nat.lt_irrefl _) (by simpa only [yes] using decreasing)
      subst a
      exact (mem_internal adj labels r _ _).mpr ⟨⟨diff,arc⟩,owner⟩
  · exact (parent_arcs_count labels parent r root).trans tight.symm

def tooShort {n : Nat} (labels : Fin n → Fin n) (lower : Nat) : Bool :=
  (roots labels).all (fun r => decide ((members labels r).length<lower))

def forest {n : Nat} (adj : Adj n) (labels : Fin n → Fin n) : Bool :=
  (roots labels).all (fun r => (internalArcs adj labels r).length == 2*((members labels r).length-1))

theorem root_or_empty {n : Nat} (labels : Fin n → Fin n) (fixed : ∀ a,labels (labels a)=labels a) (r : Fin n) :
    r∈roots labels ∨ members labels r=[] := by
  by_cases root : labels r=r
  · exact Or.inl ((mem_roots labels r).mpr root)
  · apply Or.inr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a atR
    have same := (mem_members labels r a).mp atR
    exact root (by simpa [same] using fixed a)

def small_components (g : WalkWords.Instance) (cyclic : Bool) (symm : ∀ a b,g.adjacent a b=g.adjacent b a)
    (small : tooShort (labels g.adjacent) (WalkWords.minimum g cyclic)=true) : ComponentCertificate g cyclic := by
  refine ⟨labels g.adjacent,labels_edge g.adjacent symm,?_⟩
  intro r
  have positive : 0<WalkWords.minimum g cyclic := by cases cyclic <;> simp [WalkWords.minimum] <;> omega
  rcases root_or_empty (labels g.adjacent) (labels_root g.adjacent symm) r with root | empty
  · exact of_decide_eq_true (List.all_eq_true.mp small r root)
  · change (members (labels g.adjacent) r).length<WalkWords.minimum g cyclic
    simpa [empty] using positive

def forestCertificate (g : WalkWords.Instance) (symm : ∀ a b,g.adjacent a b=g.adjacent b a)
    (loopless : ∀ a,g.adjacent a a=false) (counts : forest g.adjacent (labels g.adjacent)=true) : ForestCertificate g := by
  let l := labels g.adjacent
  let s := compute g.adjacent
  have parentProperty (r a : Fin g.n) (member : a∈children l r) :
      l (s.parent a)=r ∧ g.adjacent (s.parent a) a=true ∧ s.rank (s.parent a)<s.rank a := by
    have ⟨label,nonroot⟩ := (mem_children l r a).mp member
    rcases chosen_parent g.adjacent symm a with ⟨root,_⟩ | ⟨_,owner,edge,descending⟩
    · exact False.elim (nonroot (root.trans label))
    · exact ⟨owner.trans label,edge,descending⟩
  refine ⟨s.parent,s.rank,?_⟩
  intro a b arc
  let r := l a
  have root := labels_root g.adjacent symm a
  have neq : a≠b := by
    rintro rfl
    rw [loopless] at arc
    cases arc
  have belongs : (a,b)∈internalArcs g.adjacent l r := (mem_internal _ _ _ _ _).mpr ⟨⟨neq,arc⟩,rfl⟩
  have tight : (internalArcs g.adjacent l r).length=2*((members l r).length-1) :=
    eq_of_beq (List.all_eq_true.mp counts r ((mem_roots l r).mpr root))
  have selected := exact_at_root g.adjacent l s.parent s.rank symm r root (parentProperty r) tight belongs
  rcases (mem_parent_arcs l s.parent r a b).mp selected with ⟨m,eq⟩ | ⟨m,eq⟩
  · exact Or.inl ⟨eq,eq ▸ (parentProperty r a m).2.2⟩
  · exact Or.inr ⟨eq,eq ▸ (parentProperty r b m).2.2⟩

end NPFormal.WalkForestCount
