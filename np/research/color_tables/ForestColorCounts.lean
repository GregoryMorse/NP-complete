import ThreeColorExtension
import WalkComponents
import WalkForestCount
import NPFormal.SupportCompression
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ForestColorCounts
open ThreeColorWords

structure Forest (g : Graph) where
  root : Fin g.n → Fin g.n
  parent : Fin g.n → Fin g.n
  depth : Fin g.n → Nat
  root_fixed : ∀ v,root (root v)=root v
  edge_same : ∀ u v,g.adjacent u v=true → root u=root v
  descends : ∀ v,root v≠v → g.adjacent (parent v) v=true ∧ depth (parent v)<depth v

def discover (g : Graph) : Forest g where
  root := WalkComponents.labels g.adjacent
  parent := (WalkComponents.compute g.adjacent).parent
  depth := (WalkComponents.compute g.adjacent).rank
  root_fixed := WalkComponents.labels_root g.adjacent g.symmetric
  edge_same := WalkComponents.labels_edge g.adjacent g.symmetric
  descends v notRoot := by
    rcases WalkComponents.chosen_parent g.adjacent g.symmetric v with h | h
    · exact False.elim (notRoot h.1.symm)
    · exact h.2.2

def isRoot {g : Graph} (f : Forest g) (v : Fin g.n) : Bool := decide (f.root v=v)
abbrev roots {g : Graph} (f : Forest g) := SupportCompression.selected (isRoot f)
abbrev children {g : Graph} (f : Forest g) := SupportCompression.selected (fun v => !isRoot f v)
abbrev rootCount {g : Graph} (f : Forest g) := (roots f).values.length
abbrev childCount {g : Graph} (f : Forest g) := (children f).values.length

theorem partition {g : Graph} (f : Forest g) : rootCount f+childCount f=g.n := by
  change (FiniteModels.filterEnumeration (finEnumeration g.n) (isRoot f)).values.length+
    (FiniteModels.filterEnumeration (finEnumeration g.n) (fun v => !isRoot f v)).values.length=g.n
  rw [FiniteModels.filterEnumeration_length,FiniteModels.filterEnumeration_length]
  simpa only [finEnumeration,List.length_finRange] using
    (CanonicalColumns.filter_partition_length (isRoot f) (List.finRange g.n))

def rootIndex {g : Graph} (f : Forest g) (v : Fin g.n) : Fin (rootCount f) :=
  (roots f).index.encode ⟨f.root v,decide_eq_true (f.root_fixed v)⟩

theorem roots_positive {g : Graph} (f : Forest g) (nonempty : 0<g.n) : 0<rootCount f :=
  Nat.zero_lt_of_lt (rootIndex f ⟨0,nonempty⟩).isLt

abbrev rootWord {g : Graph} (f : Forest g) := Fin (rootCount f) → Color

def fixedRoots {g : Graph} (f : Forest g) (w : Models g) : Prop :=
  ∀ v,f.root v=v → w.val v=0

instance {g : Graph} (f : Forest g) (w : Models g) : Decidable (fixedRoots f w) := by
  unfold fixedRoots
  infer_instance

abbrev Rooted {g : Graph} (f : Forest g) := {w : Models g // fixedRoots f w}

def shiftDown {g : Graph} (f : Forest g) (w : Models g) : Rooted f :=
  ⟨⟨fun v => normalize (w.val (f.root v)) (w.val v),by
    intro a b order edge eq
    have same := f.edge_same a b edge
    change (normalize (w.val (f.root a)) (w.val a)).val=(normalize (w.val (f.root b)) (w.val b)).val at eq
    rw [same] at eq
    have color : normalize (w.val (f.root b)) (w.val a)=normalize (w.val (f.root b)) (w.val b) :=
      Fin.ext eq
    have restored := congrArg (restore (w.val (f.root b))) color
    rw [restore_normalize,restore_normalize] at restored
    exact w.property a b order edge (congrArg Fin.val restored)⟩,
    fun v h => by
      change normalize (w.val (f.root v)) (w.val v)=0
      rw [h,normalize_self]⟩

def shiftUp {g : Graph} (f : Forest g) (r : rootWord f) (w : Rooted f) : Models g :=
  ⟨fun v => restore (r (rootIndex f v)) (w.val.val v),by
    intro a b order edge eq
    have same := f.edge_same a b edge
    have index : rootIndex f a=rootIndex f b := by unfold rootIndex; congr 1; exact Subtype.ext same
    change (restore (r (rootIndex f a)) (w.val.val a)).val=(restore (r (rootIndex f b)) (w.val.val b)).val at eq
    rw [index] at eq
    have color : restore (r (rootIndex f b)) (w.val.val a)=restore (r (rootIndex f b)) (w.val.val b) :=
      Fin.ext eq
    have down := congrArg (normalize (r (rootIndex f b))) color
    rw [normalize_restore,normalize_restore] at down
    exact w.val.property a b order edge (congrArg Fin.val down)⟩

def readRoots {g : Graph} (f : Forest g) (w : Models g) : rootWord f :=
  fun i => w.val ((roots f).index.decode i).val

theorem read_index {g : Graph} (f : Forest g) (w : Models g) (v : Fin g.n) :
    readRoots f w (rootIndex f v)=w.val (f.root v) := by
  unfold readRoots rootIndex
  rw [(roots f).index.decode_encode]

theorem index_read {g : Graph} (f : Forest g) (i : Fin (rootCount f)) :
    rootIndex f ((roots f).index.decode i).val=i := by
  let v := (roots f).index.decode i
  have root : f.root v.val=v.val := of_decide_eq_true v.property
  unfold rootIndex
  have eq : (⟨f.root v.val,decide_eq_true (f.root_fixed v.val)⟩ :
      {p // isRoot f p=true})=v := Subtype.ext root
  rw [eq,(roots f).index.encode_decode]

def rootFactor {g : Graph} (f : Forest g) : WitnessEquiv (Models g) (rootWord f × Rooted f) where
  encode w := (readRoots f w,shiftDown f w)
  decode w := shiftUp f w.1 w.2
  decode_encode w := Subtype.ext (by
    funext v
    change restore (readRoots f w (rootIndex f v)) (normalize (w.val (f.root v)) (w.val v))=w.val v
    rw [read_index,restore_normalize])
  encode_decode w := by
    have onRoot (v : Fin g.n) (h : f.root v=v) : (shiftUp f w.1 w.2).val v=w.1 (rootIndex f v) := by
      change restore (w.1 (rootIndex f v)) (w.2.val.val v)=_
      rw [w.2.property v h,restore_zero]
    apply Prod.ext
    · funext i
      let v := (roots f).index.decode i
      change (shiftUp f w.1 w.2).val v.val=w.1 i
      rw [onRoot _ (of_decide_eq_true v.property),index_read]
    · apply Subtype.ext
      apply Subtype.ext
      funext v
      change normalize ((shiftUp f w.1 w.2).val (f.root v))
        (restore (w.1 (rootIndex f v)) (w.2.val.val v))=w.2.val.val v
      have index : rootIndex f (f.root v)=rootIndex f v := by
        unfold rootIndex
        congr 1
        exact Subtype.ext (f.root_fixed v)
      rw [onRoot _ (f.root_fixed v),index,normalize_restore]

def modelEnumeration (g : Graph) : Enumeration (Models g) :=
  (enumeration g).map ((WitnessEquiv.refl _).restrict _ _
    (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

def rootedEnumeration {g : Graph} (f : Forest g) : Enumeration (Rooted f) :=
  (FiniteModels.filterEnumeration (modelEnumeration g) (fun w => decide (fixedRoots f w))).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

def rootedCount {g : Graph} (f : Forest g) := (rootedEnumeration f).values.length

theorem count_factor {g : Graph} (f : Forest g) : count g=3^(rootCount f)*rootedCount f := by
  classical
  letI : BEq (rootWord f × Rooted f) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (rootWord f × Rooted f) :=
    {eq_of_beq := of_decide_eq_true,rfl := of_decide_eq_self_eq_true _}
  let colors := (finEnumeration (3^(rootCount f))).map (RawColorRank.rank 3 (by decide) _).symm
  have same := witness_count_eq (rootFactor f) (modelEnumeration g) (colors.product (rootedEnumeration f))
  rw [Enumeration.product_length] at same
  simpa only [count,modelEnumeration,colors,Enumeration.map,List.length_map,
    finEnumeration,List.length_finRange,rootedCount] using same

def childIndex {g : Graph} (f : Forest g) (v : Fin g.n) (h : f.root v≠v) : Fin (childCount f) :=
  (children f).index.encode ⟨v,by simp [isRoot,h]⟩

theorem index_child {g : Graph} (f : Forest g) (i : Fin (childCount f)) :
    let v := (children f).index.decode i
    ∃ h : f.root v.val≠v.val, childIndex f v.val h=i := by
  intro v
  have h : f.root v.val≠v.val := by simpa [isRoot] using v.property
  exact ⟨h,(children f).index.encode_decode i⟩

theorem different {g : Graph} (f : Forest g) (v : Fin g.n) (h : f.root v≠v) : f.parent v≠v := by
  intro eq
  have less := (f.descends v h).2
  rw [eq] at less
  exact Nat.lt_irrefl _ less

def childBit {g : Graph} (f : Forest g) (w : Rooted f) (v : {a : Fin g.n // (!isRoot f a)=true}) : Bool :=
  let h : f.root v.val≠v.val := by simpa [isRoot] using v.property
  (binaryChoice (w.val.val (f.parent v.val))).encode
    ⟨w.val.val v.val,edge_ne g w.val _ _ (different f v.val h) (f.descends v.val h).1⟩

def readBit {g : Graph} (f : Forest g) (w : Rooted f) (i : Fin (childCount f)) : Bool :=
  childBit f w ((children f).index.decode i)

theorem read_child {g : Graph} (f : Forest g) (w : Rooted f) (v : Fin g.n) (h : f.root v≠v) :
    readBit f w (childIndex f v h)=(binaryChoice (w.val.val (f.parent v))).encode
      ⟨w.val.val v,edge_ne g w.val _ _ (different f v h) (f.descends v h).1⟩ := by
  exact congrArg (childBit f w) ((children f).index.decode_encode ⟨v,by simp [isRoot,h]⟩)

theorem bits_injective {g : Graph} (f : Forest g) : Function.Injective (readBit f) := by
  intro a b equal
  apply Subtype.ext
  apply Subtype.ext
  have same : ∀ k (v : Fin g.n),f.depth v=k → a.val.val v=b.val.val v := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v depth
      by_cases h : f.root v=v
      · exact (a.property v h).trans (b.property v h).symm
      · have d : f.depth (f.parent v)<k := depth ▸ (f.descends v h).2
        have parent := ih _ d (f.parent v) rfl
        have bit := congrFun equal (childIndex f v h)
        rw [read_child,read_child] at bit
        change (normalize (a.val.val (f.parent v)) (a.val.val v)==2)=
          (normalize (b.val.val (f.parent v)) (b.val.val v)==2) at bit
        rw [parent] at bit
        let e := binaryChoice (b.val.val (f.parent v))
        have ha : b.val.val (f.parent v)≠a.val.val v :=
          fun eq => edge_ne g a.val _ _ (different f v h) (f.descends v h).1 (parent.trans eq)
        have hb := edge_ne g b.val _ _ (different f v h) (f.descends v h).1
        exact congrArg Subtype.val (e.encode_injective (a:=⟨a.val.val v,ha⟩) (b:=⟨b.val.val v,hb⟩) bit)
  exact funext (fun v => same _ v rfl)

theorem bit_capacity {g : Graph} (f : Forest g) : rootedCount f≤2^(childCount f) := by
  let e := (rootedEnumeration f).index
  let b := BitCodes.equivalence (childCount f)
  exact FiniteGraphCounts.retained_vertices (fun i => b.encode (readBit f (e.decode i))) (fun _ _ same =>
    e.symm.encode_injective (bits_injective f (b.encode_injective same)))

def writeVertex {g : Graph} (f : Forest g) (bits : Fin (childCount f) → Bool) (v : Fin g.n) : Color :=
  if h : f.root v=v then 0 else
    ((binaryChoice (writeVertex f bits (f.parent v))).decode (bits (childIndex f v h))).val
termination_by f.depth v
decreasing_by exact (f.descends v h).2

theorem write_parent {g : Graph} (f : Forest g) (bits : Fin (childCount f) → Bool)
    (v : Fin g.n) (h : f.root v≠v) : writeVertex f bits (f.parent v)≠writeVertex f bits v := by
  let e := binaryChoice (writeVertex f bits (f.parent v))
  have eq : writeVertex f bits v=(e.decode (bits (childIndex f v h))).val := by
    rw [writeVertex,dite_eq_right h]
  rw [eq]
  exact (e.decode (bits (childIndex f v h))).property

def parentArcs {g : Graph} (f : Forest g) : List (Fin g.n × Fin g.n) :=
  (children f).values.map (fun v => (f.parent v.val,v.val)) ++
  (children f).values.map (fun v => (v.val,f.parent v.val))

theorem parent_mem {g : Graph} (f : Forest g) (u v : Fin g.n) :
    (u,v)∈parentArcs f ↔ (f.root v≠v ∧ f.parent v=u) ∨ (f.root u≠u ∧ f.parent u=v) := by
  simp only [parentArcs,List.mem_append,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro (⟨a,_,same,rfl⟩ | ⟨a,_,rfl,same⟩)
    · exact Or.inl ⟨by simpa [isRoot] using a.property,same⟩
    · exact Or.inr ⟨by simpa [isRoot] using a.property,same⟩
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact Or.inl ⟨⟨v,by simp [isRoot,h]⟩,(children f).complete _,rfl,rfl⟩
    · exact Or.inr ⟨⟨u,by simp [isRoot,h]⟩,(children f).complete _,rfl,rfl⟩

theorem parent_unique {g : Graph} (f : Forest g) : (parentArcs f).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(children f).nodup.map _ (fun _ _ ne eq => ne (Subtype.ext (congrArg Prod.snd eq))),
    (children f).nodup.map _ (fun _ _ ne eq => ne (Subtype.ext (congrArg Prod.fst eq))),?_⟩
  intro a ha b hb eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  have hx : f.root x.val≠x.val := by simpa [isRoot] using x.property
  have hy : f.root y.val≠y.val := by simpa [isRoot] using y.property
  have dx := (f.descends x.val hx).2
  have dy := (f.descends y.val hy).2
  have same := Prod.mk.inj eq
  rw [same.1] at dx
  rw [← same.2] at dy
  omega

theorem parent_subset {g : Graph} (f : Forest g) : parentArcs f ⊆ HamiltonianBounds.arcs g.adjacent := by
  rintro ⟨u,v⟩ h
  rcases (parent_mem f u v).mp h with ⟨notRoot,rfl⟩ | ⟨notRoot,rfl⟩
  · have ne := different f v notRoot
    have adjacent := (f.descends v notRoot).1
    simp [HamiltonianBounds.arcs,ne,adjacent]
  · have ne := (different f u notRoot).symm
    have adjacent := (g.symmetric u _).trans (f.descends u notRoot).1
    simp [HamiltonianBounds.arcs,ne,adjacent]

theorem parent_length {g : Graph} (f : Forest g) : (parentArcs f).length=2*childCount f := by
  simp [parentArcs,childCount,Nat.two_mul]

theorem edge_lower {g : Graph} (f : Forest g) : childCount f≤(ThreeColorExtension.edges g).length := by
  have le := (parent_unique f).length_le_of_subset (parent_subset f)
  rw [parent_length,FiniteGraphCounts.doubled g.adjacent g.symmetric] at le
  exact Nat.le_of_mul_le_mul_left (by simpa only [ThreeColorExtension.edges,Nat.mul_comm] using le)
    (by decide : 0<2)

def writeBits {g : Graph} (f : Forest g) (tight : (ThreeColorExtension.edges g).length=childCount f)
    (bits : Fin (childCount f) → Bool) : Rooted f := by
  have same : (parentArcs f).length=(HamiltonianBounds.arcs g.adjacent).length := by
    rw [parent_length,FiniteGraphCounts.doubled g.adjacent g.symmetric]
    change 2*childCount f=(ThreeColorExtension.edges g).length*2
    rw [tight,Nat.mul_comm]
  have covered := WalkForestCount.covers_from_size _ _ (parent_unique f) (parent_subset f) same
  refine ⟨⟨writeVertex f bits,?_⟩,fun v eq => ?_⟩
  · intro u v order edge equal
    have uv : u≠v := fun same => by subst v; exact Nat.lt_irrefl _ order
    have listed : (u,v)∈HamiltonianBounds.arcs g.adjacent := by simp [HamiltonianBounds.arcs,uv,edge]
    rcases (parent_mem f u v).mp (covered listed) with ⟨notRoot,rfl⟩ | ⟨notRoot,rfl⟩
    · exact write_parent f bits v notRoot (Fin.ext equal)
    · exact write_parent f bits u notRoot (Fin.ext equal.symm)
  · change writeVertex f bits v=0
    rw [writeVertex,dite_eq_left eq]

theorem read_write {g : Graph} (f : Forest g) (tight : (ThreeColorExtension.edges g).length=childCount f)
    (bits : Fin (childCount f) → Bool) : readBit f (writeBits f tight bits)=bits := by
  funext i
  let v := (children f).index.decode i
  obtain ⟨h,atIndex⟩ := index_child f i
  change f.root v.val≠v.val at h
  change childIndex f v.val h=i at atIndex
  rw [← atIndex,read_child]
  let e := binaryChoice (writeVertex f bits (f.parent v.val))
  have tail : writeVertex f bits v.val=(e.decode (bits (childIndex f v.val h))).val := by
    rw [writeVertex,dite_eq_right h]
  have eq : (⟨writeVertex f bits v.val,write_parent f bits v.val h⟩ :
      {c // writeVertex f bits (f.parent v.val)≠c})=e.decode (bits (childIndex f v.val h)) := Subtype.ext tail
  exact (congrArg e.encode eq).trans (e.encode_decode _)

theorem forest_count {g : Graph} (f : Forest g) (tight : (ThreeColorExtension.edges g).length=childCount f) :
    rootedCount f=2^(childCount f) := by
  apply Nat.le_antisymm (bit_capacity f)
  let e := (rootedEnumeration f).index
  let b := BitCodes.equivalence (childCount f)
  apply FiniteGraphCounts.retained_vertices (fun i => e.encode (writeBits f tight (b.decode i)))
  intro u v same
  apply b.symm.encode_injective
  change b.decode u=b.decode v
  have h := congrArg (readBit f) (e.encode_injective same)
  simpa only [read_write] using h

def reflected (c : Color) : Color := normalize c 0

theorem reflect_twice : ∀ c : Color, reflected (reflected c)=c := by decide +kernel

def reflect {g : Graph} (f : Forest g) (w : Rooted f) : Rooted f :=
  ⟨⟨fun v => reflected (w.val.val v),fun a b order edge eq =>
    w.val.property a b order edge (by
      have h := congrArg reflected (Fin.ext eq : reflected (w.val.val a)=reflected (w.val.val b))
      rw [reflect_twice,reflect_twice] at h
      exact congrArg Fin.val h)⟩,
    fun v h => by change reflected (w.val.val v)=0; rw [w.property v h]; decide⟩

def phase {g : Graph} (f : Forest g) (u v : Fin g.n) (w : Rooted f) : Prop :=
  normalize (w.val.val u) (w.val.val v)=1

instance {g : Graph} (f : Forest g) (u v : Fin g.n) (w : Rooted f) : Decidable (phase f u v w) := by
  unfold phase
  infer_instance

theorem phase_toggle : ∀ a b : Color, a≠b →
    (normalize (reflected a) (reflected b)=1 ↔ normalize a b≠1) := by decide +kernel

theorem even_count {g : Graph} (f : Forest g) (u v : Fin g.n) (ne : u≠v)
    (edge : g.adjacent u v=true) : 2∣rootedCount f := by
  let e := InvolutionNormalization.witnesses (reflect f)
    (fun w => Subtype.ext (Subtype.ext (funext (fun v => reflect_twice (w.val.val v)))))
    (phase f u v) (fun w => phase_toggle _ _ (edge_ne g w.val u v ne edge))
  let keep := (FiniteModels.filterEnumeration (rootedEnumeration f) (fun w => decide (phase f u v w))).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))
  have size := witness_count_eq e (rootedEnumeration f) (keep.product BooleanGadgets.boolEnumeration)
  refine ⟨keep.values.length,?_⟩
  simpa only [rootedCount,Enumeration.product_length,BooleanGadgets.boolEnumeration,List.length_cons,
    List.length_nil,Nat.mul_comm] using size

end NPFormal.ForestColorCounts
