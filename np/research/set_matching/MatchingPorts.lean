import NPFormal.ExactCover.UniformThreeCover
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingPorts
open PermutationMatrix (ExactlyOne)

abbrev Triple (x y z : Nat) := Fin x × Fin y × Fin z

inductive Axis where
  | x | y | z
  deriving DecidableEq

instance allAxes (p : Axis → Prop) [∀ a, Decidable (p a)] : Decidable (∀ a, p a) :=
  decidable_of_iff (p .x ∧ p .y ∧ p .z)
      ⟨fun h a => match a with | .x => h.1 | .y => h.2.1 | .z => h.2.2,
      fun h => ⟨h .x,h .y,h .z⟩⟩

def size (x y z : Nat) : Axis → Nat
  | .x => x
  | .y => y
  | .z => z

def coordinate {x y z : Nat} (a : Axis) (row : Triple x y z) : Fin (size x y z a) :=
  match a with
  | .x => row.1
  | .y => row.2.1
  | .z => row.2.2

structure Layout where
  x : Nat
  y : Nat
  z : Nat
  rows : List (Triple x y z)
  distinct : rows.Nodup

def Layout.position (p : Layout) (a : Axis) (i : Fin p.rows.length) : Fin (size p.x p.y p.z a) :=
  coordinate a (p.rows.get i)

def selected {t : Nat} (w : Fin t → Bool) : List (Fin t) := (List.finRange t).filter w

def separated {t n : Nat} (f : Fin t → Fin n) (w : Fin t → Bool) : Prop :=
  ∀ i j, w i = true → w j = true → f i = f j → i = j

instance {t n : Nat} (f : Fin t → Fin n) (w : Fin t → Bool) : Decidable (separated f w) := by
  unfold separated
  infer_instance

def fullAxis {t n : Nat} (f : Fin t → Fin n) (w : Fin t → Bool) : Prop :=
  ∀ a, ExactlyOne (fun i => decide (f i = a) && w i)

theorem selected_image_nodup {t n : Nat} (f : Fin t → Fin n) (w : Fin t → Bool)
    (separate : separated f w) : ((selected w).map f).Nodup := by
  apply List.pairwise_map.mpr
  apply ((List.nodup_finRange t).filter w).imp_of_mem
  intro i j hi hj different same
  exact different (separate i j (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2 same)

theorem selected_capacity {t n : Nat} (f : Fin t → Fin n) (w : Fin t → Bool)
    (separate : separated f w) : (selected w).length ≤ n := by
  have bound := (selected_image_nodup f w separate).length_le_of_subset
    (l₂ := List.finRange n) (fun a _ => List.mem_finRange a)
  simpa only [List.length_map,List.length_finRange] using bound

theorem full_axis_iff {t n : Nat} (f : Fin t → Fin n) (w : Fin t → Bool) :
    fullAxis f w ↔ separated f w ∧ n ≤ (selected w).length := by
  constructor
  · intro full
    have unique : separated f w := by
      intro i j wi wj same
      exact (full (f i)).2 i j (by simp [wi]) (by simp [wj,same])
    have covered : List.finRange n ⊆ (selected w).map f := by
      intro a _
      obtain ⟨i,hit⟩ := (full a).1
      have h : f i = a ∧ w i = true := by simpa using hit
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,h.2⟩,h.1⟩
    have bound := (List.nodup_finRange n).length_le_of_subset covered
    exact ⟨unique,by simpa only [List.length_map,List.length_finRange] using bound⟩
  · rintro ⟨unique,count⟩ a
    have present : a ∈ (selected w).map f := by
      apply Classical.byContradiction
      intro missing
      have many := (List.nodup_cons.mpr ⟨missing,selected_image_nodup f w unique⟩).length_le_of_subset
        (l₂ := List.finRange n) (fun b _ => List.mem_finRange b)
      simp only [List.length_cons,List.length_map,List.length_finRange] at many
      omega
    obtain ⟨i,chosen,same⟩ := List.mem_map.mp present
    refine ⟨⟨i,by simp [same,(List.mem_filter.mp chosen).2]⟩,?_⟩
    intro j k hitj hitk
    have hj : f j = a ∧ w j = true := by simpa using hitj
    have hk : f k = a ∧ w k = true := by simpa using hitk
    exact unique j k hj.2 hk.2 (hj.1.trans hk.1.symm)

structure Threshold where
  layout : Layout
  bound : Int

def thresholdValid (p : Threshold) (w : Fin p.layout.rows.length → Bool) : Prop :=
  p.bound ≤ ((selected w).length : Int) ∧ ∀ a, separated (p.layout.position a) w

instance thresholdDecision (p : Threshold) (w : Fin p.layout.rows.length → Bool) : Decidable (thresholdValid p w) := by
  unfold thresholdValid
  infer_instance

def thresholdProblem : Problem := ⟨Threshold,fun p => Fin p.layout.rows.length → Bool,thresholdValid⟩

structure Perfect where
  q : Nat
  rows : List (Triple q q q)
  distinct : rows.Nodup

abbrev Perfect.layout (p : Perfect) : Layout := ⟨p.q,p.q,p.q,p.rows,p.distinct⟩

def Perfect.valid (p : Perfect) (w : Fin p.rows.length → Bool) : Prop :=
  ∀ a, fullAxis (p.layout.position a) w

def perfectProblem : Problem := ⟨Perfect,fun p => Fin p.rows.length → Bool,Perfect.valid⟩

abbrev Perfect.threshold (p : Perfect) : Threshold := ⟨p.layout,p.q⟩

theorem tight_threshold (p : Perfect) (w : Fin p.rows.length → Bool) :
    p.valid w ↔ thresholdValid p.threshold w := by
  constructor
  · intro full
    have x : p.q ≤ (selected w).length := ((full_axis_iff _ _).mp (full .x)).2
    change (p.q : Int) ≤ ((selected w).length : Int) ∧ _
    exact ⟨by omega,fun a => ((full_axis_iff _ _).mp (full a)).1⟩
  · rintro ⟨enough,unique⟩ a
    change (p.q : Int) ≤ ((selected w).length : Int) at enough
    have bound : p.q ≤ (selected w).length := by omega
    apply (full_axis_iff _ _).mpr
    exact ⟨unique a,by cases a <;> exact bound⟩

def toThreshold : ParsimoniousReduction perfectProblem thresholdProblem :=
  ⟨Perfect.threshold,fun p => (WitnessEquiv.refl _).restrict _ _ (tight_threshold p)⟩

instance perfectDecision (p : Perfect) (w : Fin p.rows.length → Bool) : Decidable (p.valid w) :=
  decidable_of_iff (thresholdValid p.threshold w) (tight_threshold p w).symm

def label (x y z : Nat) (a : Axis) (i : Fin (size x y z a)) : Fin (x+y+z) :=
  match a with
  | .x => ⟨i.val,by have := i.isLt; change _ < x at this; omega⟩
  | .y => ⟨x+i.val,by have := i.isLt; change _ < y at this; omega⟩
  | .z => ⟨x+y+i.val,by have := i.isLt; change _ < z at this; omega⟩

theorem same_label {x y z : Nat} (a b : Axis) (i : Fin (size x y z a)) (j : Fin (size x y z b))
    (eq : label x y z a i = label x y z b j) : a = b := by
  have e := congrArg Fin.val eq
  have hi := i.isLt
  have hj := j.isLt
  cases a <;> cases b <;> simp [size,label] at hi hj e ⊢ <;> omega

theorem label_injective {x y z : Nat} (a : Axis) (i j : Fin (size x y z a))
    (eq : label x y z a i = label x y z a j) : i = j := by
  have e := congrArg Fin.val eq
  apply Fin.ext
  cases a <;> simp [label] at e <;> omega

theorem label_surjective {x y z : Nat} (v : Fin (x+y+z)) :
    ∃ a i, label x y z a i = v := by
  by_cases first : v.val < x
  · exact ⟨.x,⟨v.val,first⟩,rfl⟩
  by_cases second : v.val < x+y
  · refine ⟨.y,⟨v.val-x,by change _ < y; omega⟩,Fin.ext ?_⟩
    simp [label]
    omega
  · have fit := v.isLt
    refine ⟨.z,⟨v.val-(x+y),by change _ < z; omega⟩,Fin.ext ?_⟩
    simp [label]
    omega

def offsetRow {x y z : Nat} (r : Triple x y z) : List (Fin (x+y+z)) :=
  [label x y z .x r.1,label x y z .y r.2.1,label x y z .z r.2.2]

theorem row_order {x y z : Nat} (r : Triple x y z) :
    (offsetRow r).Pairwise (fun a b => a.val < b.val) := by
  obtain ⟨a,b,c⟩ := r
  have h := a.isLt
  have k := b.isLt
  simp [offsetRow,label,List.pairwise_cons]
  omega

theorem row_injective {x y z : Nat} (r s : Triple x y z) (eq : offsetRow r = offsetRow s) : r = s := by
  simp only [offsetRow,List.cons.injEq,and_true] at eq
  exact Prod.ext (label_injective .x _ _ eq.1)
    (Prod.ext (label_injective .y _ _ eq.2.1) (label_injective .z _ _ eq.2.2))

theorem has_coordinate {x y z : Nat} (r : Triple x y z) (a : Axis) (i : Fin (size x y z a)) :
    label x y z a i ∈ offsetRow r ↔ coordinate a r = i := by
  constructor
  · intro present
    simp only [offsetRow,List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with eq | eq | eq
    · cases same_label _ _ _ _ eq
      exact label_injective .x _ _ eq.symm
    · cases same_label _ _ _ _ eq
      exact label_injective .y _ _ eq.symm
    · cases same_label _ _ _ _ eq
      exact label_injective .z _ _ eq.symm
  · intro eq
    subst i
    cases a <;> simp [offsetRow,coordinate]

abbrev incidence (p : Layout) : SparseCover.Instance := ⟨p.x+p.y+p.z,p.rows.map offsetRow⟩

@[simp] theorem incidence_rows (p : Layout) : (incidence p).rows.length = p.rows.length :=
  List.length_map _

def x3c (p : Perfect) : UniformThreeCover.Instance where
  cover := incidence p.layout
  balanced := ⟨p.q,by change p.q+p.q+p.q = 3*p.q; omega⟩
  uniform := by intro row h; obtain ⟨r,_,rfl⟩ := List.mem_map.mp h; rfl
  ordered := by intro row h; obtain ⟨r,_,rfl⟩ := List.mem_map.mp h; exact row_order r
  distinct := p.distinct.map _ (fun r s ne eq => ne (row_injective r s eq))

def widenMask (p : Layout) (w : Fin p.rows.length → Bool) : Fin (incidence p).rows.length → Bool :=
  fun i => w (i.cast (incidence_rows p))

@[simp] theorem column_at (p : Layout) (w : Fin p.rows.length → Bool)
    (a : Axis) (v : Fin (size p.x p.y p.z a)) (i : Fin (incidence p).rows.length) :
    IndexedExactCover.column (SparseCover.indexed (incidence p)) (widenMask p w)
        (label p.x p.y p.z a v) i =
      (decide (p.position a (i.cast (incidence_rows p)) = v) && widenMask p w i) := by
  change (((p.rows.map offsetRow)[i.val]'i.isLt).contains (label p.x p.y p.z a v) && widenMask p w i) = _
  rw [List.getElem_map]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,decide_eq_true_eq]
  exact has_coordinate _ _ _

theorem exact_incidence (p : Layout) (w : Fin p.rows.length → Bool) :
    (∀ a, fullAxis (p.position a) w) ↔ SparseCover.problem.valid (incidence p) (widenMask p w) := by
  have column (a : Axis) (v : Fin (size p.x p.y p.z a)) :
      IndexedExactCover.hits (SparseCover.indexed (incidence p)) (widenMask p w)
          (label p.x p.y p.z a v) = 1 ↔ ExactlyOne (fun j => decide (p.position a j = v) && w j) := by
    unfold IndexedExactCover.hits
    rw [IndexedExactCover.exact_column]
    change ExactlyOne (fun i : Fin (incidence p).rows.length => IndexedExactCover.column
      (SparseCover.indexed (incidence p)) (widenMask p w) (label p.x p.y p.z a v) i) ↔ _
    have same := funext (column_at p w a v)
    rw [same]
    constructor
    · rintro ⟨⟨i,hit⟩,unique⟩
      refine ⟨⟨i.cast (incidence_rows p),hit⟩,?_⟩
      intro j k hj hk
      have h := unique (j.cast (incidence_rows p).symm) (k.cast (incidence_rows p).symm) hj hk
      exact Fin.ext (congrArg (fun v : Fin (incidence p).rows.length => v.val) h)
    · rintro ⟨⟨i,hit⟩,unique⟩
      refine ⟨⟨i.cast (incidence_rows p).symm,hit⟩,?_⟩
      intro j k hj hk
      have h := unique (j.cast (incidence_rows p)) (k.cast (incidence_rows p)) hj hk
      exact Fin.ext (congrArg (fun v : Fin p.rows.length => v.val) h)
  constructor
  · intro full v
    obtain ⟨a,i,rfl⟩ := label_surjective v
    exact (column a i).mpr (full a i)
  · intro full a v
    exact (column a v).mp (full (label p.x p.y p.z a v))

def toX3C : ParsimoniousReduction perfectProblem UniformThreeCover.problem where
  map := x3c
  witnesses p :=
    (⟨widenMask p.layout,fun v i => v (i.cast (incidence_rows p.layout).symm),fun _ => rfl,fun _ => rfl⟩ :
      WitnessEquiv (Fin p.rows.length → Bool) (Fin (x3c p).cover.rows.length → Bool)).restrict _ _
        (exact_incidence p.layout)

theorem x3c_dimensions (p : Perfect) :
    (x3c p).cover.elements = 3*p.q ∧ (x3c p).cover.rows.length = p.rows.length ∧
      ((x3c p).cover.rows.map List.length).sum = 3*p.rows.length := by
  have rows : ∀ (rs : List (Triple p.q p.q p.q)), ((rs.map offsetRow).map List.length).sum = 3*rs.length := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      change 3 + 3*rs.length = 3*(rs.length+1)
      omega
  exact ⟨by change p.q+p.q+p.q = 3*p.q; omega,incidence_rows p.layout,rows _⟩

theorem threshold_dimensions (p : Perfect) :
    (p.threshold.layout.x,p.threshold.layout.y,p.threshold.layout.z,p.threshold.layout.rows.length,p.threshold.bound) =
      (p.q,p.q,p.q,p.rows.length,(p.q : Int)) := rfl

end NPFormal.MatchingPorts
