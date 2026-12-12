import NPFormal.ExactCover.SparseCover
import NPFormal.GraphSubset.SetPackingBridge
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetRelationILP
open CompactCoverILP IntegerSums

abbrev Matrix := IndexedExactCover.Instance
abbrev Support (n : Nat) := List (Fin n)

def ordered {n : Nat} (a b : Support n) : Bool :=
  !b.lex a (fun i j => i.val < j.val)

private theorem nodup_insert {A : Type} [BEq A] [LawfulBEq A] (xs : List A) :
    (xs.foldr List.insert []).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    change ((rest.foldr List.insert []).insert a).Nodup
    by_cases found : a ∈ rest.foldr List.insert []
    · rw [List.insert_of_mem found]
      exact ih
    · rw [List.insert_of_not_mem found]
      exact List.nodup_cons.mpr ⟨found,ih⟩

private theorem mem_insert_fold {A : Type} [BEq A] [LawfulBEq A] (a : A) (xs : List A) :
    a ∈ xs.foldr List.insert [] ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    change a ∈ (rest.foldr List.insert []).insert b ↔ a ∈ b::rest
    rw [List.mem_insert_iff,List.mem_cons,ih]

def normalized (p : Matrix) (labels : List (Fin p.elements)) : List (Support p.rows) :=
  ((labels.map (support p)).foldr List.insert []).mergeSort ordered

theorem normalized_member (p : Matrix) (labels : List (Fin p.elements)) (s : Support p.rows) :
    s ∈ normalized p labels ↔ ∃ e ∈ labels, support p e=s := by
  rw [normalized,List.mem_mergeSort,mem_insert_fold,List.mem_map]

theorem normalized_nodup (p : Matrix) (labels : List (Fin p.elements)) :
    (normalized p labels).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_insert _)

def columns (p : Matrix) : List (Support p.rows) := normalized p (List.finRange p.elements)

def compressed (p : Matrix) : Matrix :=
  ⟨(columns p).length,p.rows,fun r j => ((columns p).get j).contains r⟩

theorem column_has (p : Matrix) (e : Fin p.elements) (r : Fin p.rows) :
    (support p e).contains r=p.has r e := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,support,List.mem_filter,List.mem_finRange,true_and]

theorem compressed_column (p : Matrix) (j : Fin (compressed p).elements) :
    ∃ e,∀ r,(compressed p).has r j=p.has r e := by
  obtain ⟨e,_,found⟩ := (normalized_member p _ _).mp (List.get_mem (columns p) j)
  exact ⟨e,fun r => by
    change ((columns p).get j).contains r=p.has r e
    rw [← found]
    exact column_has p e r⟩

theorem original_column (p : Matrix) (e : Fin p.elements) :
    ∃ j,∀ r,(compressed p).has r j=p.has r e := by
  have seen : support p e ∈ columns p := (normalized_member p _ _).mpr ⟨e,List.mem_finRange e,rfl⟩
  obtain ⟨j,seenAt⟩ := List.mem_iff_get.mp seen
  exact ⟨j,fun r => by
    change ((columns p).get j).contains r=p.has r e
    rw [seenAt]
    exact column_has p e r⟩

theorem compressed_support (p : Matrix) (j : Fin (compressed p).elements) :
    support (compressed p) j=(columns p).get j := by
  obtain ⟨e,_,found⟩ := (normalized_member p _ _).mp (List.get_mem (columns p) j)
  rw [← found]
  change ((List.finRange p.rows).filter (fun r => ((columns p).get j).contains r)) =
    (List.finRange p.rows).filter (p.has · e)
  apply List.filter_congr
  intro r _
  rw [← found]
  exact column_has p e r

theorem exact_semantics (p : Matrix) (w : Fin p.rows → Bool) :
    IndexedExactCover.valid p w ↔ IndexedExactCover.valid (compressed p) w := by
  have same (j : Fin (compressed p).elements) (e : Fin p.elements)
      (columnsAgree : ∀ r,(compressed p).has r j=p.has r e) :
      IndexedExactCover.hits (compressed p) w j=IndexedExactCover.hits p w e := by
    unfold IndexedExactCover.hits IndexedExactCover.column
    congr 2
    funext r
    rw [columnsAgree]
  exact ⟨fun h j => let ⟨e,agree⟩ := compressed_column p j; (same j e agree).trans (h e),
    fun h e => let ⟨j,agree⟩ := original_column p e; (same j e agree).symm.trans (h j)⟩

def compressExact : ParsimoniousReduction IndexedExactCover.problem IndexedExactCover.problem :=
  ⟨compressed,fun p => (WitnessEquiv.refl _).restrict _ _ (exact_semantics p)⟩

def exact : ParsimoniousReduction IndexedExactCover.problem BinaryILP.problem :=
  compressExact.trans CompactCoverILP.reduction

theorem exact_missing (p : Matrix) : missing (compressed p) ↔ missing p := by
  have same (j : Fin (compressed p).elements) (e : Fin p.elements)
      (columnsAgree : ∀ r,(compressed p).has r j=p.has r e) :
      frequency (compressed p) j=frequency p e := by
    unfold frequency support
    congr 2
    exact funext columnsAgree
  exact ⟨fun ⟨j,h⟩ => let ⟨e,agree⟩ := compressed_column p j; ⟨e,(same j e agree).symm.trans h⟩,
    fun ⟨e,h⟩ => let ⟨j,agree⟩ := original_column p e; ⟨j,(same j e agree).trans h⟩⟩

abbrev incidence (p : SetPackingBridge.Instance) : Matrix := ⟨p.elements,p.rows,p.has⟩

def upper {n : Nat} (s : Support n) : BinaryILP.Row n :=
  ⟨fun i => bit (s.contains i),1⟩

theorem upper_column (p : Matrix) (e : Fin p.elements) :
    upper (support p e)=IndexedExactCover.signedRow p e 1 := by
  unfold upper IndexedExactCover.signedRow
  congr 1
  funext r
  rw [column_has,Int.one_mul]

def activeSupports (p : Matrix) (labels : List (Fin p.elements)) : List (Support p.rows) :=
  (normalized p labels).filter (fun s => 1<s.length)

theorem active_member (p : Matrix) (labels : List (Fin p.elements)) (s : Support p.rows) :
    s ∈ activeSupports p labels ↔ ∃ e ∈ labels,support p e=s ∧ 1<frequency p e := by
  simp only [activeSupports,List.mem_filter,normalized_member,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,label,eq⟩,wide⟩
    exact ⟨e,label,eq,show 1<(support p e).length by rwa [eq]⟩
  · rintro ⟨e,label,rfl,wide⟩
    exact ⟨⟨e,label,rfl⟩,wide⟩

def threshold (n : Nat) (k : Int) : BinaryILP.Row n := ⟨fun _ => -1,-k⟩

def packingRows (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) :
    List (BinaryILP.Row p.rows) :=
  (activeSupports (incidence p) labels).map upper ++ if 0<p.bound then [threshold p.rows p.bound] else []

private theorem upper_rule {p : Matrix} (e : Fin p.elements) (w : Fin p.rows → Bool) :
    (upper (support p e)).lhs w ≤ 1 ↔ IndexedExactCover.hits p w e≤1 := by
  rw [upper_column,IndexedExactCover.signed_sum,Int.one_mul]
  omega

private theorem threshold_rule {n : Nat} (w : Fin n → Bool) (k : Int) :
    (threshold n k).lhs w ≤ -k ↔ k≤(VertexSubsets.card w : Int) := by
  unfold threshold BinaryILP.Row.lhs VertexSubsets.card FiniteRegions.card
  rw [dot_constant]
  omega

private theorem selected_column (p : Matrix) (w : Fin p.rows → Bool) (e : Fin p.elements) :
    IndexedExactCover.hits p w e≤1 ↔
      ∀ a b, p.has a e=true → p.has b e=true → w a=true → w b=true → a=b := by
  let xs := (List.finRange p.rows).filter (IndexedExactCover.column p w e)
  have mem (r : Fin p.rows) : r ∈ xs ↔ p.has r e=true ∧ w r=true := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,IndexedExactCover.column,Bool.and_eq_true]
  have unique : xs.Nodup := (List.nodup_finRange _).filter _
  change xs.length≤1 ↔ _
  constructor
  · intro length a b ha hb wa wb
    by_cases eq : a=b
    · exact eq
    · have pair : ([a,b] : Support p.rows).Nodup := by simp [eq]
      have lower := pair.length_le_of_subset (l₂:=xs) (by
        intro i placed
        simp only [List.mem_cons,List.not_mem_nil,or_false] at placed
        rcases placed with rfl | rfl
        · exact (mem _).mpr ⟨ha,wa⟩
        · exact (mem _).mpr ⟨hb,wb⟩)
      simp only [List.length_cons,List.length_nil] at lower
      omega
  · intro distinct
    cases shape : xs with
    | nil => exact Nat.zero_le _
    | cons a tail =>
      cases tail with
      | nil => exact Nat.le_refl _
      | cons b rest =>
        have aIn : a ∈ xs := by simp [shape]
        have bIn : b ∈ xs := by simp [shape]
        have same := distinct a b ((mem a).mp aIn).1 ((mem b).mp bIn).1
          ((mem a).mp aIn).2 ((mem b).mp bIn).2
        have absent : a ∉ b::rest := (List.nodup_cons.mp (shape ▸ unique)).1
        exact (absent (by simp [same])).elim

def packingLive (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) : BinaryILP.Instance :=
  BinaryILP.pack p.rows (packingRows p labels)

theorem packing_semantics (p : SetPackingBridge.Instance) (labels : List (Fin p.elements))
    (present : ∀ r e,p.has r e=true → e ∈ labels) (w : Fin p.rows → Bool) :
    SetPackingBridge.valid p w ↔ BinaryILP.accepts (packingLive p labels) w := by
  apply Iff.trans ?_ (BinaryILP.accepts_iff (packingLive p labels) w).symm
  change SetPackingBridge.valid p w ↔ ∀ r ∈ packingRows p labels,r.lhs w≤r.rhs
  constructor
  · intro good r place
    rcases List.mem_append.mp place with obligation | budget
    · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp obligation
      obtain ⟨e,_,rfl,_⟩ := (active_member _ _ _).mp mem
      apply (upper_rule e w).mpr
      apply (selected_column (incidence p) w e).mpr
      intro a b ha hb wa wb
      apply Classical.byContradiction
      intro apart
      have overlap := (SetPackingBridge.overlap_iff p a b).mpr ⟨e,ha,hb⟩
      exact good.2 a b apart overlap ⟨wa,wb⟩
    · by_cases needed : 0<p.bound
      · rw [ite_eq_left needed,List.mem_singleton] at budget
        rw [budget]
        exact (threshold_rule w p.bound).mpr good.1
      · simp [needed] at budget
  · intro good
    constructor
    · by_cases needed : 0<p.bound
      · exact (threshold_rule w p.bound).mp (good (threshold p.rows p.bound) (by simp [packingRows,needed]))
      · have nonneg : 0≤(VertexSubsets.card w : Int) := Int.natCast_nonneg _
        omega
    · intro a b apart overlap both
      obtain ⟨e,ha,hb⟩ := (SetPackingBridge.overlap_iff p a b).mp overlap
      have wide : 1<frequency (incidence p) e := by
        have many : ¬ IndexedExactCover.hits (incidence p) w e≤1 :=
          fun atMost => apart ((selected_column (incidence p) w e).mp atMost a b ha hb both.1 both.2)
        have upper := hits_le (incidence p) w e
        omega
      have stored := (active_member (incidence p) labels _).mpr ⟨e,present a e ha,rfl,wide⟩
      have enforced := good (SetRelationILP.upper (support (incidence p) e))
        (List.mem_append_left _ (List.mem_map_of_mem stored))
      have count := (@upper_rule (incidence p) e w).mp enforced
      exact apart ((selected_column (incidence p) w e).mp count a b ha hb both.1 both.2)

def packingOutput (p : SetPackingBridge.Instance) (labels : List (Fin p.elements)) : BinaryILP.Instance :=
  if (p.rows : Int)<p.bound then BinaryILP.falseInstance else packingLive p labels

theorem packing_obstruction (p : SetPackingBridge.Instance) (tooHigh : (p.rows : Int)<p.bound)
    (w : Solutions SetPackingBridge.problem p) : False := by
  have size := VertexSubsets.complement_card w.val
  have lo : p.bound≤(VertexSubsets.card w.val : Int) := w.property.1
  omega

def packingWitnesses (p : SetPackingBridge.Instance) (labels : List (Fin p.elements))
    (present : ∀ r e,p.has r e=true → e ∈ labels) :
    WitnessEquiv (Solutions SetPackingBridge.problem p) (Solutions BinaryILP.problem (packingOutput p labels)) := by
  by_cases tooHigh : (p.rows : Int)<p.bound
  · rw [packingOutput,ite_eq_left tooHigh]
    exact FiniteResolution.empty (packing_obstruction p tooHigh) BinaryILP.false_empty
  · rw [packingOutput,ite_eq_right tooHigh]
    exact (WitnessEquiv.refl _).restrict _ _ (packing_semantics p labels present)

def packing : ParsimoniousReduction SetPackingBridge.problem BinaryILP.problem :=
  ⟨fun p => packingOutput p (List.finRange p.elements),
    fun p => packingWitnesses p (List.finRange p.elements) (fun _ _ _ => List.mem_finRange _)⟩

end NPFormal.SetRelationILP
