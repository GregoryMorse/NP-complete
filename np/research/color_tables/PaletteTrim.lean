import PaletteTape
import ColorTableBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PaletteTrim
open PaletteLayout
open PaletteOR (Color)

def retained {n : Nat} (es : List (PaletteLayout.Edge n)) (v : Fin n) : Bool :=
  decide (3≤v.val) || es.any (fun e => v==e.lo || v==e.hi)

def labels {n : Nat} (es : List (PaletteLayout.Edge n)) : List (Fin n) :=
  (List.finRange n).filter (retained es)

theorem labels_nodup {n : Nat} (es : List (PaletteLayout.Edge n)) : (labels es).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem live_member {n : Nat} (es : List (PaletteLayout.Edge n)) (v : Fin n) (h : 3≤v.val) : v∈labels es := by
  simp [labels,retained,h]

theorem endpoint_member {n : Nat} (es : List (PaletteLayout.Edge n)) (e : PaletteLayout.Edge n) (present : e∈es)
    (v : Fin n) (point : v=e.lo ∨ v=e.hi) : v∈labels es := by
  refine List.mem_filter.mpr ⟨List.mem_finRange _,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
  exact List.any_eq_true.mpr ⟨e,present,by rcases point with rfl|rfl <;> simp⟩

def rank {n : Nat} (es : List (PaletteLayout.Edge n)) (v : Fin n) (h : v∈labels es) : Fin (labels es).length :=
  ⟨(labels es).idxOf v,List.idxOf_lt_length_of_mem h⟩

def unrank {n : Nat} (es : List (PaletteLayout.Edge n)) (i : Fin (labels es).length) : Fin n := (labels es).get i

@[simp] theorem unrank_rank {n : Nat} (es : List (PaletteLayout.Edge n)) (v : Fin n) (h : v∈labels es) :
    unrank es (rank es v h)=v := List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

@[simp] theorem rank_unrank {n : Nat} (es : List (PaletteLayout.Edge n)) (i : Fin (labels es).length) :
    rank es (unrank es i) (List.get_mem _ _)=i :=
  Fin.ext ((labels_nodup es).idxOf_getElem i.val i.isLt)

def orient {n : Nat} (u v : Fin n) (h : u≠v) : PaletteLayout.Edge n :=
  if side : u.val<v.val then ⟨u,v,side⟩ else
    ⟨v,u,by have different : u.val≠v.val := fun eq => h (Fin.ext eq); omega⟩

theorem orient_proper {n : Nat} (u v : Fin n) (h : u≠v) (w : Fin n → Color) :
    w (orient u v h).lo≠w (orient u v h).hi ↔ w u≠w v := by
  unfold orient
  split
  · exact Iff.rfl
  · exact ne_comm

def renumber {n : Nat} (es : List (PaletteLayout.Edge n)) (e : PaletteLayout.Edge n) (h : e∈es) :
    PaletteLayout.Edge (labels es).length :=
  let a := rank es e.lo (endpoint_member es e h e.lo (Or.inl rfl))
  let b := rank es e.hi (endpoint_member es e h e.hi (Or.inr rfl))
  orient a b (by
    intro same
    have eq := congrArg (unrank es) same
    rw [unrank_rank,unrank_rank] at eq
    have lt := e.lt
    rw [eq] at lt
    exact (Nat.lt_irrefl _) lt)

def reduced {n : Nat} (es : List (PaletteLayout.Edge n)) : List (PaletteLayout.Edge (labels es).length) :=
  es.attach.map (fun x => renumber es x.val x.property)

def pair {n : Nat} (e : PaletteLayout.Edge n) : Fin n × Fin n := (e.lo,e.hi)

def earlier {n : Nat} (a b : Fin n × Fin n) : Bool :=
  decide (a.1.val<b.1.val ∨ a.1=b.1 ∧ a.2.val≤b.2.val)

private theorem nodup_dedup {A : Type} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,nodup_dedup (rest.filter fun b => !(b==a))⟩
    intro present
    have conflicting := (List.mem_filter.mp (List.mem_eraseDups.mp present)).2
    simp at conflicting
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def ordered {n : Nat} (es : List (PaletteLayout.Edge n)) : List (Fin n × Fin n) :=
  (es.map pair).eraseDups.mergeSort earlier

theorem ordered_member {n : Nat} (es : List (PaletteLayout.Edge n)) (e : Fin n × Fin n) :
    e∈ordered es ↔ ∃ k∈es,pair k=e := by
  unfold ordered
  rw [(List.mergeSort_perm _ _).mem_iff,List.mem_eraseDups,List.mem_map]

def graph {n : Nat} (es : List (PaletteLayout.Edge n)) : ColorTableBridge.Graph where
  n := n
  edges := ordered es
  forward e mem := by
    obtain ⟨k,_,rfl⟩ := (ordered_member es e).mp mem
    exact k.lt
  distinct := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_dedup _)

theorem graph_proper {n : Nat} (es : List (PaletteLayout.Edge n)) (w : Fin n → Color) :
    ColorTableBridge.proper (graph es) (fun i => (w i).val) ↔ proper es w := by
  constructor
  · intro proper e present eq
    exact proper (pair e) ((ordered_member es _).mpr ⟨e,present,rfl⟩) (congrArg Fin.val eq)
  · intro proper e present eq
    obtain ⟨k,seen,rfl⟩ := (ordered_member es e).mp present
    exact proper k seen (Fin.ext eq)

def fixedAt {n : Nat} (v : Fin n) : Option Color :=
  if h : v.val<3 then some ⟨v.val,h⟩ else none

def output {n : Nat} (es : List (PaletteLayout.Edge n)) : ColorTableBridge.Precolored :=
  ⟨graph (reduced es),fun i => fixedAt (unrank es i)⟩

def shrink {n : Nat} (es : List (PaletteLayout.Edge n)) (w : Fin n → Color) : Fin (labels es).length → Color :=
  fun i => w (unrank es i)

def restore {n : Nat} (es : List (PaletteLayout.Edge n)) (w : Fin (labels es).length → Color) (v : Fin n) : Color :=
  if h : v∈labels es then w (rank es v h) else ⟨v.val,by
    have bounds : ¬3≤v.val := fun h₀ => h (live_member es v h₀)
    omega⟩

@[simp] theorem restore_rank {n : Nat} (es : List (PaletteLayout.Edge n)) (w : Fin (labels es).length → Color)
    (v : Fin n) (h : v∈labels es) : restore es w v=w (rank es v h) := by
  simp [restore,h]

@[simp] theorem shrink_restore {n : Nat} (es : List (PaletteLayout.Edge n)) (w : Fin (labels es).length → Color) :
    shrink es (restore es w)=w := by
  funext i
  have seen : unrank es i∈labels es := List.get_mem _ _
  rw [shrink,restore_rank es w (unrank es i) seen,rank_unrank]

theorem restore_shrink {n : Nat} (es : List (PaletteLayout.Edge n)) (pins : 3≤n) (w : Fin n → Color)
    (fixed : ∀ i,w (anchor pins i)=i) : restore es (shrink es w)=w := by
  funext v
  by_cases seen : v∈labels es
  · rw [restore_rank es _ v seen,shrink,unrank_rank]
  · have fit : v.val<3 := by
      have no : ¬3≤v.val := fun h => seen (live_member es v h)
      omega
    have same : anchor pins ⟨v.val,fit⟩=v := Fin.ext rfl
    simp only [restore,dite_eq_right seen]
    rw [← fixed ⟨v.val,fit⟩,same]

theorem reduced_proper {n : Nat} (es : List (PaletteLayout.Edge n)) (w : Fin (labels es).length → Color) :
    proper (reduced es) w ↔ proper es (restore es w) := by
  have compare (e : PaletteLayout.Edge n) (present : e∈es) :
      w (renumber es e present).lo≠w (renumber es e present).hi ↔ restore es w e.lo≠restore es w e.hi := by
    unfold renumber
    dsimp only
    rw [restore_rank _ _ _ (endpoint_member es e present e.lo (Or.inl rfl)),
        restore_rank _ _ _ (endpoint_member es e present e.hi (Or.inr rfl))]
    exact orient_proper _ _ _ _
  constructor
  · intro passes e present
    exact (compare e present).mp (passes _ (List.mem_map.mpr ⟨⟨e,present⟩,List.mem_attach _ _,rfl⟩))
  · intro passes e present
    obtain ⟨⟨k,seen⟩,_,rfl⟩ := List.mem_map.mp present
    exact (compare k seen).mpr (passes k seen)

theorem fixed_iff {n : Nat} (es : List (PaletteLayout.Edge n)) (pins : 3≤n) (w : Fin (labels es).length → Color) :
    (∀ i c,(output es).fixed i=some c → w i=c) ↔ ∀ i,restore es w (anchor pins i)=i := by
  constructor
  · intro valid c
    by_cases h : anchor pins c∈labels es
    · rw [restore_rank _ _ _ h]
      apply valid
      change fixedAt (unrank es (rank es (anchor pins c) h))=some c
      rw [unrank_rank]
      simp [fixedAt,anchor,c.isLt]
    · rw [restore,dite_eq_right h]
      rfl
  · intro valid i c hc
    change Fin (labels es).length at i
    have eq : fixedAt (unrank es i)=some c := hc
    unfold fixedAt at eq
    split at eq
    · rename_i smaller
      have same : anchor pins c=unrank es i := Fin.ext (congrArg Fin.val (Option.some.inj eq)).symm
      have h := valid c
      have seen : unrank es i∈labels es := List.get_mem _ _
      rw [same,restore_rank es w (unrank es i) seen,rank_unrank] at h
      exact h
    · contradiction

theorem expanded_iff {n : Nat} (es : List (PaletteLayout.Edge n)) (pins : 3≤n) (w : Fin (labels es).length → Color) :
    ColorTableBridge.preAccepts (output es) (fun i => (w i).val) ↔ accepted pins es (restore es w) := by
  unfold ColorTableBridge.preAccepts accepted
  change ((∀ i,(w i).val<3 ∧ ∀ c,(output es).fixed i=some c → (w i).val=c.val) ∧
    ColorTableBridge.proper (graph (reduced es)) (fun i => (w i).val)) ↔ _
  rw [graph_proper,reduced_proper]
  apply and_congr_left'
  rw [← fixed_iff es pins w]
  constructor
  · exact fun got i c hc => Fin.ext ((got i).2 c hc)
  · exact fun got i => ⟨(w i).isLt,fun c hc => congrArg Fin.val (got i c hc)⟩

def witnesses {n : Nat} (es : List (PaletteLayout.Edge n)) (pins : 3≤n) :
    WitnessEquiv {w // accepted pins es w} (Solutions ColorTableBridge.precoloredProblem (output es)) where
  encode w := ⟨fun i => (shrink es w.val i).val,(expanded_iff es pins _).mpr (by
    rw [restore_shrink es pins _ w.property.1]; exact w.property)⟩
  decode w :=
    let restricted : Fin (labels es).length → Color := fun i => ⟨w.val i,(w.property.1 i).1⟩
    ⟨restore es restricted,(expanded_iff es pins restricted).mp w.property⟩
  decode_encode w := Subtype.ext (restore_shrink es pins _ w.property.1)
  encode_decode w := Subtype.ext (funext fun i => congrArg (fun f => (f i).val) (shrink_restore es _))

end NPFormal.PaletteTrim
