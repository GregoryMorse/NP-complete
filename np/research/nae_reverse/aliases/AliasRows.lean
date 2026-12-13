import AliasOrientation

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

def labels (p : Input) := (negatives p).filter (fun i => i.val != 0)

def index (p : Input) : Slots p.n (labels p).length where
  find i := if h : (labels p).idxOf i < (labels p).length
    then some ⟨(labels p).idxOf i,h⟩ else none
  owner j := (labels p)[j.val]
  agreement i j h := by
    split at h
    · rw [← Option.some.inj h]
      exact List.getElem_idxOf _
    · contradiction

def anchored {n : Nat} (l : Literal n) := l.index.val == 0
def anchorNeg {n : Nat} (l : Literal n) := anchored l && !l.positive

def wire {n r : Nat} (s : Slots n r) (l : Literal n) : Fin (n+r+4) :=
  if anchorNeg l then reference 1 else dense s l

theorem wire_eval (p : Input) (hn : 0 < p.n) (w : Fin (p.n+(labels p).length+4) → Bool)
    (h : Contract (index p) hn w) (t : Triple p.n) (mem : t ∈ (clean p).tape)
    (l : Literal p.n) (inRow : l ∈ t.literals) :
    w (wire (index p) l) = l.eval (decode w) := by
  unfold wire
  split
  · rename_i neg
    simp [anchorNeg,anchored] at neg
    have same : l.index = ⟨0,hn⟩ := Fin.ext neg.1
    simp only [Literal.eval,neg.2,same]
    exact h.1.2.1
  · rename_i ordinary
    apply dense_semantics _ _ _ h
    intro neg
    have live : l.index.val ≠ 0 := by simpa [anchorNeg,anchored,neg] using ordinary
    obtain ⟨j,hj⟩ := dense_covered p t mem l inRow neg
    have found : l.index ∈ negatives p := by
      have eq := (slots p).agreement _ _ hj
      rw [← eq]
      exact List.getElem_mem (l:=negatives p) (n:=j.val) j.isLt
    have hit := List.idxOf_lt_length_of_mem
      (show l.index ∈ labels p from List.mem_filter.mpr ⟨found,by simp [live]⟩)
    exact ⟨⟨_,hit⟩,by simp [index,hit]⟩

theorem wire_ne {n r : Nat} (s : Slots n r) (a b : Literal n) (diff : a.index ≠ b.index) :
    wire s a ≠ wire s b := by
  have ha := dense_low s a
  have hb := dense_low s b
  unfold wire
  split <;> split
  · rename_i x y
    simp [anchorNeg,anchored] at x y
    exact (diff (Fin.ext (x.1.trans y.1.symm))).elim
  · intro eq
    have v := congrArg Fin.val eq
    simp [reference] at v
    omega
  · intro eq
    have v := congrArg Fin.val eq
    simp [reference] at v
    omega
  · exact dense_distinct _ _ _ diff

def duplicate {n : Nat} (l : Literal n) : Fin 4 := if l.positive then 0 else 2

def body {n r : Nat} (s : Slots n r) : Shape n → List (Edge (n+r+4))
  | .unit => []
  | .wide t => [(wire s t.first,wire s t.second,wire s t.third)]
  | .binary a b =>
    let e := fun j => (wire s a,wire s b,reference (n:=n) (r:=r) j)
    if anchored a then [e (duplicate a)] else if anchored b then [e (duplicate b)]
    else [e 0,e 2]

def tape {n r : Nat} (s : Slots n r) (hn : 0 < n) (rows : List (Triple n)) :=
  (frame (r:=r) hn ++ bank s ++ rows.flatMap (fun t => body s (shape t))).map positive

theorem body_valid {n r : Nat} (s : Slots n r) (t : Triple n)
    (e : Edge (n+r+4)) (mem : e ∈ body s (shape t)) : Simple e := by
  have checked := shape_check t
  cases h : shape t with
  | unit => simp [h,body] at mem
  | binary a b =>
    rw [h] at checked mem
    have disjoint (l : Literal n) (j : Fin 4) (good : j = 0 ∨ j = 2) :
        wire s l ≠ reference j := by
      have low := dense_low s l
      intro eq
      have v := congrArg Fin.val eq
      unfold wire at v
      rcases good with rfl | rfl <;> split at v <;> simp [reference] at v <;> omega
    have ok (j : Fin 4) (hj : j = 0 ∨ j = 2) :
        Simple (wire s a,wire s b,reference j) :=
      ⟨wire_ne s a b checked,disjoint a j hj,disjoint b j hj⟩
    simp only [body] at mem
    split at mem
    · simp at mem
      exact mem.symm ▸ ok (duplicate a) (by unfold duplicate; split <;> simp)
    · split at mem
      · simp at mem
        exact mem.symm ▸ ok (duplicate b) (by unfold duplicate; split <;> simp)
      · simp at mem
        rcases mem with rfl | rfl <;> apply ok <;> simp
  | wide row =>
    rw [h] at checked mem
    simp [body] at mem
    subst e
    exact ⟨wire_ne _ _ _ checked.1,wire_ne _ _ _ checked.2.1,wire_ne _ _ _ checked.2.2⟩

theorem tape_positive {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n))
    (kind : Kind) (hp : kind.positive = true) (he : kind.exact = false) :
    kind.wellFormed ⟨n+r+4,tape slots hn rows⟩ = true := by
  apply positive_input_of_edges _ _ kind hp he
  intro e mem
  rcases List.mem_append.mp mem with headerAndBank | body
  · rcases List.mem_append.mp headerAndBank with header | bind
    · obtain ⟨p,h,rfl⟩ := List.mem_map.mp header
      exact image_simple _ (phase_injective hn) (phase_simple p h)
    · obtain ⟨j,_,localMem⟩ := List.mem_flatMap.mp bind
      have a : (original (r:=r) (slots.owner j)).val < n+r := by
        have := (slots.owner j).isLt
        simp [original]
        omega
      have b : (complement (n:=n) j).val < n+r := Nat.add_lt_add_left j.isLt n
      have ne : original (r:=r) (slots.owner j) ≠ complement j := by
        intro eq
        have v := congrArg Fin.val eq
        have x := (slots.owner j).isLt
        simp [original,complement] at v
        omega
      exact rel_simple _ _ ne a b e localMem
  · obtain ⟨t,_,next⟩ := List.mem_flatMap.mp body
    exact body_valid _ _ _ next

end NPFormal.NaeAliases
