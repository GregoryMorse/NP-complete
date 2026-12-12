import SteinerBridge

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SingleElementFibers
open SteinerBridge
open FiniteRegions (card indicator mass)

abbrev cover (t : Nat) (nonempty : Fin t → Bool) : IndexedExactCover.Instance :=
  ⟨1, t, fun r _ => nonempty r⟩

abbrev singleton : Fin 1 := 0

variable {t : Nat} {nonempty : Fin t → Bool}

private theorem incidenceSource (w : Edge (cover t nonempty) → Bool) (r : Fin t)
    (h : incidence w r singleton = true) : nonempty r = true :=
  incidence_present h

private theorem rootCost_card (w : Edge (cover t nonempty) → Bool) :
    rootCost w = card (List.finRange t) (fun r => nonempty r && w (.root r)) := by
  have pair : List.finRange 1 = [singleton] := by decide
  rw [rootCost_mass]
  change mass (List.finRange 1) (IndexedExactCover.hits (cover t nonempty) (decode w)) = _
  rw [pair]
  rfl

private def hook (w : Edge (cover t nonempty) → Bool) (r : Fin t) : Prop :=
  w (.root r) = true ∧ incidence w r singleton = true

private theorem hook_from_path (w : Edge (cover t nonempty) → Bool)
    {v : Vertex (cover t nonempty)} (path : Reach w v) :
    match v with
    | .root => True
    | .row r => w (.root r) = true ∨ ∃ a, hook w a
    | .element _ => ∃ a, hook w a := by
  induction path with
  | root => trivial
  | fromRoot h => exact Or.inl h
  | @toElement r e _ hit ih =>
      have same : e = singleton := Subsingleton.elim _ _
      exact ih.elim (fun root => ⟨r, root, same ▸ hit⟩) id
  | toRow _ _ ih => exact Or.inr ih

private theorem active_eq (w : Edge (cover t nonempty) → Bool) (r : Fin t) :
    active w r = (w (.root r) || incidence w r singleton) := by
  have pair : List.finRange 1 = [singleton] := by decide
  change (w (.root r) || (List.finRange 1).any (incidence w r)) = _
  rw [pair]
  simp

private theorem tree_size (w : Edge (cover t nonempty) → Bool)
    (one : card (List.finRange t) (fun r => w (.root r) && incidence w r singleton) = 1) :
    card (List.finRange t) (fun r => w (.root r)) + incidenceCount w =
      card (List.finRange t) (active w) + 1 := by
  have pair : List.finRange 1 = [singleton] := by decide
  have count : incidenceCount w = card (List.finRange t) (fun r => incidence w r singleton) := by
    unfold incidenceCount
    change mass (List.finRange 1) (elementDegree w) = _
    rw [pair]
    rfl
  rw [count, ← one]
  change _ = card (List.finRange t) (active w) + _
  simp only [FiniteRegions.card_mass, ← FiniteRegions.mass_add]
  apply FiniteRegions.mass_congr
  intro r
  rw [active_eq]
  cases a : w (.root r) <;> cases b : incidence w r singleton <;> rfl

theorem accepts_iff (w : Edge (cover t nonempty) → Bool) :
    accepts (withPenalty (cover t nonempty) 0) w ↔
      IndexedExactCover.valid (cover t nonempty) (decode w) ∧ ∃ r, hook w r := by
  constructor
  · intro good
    obtain ⟨r, root, incidenceOn⟩ := hook_from_path w (good.1.1.1 singleton)
    have lower : 1 ≤ rootCost w := rootCost_one_le
      ⟨r, root, row_mem_positive (incidence_present incidenceOn)⟩
    have upper := good.2
    change rootCost w + incidenceCount w * 0 ≤ 1 at upper
    refine ⟨?_, ⟨r, root, incidenceOn⟩⟩
    intro e
    have eq := Nat.le_antisymm (by omega : rootCost w ≤ 1) lower
    rw [rootCost_card] at eq
    exact eq
  · rintro ⟨good, r, root, incidenceOn⟩
    have roots := (IndexedExactCover.exact_column
      (bits := fun a => nonempty a && w (.root a))).mp (good singleton)
    have only : ∀ a, w (.root a) && incidence w a singleton = true → a = r := by
      intro a h
      have b : w (.root a) = true ∧ incidence w a singleton = true := by
        simpa [Bool.and_eq_true] using h
      exact roots.2 a r (by simp [incidenceSource w a b.2, b.1])
        (by simp [incidenceSource w r incidenceOn, root])
    have count : card (List.finRange t) (fun a => w (.root a) && incidence w a singleton) = 1 :=
      (IndexedExactCover.exact_column (bits := fun a => w (.root a) && incidence w a singleton)).mpr
        ⟨⟨r, by simp [root, incidenceOn]⟩, fun a b ha hb => (only a ha).trans (only b hb).symm⟩
    have reached : Reach w (.element singleton) := Reach.toElement (Reach.fromRoot root) incidenceOn
    change tree (p := cover t nonempty) w ∧ rootCost w + incidenceCount w * 0 ≤ 1
    refine ⟨⟨⟨fun e => (Subsingleton.elim singleton e) ▸ reached, ?_⟩, tree_size w count⟩, ?_⟩
    · intro a ha
      change active w (a : Fin t) = true at ha
      rw [active_eq] at ha
      cases hb : w (.root a)
      · exact Reach.toRow reached (by simpa [hb] using ha)
      · exact Reach.fromRoot hb
    · have h := good singleton
      change rootCost w + incidenceCount w * 0 ≤ 1
      rw [rootCost_card]
      exact Nat.le_of_eq h

def nonemptyCount (nonempty : Fin t → Bool) : Nat := card (List.finRange t) nonempty

def tagRows (nonempty root : Fin t → Bool) : List (Fin t) :=
  (List.finRange t).filter (fun r => nonempty r && !root r)

theorem tagRows_length (nonempty root : Fin t → Bool)
    (good : IndexedExactCover.valid (cover t nonempty) root) :
    (tagRows nonempty root).length = nonemptyCount nonempty - 1 := by
  have one : card (List.finRange t) (fun r => nonempty r && root r) = 1 := good singleton
  have partition :
      card (List.finRange t) (fun r => nonempty r && root r) +
        (tagRows nonempty root).length = nonemptyCount nonempty := by
    change card (List.finRange t) (fun r => nonempty r && root r) +
      card (List.finRange t) (fun r => nonempty r && !root r) = card (List.finRange t) nonempty
    simp only [FiniteRegions.card_mass, ← FiniteRegions.mass_add]
    apply FiniteRegions.mass_congr
    intro r
    cases a : nonempty r <;> cases b : root r <;> rfl
  omega

def Source (t : Nat) (nonempty : Fin t → Bool) : Type :=
  Solutions IndexedExactCover.problem (cover t nonempty)

def Target (t : Nat) (nonempty : Fin t → Bool) : Type :=
  Solutions problem (withPenalty (cover t nonempty) 0)

abbrev TagWord (nonempty : Fin t → Bool) := Fin (nonemptyCount nonempty - 1) → Bool

def sourceOf (tree : Target t nonempty) : Source t nonempty :=
  ⟨decode tree.val, ((accepts_iff tree.val).mp tree.property).1⟩

private def rowsOf (src : Source t nonempty) := tagRows nonempty src.val

private def rowAt (src : Source t nonempty) (i : Fin (nonemptyCount nonempty - 1)) : Fin t :=
  (rowsOf src).get (Fin.cast (tagRows_length nonempty src.val src.property).symm i)

private theorem rowAt_mem (src : Source t nonempty) (i : Fin (nonemptyCount nonempty - 1)) :
    rowAt src i ∈ rowsOf src := List.get_mem _ _

private def rowIndex (src : Source t nonempty) (r : Fin t) (h : r ∈ rowsOf src) :
    Fin (nonemptyCount nonempty - 1) :=
  Fin.cast (tagRows_length nonempty src.val src.property)
    ⟨(rowsOf src).idxOf r, List.idxOf_lt_length_of_mem h⟩

private theorem rowAt_index (src : Source t nonempty) (r : Fin t) (h : r ∈ rowsOf src) :
    rowAt src (rowIndex src r h) = r := by
  unfold rowAt rowIndex
  exact List.getElem_idxOf _

private theorem rowIndex_at (src : Source t nonempty) (i : Fin (nonemptyCount nonempty - 1)) :
    rowIndex src (rowAt src i) (rowAt_mem src i) = i := by
  apply Fin.ext
  unfold rowIndex rowAt
  have nodup : (rowsOf src).Nodup := (List.nodup_finRange _).filter _
  exact nodup.idxOf_getElem i.val (by
    change i.val < (tagRows nonempty src.val).length
    rw [tagRows_length _ _ src.property]
    exact i.isLt)

private theorem tagRow (src : Source t nonempty) (r : Fin t) (present : nonempty r = true)
    (free : src.val r = false) : r ∈ rowsOf src :=
  List.mem_filter.mpr ⟨List.mem_finRange r, by simp [present, free]⟩

private theorem tagRow_free (src : Source t nonempty) (r : Fin t) (h : r ∈ rowsOf src) :
    src.val r = false := by
  have b := (List.mem_filter.mp h).2
  cases on : src.val r <;> simp_all

private def pack (src : Source t nonempty) (tag : TagWord nonempty) :
    Edge (cover t nonempty) → Bool
  | .root r => src.val r
  | .incidence r _ present =>
      if free : src.val r = false then tag (rowIndex src r (tagRow src r present free)) else true

private theorem pack_good (src : Source t nonempty) (tag : TagWord nonempty) :
    accepts (withPenalty (cover t nonempty) 0) (pack src tag) := by
  apply (accepts_iff _).mpr
  refine ⟨src.property, ?_⟩
  obtain ⟨r, chosen⟩ :=
    ((IndexedExactCover.exact_column (bits := fun a => nonempty a && src.val a)).mp
      (src.property singleton)).1
  have a : nonempty r = true ∧ src.val r = true := by simpa [Bool.and_eq_true] using chosen
  exact ⟨r, a.2, by simp [incidence, pack, a.1, a.2]⟩

def lift (src : Source t nonempty) (tag : TagWord nonempty) : Target t nonempty :=
  ⟨pack src tag, pack_good src tag⟩

def tagsOf (tree : Target t nonempty) : TagWord nonempty :=
  fun i => incidence tree.val (rowAt (sourceOf tree) i) singleton

@[simp] theorem sourceOf_lift (src : Source t nonempty) (tag : TagWord nonempty) :
    sourceOf (lift src tag) = src := rfl

@[simp] theorem tagsOf_lift (src : Source t nonempty) (tag : TagWord nonempty) :
    tagsOf (lift src tag) = tag := by
  funext i
  change incidence (pack src tag) (rowAt src i) singleton = tag i
  let r := rowAt src i
  have member : r ∈ rowsOf src := rowAt_mem src i
  have chosen := (List.mem_filter.mp member).2
  have present : nonempty r = true := by
    cases h : nonempty r <;> simp_all
  have free := tagRow_free src r member
  change incidence (pack src tag) r singleton = _
  rw [incidence, dite_eq_left present, pack, dite_eq_left free]
  exact congrArg tag (rowIndex_at src i)

@[simp] theorem lift_sourceOf (tree : Target t nonempty) :
    lift (sourceOf tree) (tagsOf tree) = tree := by
  apply Subtype.ext
  change pack (sourceOf tree) (tagsOf tree) = tree.val
  funext edge
  cases edge with
  | root r => rfl
  | incidence r e present =>
    have same : e = singleton := Subsingleton.elim _ _
    subst e
    let w : Edge (cover t nonempty) → Bool := tree.val
    change pack (sourceOf tree) (tagsOf tree) (.incidence r singleton present) = w (.incidence r singleton present)
    rw [pack]
    by_cases free : (sourceOf tree).val r = false
    · rw [dite_eq_left free]
      change incidence w (rowAt (sourceOf tree) (rowIndex (sourceOf tree) r
        (tagRow (sourceOf tree) r present free))) singleton = _
      rw [rowAt_index (sourceOf tree) r (tagRow (sourceOf tree) r present free)]
      rw [incidence, dite_eq_left present]
    · rw [dite_eq_right free]
      have selected : tree.val (.root r) = true := by
        change ¬tree.val (.root r) = false at free
        cases h : tree.val (.root r) <;> simp_all
      obtain ⟨r', root, chosen⟩ := ((accepts_iff _).mp tree.property).2
      have unique := ((IndexedExactCover.exact_column
        (bits := fun a => nonempty a && tree.val (.root a))).mp ((sourceOf tree).property singleton)).2
      have a : nonempty r = true := present
      have b : nonempty r' = true := incidence_present chosen
      have aOn : (nonempty r && tree.val (.root r)) = true := by rw [a, selected]; rfl
      have bOn : (nonempty r' && w (.root r')) = true := by
        have h : w (.root r') = true := root
        rw [b, h]
        rfl
      have same := unique r r' aOn bOn
      subst r'
      change incidence w r singleton = true at chosen
      rw [incidence, dite_eq_left present] at chosen
      exact chosen.symm

def factor (nonempty : Fin t → Bool) : Nat := 2 ^ (nonemptyCount nonempty - 1)

def productWords (t : Nat) (nonempty : Fin t → Bool) :
    WitnessEquiv (Target t nonempty) (Source t nonempty × TagWord nonempty) where
  encode tree := (sourceOf tree, tagsOf tree)
  decode pair := lift pair.1 pair.2
  decode_encode := lift_sourceOf
  encode_decode pair := Prod.ext (sourceOf_lift pair.1 pair.2) (tagsOf_lift pair.1 pair.2)

def productTags (t : Nat) (nonempty : Fin t → Bool) :
    WitnessEquiv (Target t nonempty) (Source t nonempty × Fin (factor nonempty)) :=
  (productWords t nonempty).trans
    ((WitnessEquiv.refl _).product (BitCodes.equivalence (nonemptyCount nonempty - 1)))

structure Profile where
  rows : Nat
  nonempty : Fin rows → Bool

def sourceProblem : Problem where
  Instance := Profile
  Witness p := Fin p.rows → Bool
  valid p := IndexedExactCover.valid (cover p.rows p.nonempty)

def reduction : UniformReduction sourceProblem problem where
  map p := withPenalty (cover p.rows p.nonempty) 0
  factor p := factor p.nonempty
  positive _ := Nat.two_pow_pos _
  witnesses p := productTags p.rows p.nonempty

theorem strict_factor (nonempty : Fin t → Bool) (many : 2 ≤ nonemptyCount nonempty) :
    1 < factor nonempty :=
  Nat.one_lt_two_pow (by omega)

theorem one_bit_fields (nonempty : Fin t → Bool) :
    (withPenalty (cover t nonempty) 0).budget = 1 ∧
      ∀ e : Edge (cover t nonempty), weight (withPenalty (cover t nonempty) 0) e < 2 ^ 1 := by
  constructor
  · rfl
  · intro edge
    cases edge with
    | root r =>
        change rowSize (cover t nonempty) r < 2
        have h : rowSize (cover t nonempty) r ≤ 1 := rowSize_le (cover t nonempty) r
        omega
    | incidence r e on =>
        change 0 < 2 ^ 1
        decide

theorem zero_budget_impossible (nonempty : Fin t → Bool) (penalty : Nat)
    (w : Edge (cover t nonempty) → Bool) : ¬accepts ⟨cover t nonempty, penalty, 0⟩ w := by
  intro good
  have root := rootCost_one_le (positive_root_from_path (good.1.1.1 singleton))
  have budget := good.2
  change rootCost w + incidenceCount w * penalty ≤ 0 at budget
  have h : 1 ≤ rootCost w := root
  omega

end NPFormal.SingleElementFibers
