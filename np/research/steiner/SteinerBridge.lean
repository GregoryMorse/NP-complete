import NPFormal.ExactCover.IndexedExactCover

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerBridge
open IndexedExactCover (column hits valid)
open FiniteRegions (card indicator mass)

/-- Every row has one root edge. Each true matrix entry gives one incidence edge. -/
inductive Edge (p : IndexedExactCover.Instance) where
  | root (r : Fin p.rows)
  | incidence (r : Fin p.rows) (e : Fin p.elements) (present : p.has r e = true)
  deriving DecidableEq

structure Network where
  cover : IndexedExactCover.Instance
  penalty : Nat
  budget : Nat

inductive Vertex (p : IndexedExactCover.Instance) where
  | root
  | row (r : Fin p.rows)
  | element (e : Fin p.elements)

def rowSize (p : IndexedExactCover.Instance) (r : Fin p.rows) : Nat :=
  card (List.finRange p.elements) (p.has r)

def incidence {p : IndexedExactCover.Instance} (w : Edge p → Bool)
    (r : Fin p.rows) (e : Fin p.elements) : Bool :=
  if h : p.has r e = true then w (.incidence r e h) else false

theorem incidence_present {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    {r : Fin p.rows} {e : Fin p.elements} (chosen : incidence w r e = true) :
    p.has r e = true := by
  by_cases h : p.has r e = true
  · exact h
  · simp [incidence, h] at chosen

def elementDegree {p : IndexedExactCover.Instance} (w : Edge p → Bool)
    (e : Fin p.elements) : Nat := card (List.finRange p.rows) (fun r => incidence w r e)

def incidenceCount {p : IndexedExactCover.Instance} (w : Edge p → Bool) : Nat :=
  mass (List.finRange p.elements) (elementDegree w)

def rootCost {p : IndexedExactCover.Instance} (w : Edge p → Bool) : Nat :=
  mass (List.finRange p.rows) (fun r => if w (.root r) then rowSize p r else 0)

def active {p : IndexedExactCover.Instance} (w : Edge p → Bool) (r : Fin p.rows) : Bool :=
  w (.root r) || (List.finRange p.elements).any (incidence w r)

/-- Paths start at the permanent root. A return to the root never helps reach a vertex. -/
inductive Reach {p : IndexedExactCover.Instance} (w : Edge p → Bool) : Vertex p → Prop where
  | root : Reach w .root
  | fromRoot {r : Fin p.rows} : w (.root r) = true → Reach w (.row r)
  | toElement {r : Fin p.rows} {e : Fin p.elements} :
      Reach w (.row r) → incidence w r e = true → Reach w (.element e)
  | toRow {r : Fin p.rows} {e : Fin p.elements} :
      Reach w (.element e) → incidence w r e = true → Reach w (.row r)

def connected {p : IndexedExactCover.Instance} (w : Edge p → Bool) : Prop :=
  (∀ e, Reach w (.element e)) ∧ (∀ r, active w r = true → Reach w (.row r))

/-- The chosen undirected edges span the terminals and active rows. In a finite
connected simple graph, acyclicity is equivalent to having one fewer edge than vertex. -/
def tree {p : IndexedExactCover.Instance} (w : Edge p → Bool) : Prop :=
  connected w ∧
    card (List.finRange p.rows) (fun r => w (.root r)) + incidenceCount w =
      card (List.finRange p.rows) (active w) + p.elements

def cost (q : Network) (w : Edge q.cover → Bool) : Nat :=
  rootCost w + incidenceCount w * q.penalty

def accepts (q : Network) (w : Edge q.cover → Bool) : Prop :=
  tree w ∧ cost q w ≤ q.budget

def problem : Problem where
  Instance := Network
  Witness q := Edge q.cover → Bool
  valid := accepts

def encode (p : IndexedExactCover.Instance) (w : Fin p.rows → Bool) : Edge p → Bool
  | .root r | .incidence r _ _ => w r

def decode {p : IndexedExactCover.Instance} (w : Edge p → Bool) (r : Fin p.rows) : Bool :=
  w (.root r)

theorem incidence_encode (p : IndexedExactCover.Instance) (w : Fin p.rows → Bool)
    (r : Fin p.rows) (e : Fin p.elements) :
    incidence (encode p w) r e = column p w e r := by
  cases h : p.has r e <;> simp [incidence, encode, column, h]

theorem rootCost_mass {p : IndexedExactCover.Instance} (w : Edge p → Bool) :
    rootCost w = mass (List.finRange p.elements) (hits p (decode w)) := by
  unfold rootCost
  calc
    _ = mass (List.finRange p.rows) (fun r =>
        mass (List.finRange p.elements) (fun e => indicator (column p (decode w) e r))) := by
      apply FiniteRegions.mass_congr
      intro r
      cases h : w (.root r)
      · simp [decode, column, h, indicator, FiniteRegions.mass_const]
      · simp [rowSize, decode, column, h, FiniteRegions.card_mass]
    _ = _ := by
      rw [FiniteRegions.mass_swap]
      apply FiniteRegions.mass_congr
      intro e
      exact (FiniteRegions.card_mass _ _).symm

theorem degree_positive {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    {e : Fin p.elements} (reachable : Reach w (.element e)) : 1 ≤ elementDegree w e := by
  cases reachable with
  | @toElement r _ on =>
    have present : r ∈ (List.finRange p.rows).filter (fun a => incidence w a e) :=
      List.mem_filter.mpr ⟨List.mem_finRange r, ‹incidence w r e = true›⟩
    exact List.length_pos_of_mem present

theorem row_mem_positive {p : IndexedExactCover.Instance} {r : Fin p.rows}
    {e : Fin p.elements} (present : p.has r e = true) : 0 < rowSize p r :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange e, present⟩)

theorem positive_root_from_path {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    {v : Vertex p} (path : Reach w v) :
    match v with
    | .root => True
    | .row r => w (.root r) = true ∨ ∃ a, w (.root a) = true ∧ 0 < rowSize p a
    | .element _ => ∃ a, w (.root a) = true ∧ 0 < rowSize p a := by
  induction path with
  | root => trivial
  | fromRoot h => exact Or.inl h
  | @toElement r e _ h ih =>
      exact ih.elim (fun root => ⟨r, root, row_mem_positive (incidence_present h)⟩) id
  | toRow _ _ ih => exact Or.inr ih

theorem rootCost_one_le {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    (h : ∃ a, w (.root a) = true ∧ 0 < rowSize p a) : 1 ≤ rootCost w := by
  obtain ⟨r, chosen, positive⟩ := h
  have lower := FiniteRegions.mass_le (List.finRange p.rows)
    (fun a => if a = r then 1 else 0)
    (fun a => if w (.root a) then rowSize p a else 0) (by
      intro a _
      by_cases same : a = r
      · subst a
        have : 1 ≤ rowSize p r := positive
        simpa [chosen] using this
      · simp [same])
  have one : mass (List.finRange p.rows) (fun a => if a = r then 1 else 0) = 1 := by
    rw [FiniteRegions.mass_congr _ _ (fun a => indicator (decide (a = r))) (by
      intro a
      by_cases same : a = r <;> simp [same, indicator])]
    rw [← FiniteRegions.card_mass]
    exact
      (IndexedExactCover.exact_column (bits := fun a => decide (a = r))).mpr
        ⟨⟨r, by simp⟩, fun a b ha hb => (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm⟩
  simpa [one, rootCost] using lower

private theorem all_one_of_sum {α : Type} (xs : List α) (f : α → Nat)
    (lower : ∀ a ∈ xs, 1 ≤ f a) (upper : mass xs f ≤ xs.length) :
    ∀ a ∈ xs, f a = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have tail : ∀ b ∈ xs, 1 ≤ f b := fun b hb => lower b (List.mem_cons_of_mem _ hb)
      have tailLower := FiniteRegions.mass_le xs (fun _ => 1) f tail
      rw [FiniteRegions.mass_const, Nat.one_mul] at tailLower
      have headLower := lower a (by simp)
      change f a + mass xs f ≤ xs.length + 1 at upper
      have head : f a = 1 := by omega
      intro b hb
      rcases List.mem_cons.mp hb with rfl | inTail
      · exact head
      · exact ih tail (by omega) b inTail

theorem tightDegrees {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    (join : connected w) (upper : incidenceCount w ≤ p.elements) :
    ∀ e, elementDegree w e = 1 := by
  intro e
  exact all_one_of_sum (List.finRange p.elements) (elementDegree w)
    (fun a _ => degree_positive (join.1 a)) (by simpa [incidenceCount] using upper) e (List.mem_finRange e)

theorem incidence_unique {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    (degree : ∀ e, elementDegree w e = 1) {r s : Fin p.rows} {e : Fin p.elements}
    (a : incidence w r e = true) (b : incidence w s e = true) : r = s :=
  ((IndexedExactCover.exact_column (bits := fun t => incidence w t e)).mp (degree e)).2 r s a b

theorem rooted_from_path {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    {v : Vertex p} (path : Reach w v) (degree : ∀ e, elementDegree w e = 1) :
    match v with
    | .root => True
    | .row r => w (.root r) = true
    | .element e => ∀ r, incidence w r e = true → w (.root r) = true := by
  induction path with
  | root => trivial
  | fromRoot h => exact h
  | @toElement r _ _ a ih =>
      intro s b
      simpa [incidence_unique degree a b] using ih
  | toRow _ h ih => exact ih _ h

theorem selected_root {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    (join : connected w) (degree : ∀ e, elementDegree w e = 1)
    {r : Fin p.rows} {e : Fin p.elements} (h : incidence w r e = true) : w (.root r) = true :=
  rooted_from_path (join.1 e) degree r h

theorem exact_of_tight {p : IndexedExactCover.Instance} {w : Edge p → Bool}
    (join : connected w) (upper : incidenceCount w ≤ p.elements) (rootUpper : rootCost w ≤ p.elements) :
    valid p (decode w) ∧ encode p (decode w) = w := by
  have degree := tightDegrees join upper
  have under : ∀ e, elementDegree w e ≤ hits p (decode w) e := by
    intro e
    have unique : ((List.finRange p.rows).filter (fun r => incidence w r e)).Nodup :=
      (List.nodup_finRange _).filter _
    apply unique.length_le_of_subset
    intro r hr
    have on := (List.mem_filter.mp hr).2
    exact List.mem_filter.mpr ⟨List.mem_finRange r, by
      simp [column, decode, incidence_present on, selected_root join degree on]⟩
  have good : ∀ e, hits p (decode w) e = 1 := by
    intro e
    exact all_one_of_sum (List.finRange p.elements) (hits p (decode w))
      (fun a _ => degree a ▸ under a) (by rwa [← rootCost_mass, List.length_finRange])
      e (List.mem_finRange e)
  refine ⟨good, ?_⟩
  funext edge
  cases edge with
  | root r => rfl
  | incidence r e present =>
      change w (.root r) = w (.incidence r e present)
      obtain ⟨s, hs⟩ := ((IndexedExactCover.exact_column (bits := fun t => incidence w t e)).mp
        (degree e)).1
      by_cases on : w (.root r) = true
      · have cover := ((IndexedExactCover.exact_column (bits := column p (decode w) e)).mp
          (good e)).2
        have same := cover r s
          (by simp [column, decode, present, on])
          (by simp [column, decode, incidence_present hs, selected_root join degree hs])
        subst s
        simpa [on, incidence, present] using hs.symm
      · cases hb : w (.incidence r e present)
        · cases ha : w (.root r) <;> simp_all
        · have selected : incidence w r e = true := by simp [incidence, present, hb]
          exact False.elim (on (selected_root join degree selected))

def withPenalty (p : IndexedExactCover.Instance) (c : Nat) : Network :=
  ⟨p, c, p.elements * (c + 1)⟩

theorem encode_accepts (p : IndexedExactCover.Instance) (c : Nat) (w : Fin p.rows → Bool)
    (good : valid p w) : accepts (withPenalty p c) (encode p w) := by
  have degree (e : Fin p.elements) : elementDegree (encode p w) e = 1 := by
    change ((List.finRange p.rows).filter (fun r => incidence (encode p w) r e)).length = 1
    rw [show (fun r => incidence (encode p w) r e) = column p w e from
      funext (fun r => incidence_encode p w r e)]
    exact good e
  have total : incidenceCount (encode p w) = p.elements := by
    unfold incidenceCount
    rw [FiniteRegions.mass_congr _ _ (fun _ => 1) degree]
    simp [FiniteRegions.mass_const]
  have roots : ∀ r, active (encode p w) r = w r := by
    intro r
    cases b : w r <;> simp [active, encode, b, incidence_encode, column, List.any_eq_true]
  have costRoot : rootCost (encode p w) = p.elements := by
    rw [rootCost_mass]
    change mass (List.finRange p.elements) (hits p w) = _
    rw [FiniteRegions.mass_congr _ _ (fun _ => 1) (fun e => good e)]
    simp [FiniteRegions.mass_const]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro e
    obtain ⟨r, chosen⟩ := ((IndexedExactCover.exact_column (bits := column p w e)).mp
      (good e)).1
    have root : w r = true := by
      cases hb : w r
      · simp [column, hb] at chosen
      · rfl
    exact Reach.toElement (Reach.fromRoot root)
      ((incidence_encode p w r e).trans chosen)
  · intro r hr
    exact Reach.fromRoot ((roots r).symm.trans hr)
  · change card (List.finRange p.rows) (fun r => w r) + incidenceCount (encode p w) =
      card (List.finRange p.rows) (active (encode p w)) + p.elements
    rw [total, funext roots]
  · simp [cost, costRoot, total, withPenalty, Nat.mul_add, Nat.add_comm]

/-- The incidence penalty may be as low as the number of elements. When at
least one element is reachable, some positive-weight root hook was bought. -/
theorem decode_accepts (p : IndexedExactCover.Instance) {c : Nat} (penalty : p.elements ≤ c)
    (w : Edge p → Bool) (good : accepts (withPenalty p c) w) :
    valid p (decode w) ∧ encode p (decode w) = w := by
  have join : connected (p := p) w := good.1.1
  have budget := good.2
  change rootCost w + incidenceCount w * c ≤ p.elements * (c + 1) at budget
  have incidenceUpper : incidenceCount w ≤ p.elements := by
    by_cases empty : p.elements = 0
    · have h : List.finRange p.elements = [] :=
        List.length_eq_zero_iff.mp (by simpa using empty)
      simp [incidenceCount, h, FiniteRegions.mass]
    · by_cases upper : incidenceCount w ≤ p.elements
      · exact upper
      let e : Fin p.elements := ⟨0, Nat.pos_of_ne_zero empty⟩
      have positive : 1 ≤ rootCost (p := p) w := rootCost_one_le (positive_root_from_path (join.1 e))
      have h : p.elements + 1 ≤ incidenceCount w := by omega
      have heavy := Nat.mul_le_mul_right c h
      simp only [Nat.add_mul, Nat.one_mul] at heavy
      simp only [Nat.mul_add, Nat.mul_one] at budget
      omega
  have incidenceLower : p.elements ≤ incidenceCount (p := p) w := by
    have lower := FiniteRegions.mass_le (List.finRange p.elements) (fun _ => 1)
      (elementDegree w) (fun e _ => degree_positive (join.1 e))
    simpa [incidenceCount, FiniteRegions.mass_const] using lower
  have count := Nat.le_antisymm incidenceUpper incidenceLower
  apply exact_of_tight (p := p) join incidenceUpper
  rw [count, Nat.mul_add, Nat.mul_one] at budget
  omega

def reductionAt (bump : Nat) : ParsimoniousReduction IndexedExactCover.problem problem where
  map p := withPenalty p (p.elements + bump)
  witnesses p := {
    encode := fun w => ⟨encode p w.val, encode_accepts p _ _ w.property⟩
    decode := fun w => ⟨decode w.val, (decode_accepts p (Nat.le_add_right _ _) _ w.property).1⟩
    decode_encode := fun _ => rfl
    encode_decode := fun w => Subtype.ext (decode_accepts p (Nat.le_add_right _ _) _ w.property).2 }

def registered := reductionAt 1
def compact := reductionAt 0

def rowEdges (p : IndexedExactCover.Instance) (r : Fin p.rows) : List (Edge p) :=
  (List.finRange p.elements).filterMap fun e =>
    if h : p.has r e = true then some (.incidence r e h) else none

/-- In the emitted tape, root edges precede all incidences, which are row sorted. -/
def edges (p : IndexedExactCover.Instance) : List (Edge p) :=
  (List.finRange p.rows).map Edge.root ++ (List.finRange p.rows).flatMap (rowEdges p)

def endpoints {p : IndexedExactCover.Instance} : Edge p → Nat × Nat
  | .root r => (0, 1 + r.val)
  | .incidence r e _ => (1 + r.val, 1 + p.rows + e.val)

def weight (q : Network) : Edge q.cover → Nat
  | .root r => rowSize q.cover r
  | .incidence _ _ _ => q.penalty

theorem rowEdges_length (p : IndexedExactCover.Instance) (r : Fin p.rows) :
    (rowEdges p r).length = rowSize p r := by
  unfold rowEdges rowSize card
  generalize List.finRange p.elements = es
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases h : p.has r e <;> simp [h, ih]

theorem edge_count (p : IndexedExactCover.Instance) :
    (edges p).length = p.rows + mass (List.finRange p.rows) (rowSize p) := by
  simp [edges, List.length_flatMap, mass, rowEdges_length]

theorem rowSize_le (p : IndexedExactCover.Instance) (r : Fin p.rows) : rowSize p r ≤ p.elements := by
  unfold rowSize card
  simpa using List.length_filter_le (p.has r) (List.finRange p.elements)

def maximumWeight (q : Network) : Nat :=
  if ∃ r e, q.cover.has r e = true then q.penalty else 0

theorem maxWeight_fits (p : IndexedExactCover.Instance) (c : Nat) (large : p.elements ≤ c)
    (edge : Edge p) : weight (withPenalty p c) edge ≤ maximumWeight (withPenalty p c) := by
  cases edge with
  | root r =>
      by_cases existsIncidence : ∃ a e, p.has a e = true
      · exact Nat.le_trans (rowSize_le p r) (by simpa [maximumWeight, withPenalty, existsIncidence] using large)
      · have zero : ∀ e, p.has r e = false := by
          intro e
          cases h : p.has r e
          · rfl
          · exact (existsIncidence ⟨r, e, h⟩).elim
        have empty : rowSize p r = 0 := by
          simp [rowSize, card, show p.has r = fun _ => false from funext zero]
        simp [weight, maximumWeight, withPenalty, existsIncidence, empty]
  | incidence r e on =>
      have existsIncidence : ∃ a b, p.has a b = true := ⟨r, e, on⟩
      simp [weight, maximumWeight, withPenalty, existsIncidence]

theorem field_minimum (p : IndexedExactCover.Instance) (c b : Nat)
    (positive : 0 < b) (fits : ∀ edge : Edge p, weight (withPenalty p c) edge < 2 ^ b) :
    BinaryWidths.width (maximumWeight (withPenalty p c)) ≤ b := by
  apply BinaryWidths.minimum _ _ positive
  by_cases seen : ∃ r e, p.has r e = true
  · obtain ⟨r, e, on⟩ := seen
    have h : ∃ a b, p.has a b = true := ⟨r, e, on⟩
    simpa [weight, maximumWeight, withPenalty, h] using fits (.incidence r e on)
  · simp [maximumWeight, withPenalty, seen, Nat.two_pow_pos]

theorem parameter_dominance (p : IndexedExactCover.Instance) {c : Nat} (large : p.elements ≤ c) :
    BinaryWidths.width (maximumWeight (withPenalty p p.elements)) ≤
      BinaryWidths.width (maximumWeight (withPenalty p c)) ∧
    BinaryWidths.width (withPenalty p p.elements).budget ≤
      BinaryWidths.width (withPenalty p c).budget := by
  have monotone {x y : Nat} (order : x ≤ y) : BinaryWidths.width x ≤ BinaryWidths.width y :=
    BinaryWidths.minimum x _ (BinaryWidths.positive y) (Nat.lt_of_le_of_lt order (BinaryWidths.fits y))
  constructor
  · apply monotone
    by_cases h : ∃ r e, p.has r e = true <;> simp [maximumWeight, withPenalty, h, large]
  · exact monotone (Nat.mul_le_mul_left _ (Nat.add_le_add_right large 1))

/-- A singleton row followed by a row containing the entire universe. -/
abbrev obstruction (n : Nat) : IndexedExactCover.Instance :=
  ⟨n + 1, 2, fun r e => decide (r.val = 1 ∨ e.val = 0)⟩

def extraTree (n : Nat) : Edge (obstruction n) → Bool
  | .root r => decide (r.val = 0)
  | .incidence _ _ _ => true

private theorem zero_card (n : Nat) :
    card (List.finRange (n + 1)) (fun e => decide (e.val = 0)) = 1 := by
  apply (IndexedExactCover.exact_column (bits := fun (e : Fin (n + 1)) => decide (e.val = 0))).mpr
  exact ⟨⟨⟨0, by omega⟩, rfl⟩, fun a b ha hb =>
    Fin.ext ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)⟩

private theorem extraIncidence (n : Nat) (r : Fin 2) (e : Fin (n + 1)) :
    incidence (extraTree n) r e = decide (r.val = 1 ∨ e.val = 0) := by
  unfold incidence
  split
  · rename_i h
    exact h.symm
  · rename_i h
    cases b : (obstruction n).has r e
    · exact b.symm
    · exact (h b).elim

private theorem extraDegree (n : Nat) (e : Fin (n + 1)) :
    elementDegree (extraTree n) e = 1 + indicator (decide (e.val = 0)) := by
  have pair : List.finRange 2 = [0, 1] := by decide
  unfold elementDegree
  change card (List.finRange 2) (fun r => incidence (extraTree n) r e) = _
  rw [pair]
  by_cases zero : e.val = 0 <;> simp [card, extraIncidence, zero, indicator]

private theorem extraCount (n : Nat) : incidenceCount (extraTree n) = n + 2 := by
  unfold incidenceCount
  change mass (List.finRange (n + 1)) (elementDegree (extraTree n)) = _
  rw [FiniteRegions.mass_congr _ _ _ (extraDegree n), FiniteRegions.mass_add,
    FiniteRegions.mass_const, List.length_finRange, Nat.one_mul, ← FiniteRegions.card_mass, zero_card]

private theorem extraRootCost (n : Nat) : rootCost (extraTree n) = 1 := by
  have pair : List.finRange 2 = [0, 1] := by decide
  unfold rootCost
  change mass (List.finRange 2) (fun r => if extraTree n (.root r) then rowSize (obstruction n) r else 0) = _
  rw [pair]
  simp [mass, extraTree]
  exact zero_card n

private theorem extraReaches (n : Nat) :
    ∀ e : Fin (n + 1), Reach (extraTree n) (.element e) := by
  let origin : Fin (n + 1) := ⟨0, by omega⟩
  have fromOrigin : Reach (extraTree n) (.element origin) :=
    Reach.toElement (r := 0) (Reach.fromRoot rfl) (by rw [extraIncidence]; simp [origin])
  intro e
  have hub := Reach.toRow (r := 1) fromOrigin (by rw [extraIncidence]; simp)
  exact Reach.toElement hub (by rw [extraIncidence]; simp)

private theorem extraActive (n : Nat) (r : Fin 2) : active (extraTree n) r = true := by
  let origin : Fin (n + 1) := ⟨0, by omega⟩
  have hit : incidence (extraTree n) r origin = true := by rw [extraIncidence]; simp [origin]
  have seen : ((List.finRange (n + 1)).any (incidence (extraTree n) r)) = true :=
    List.any_eq_true.mpr ⟨origin, List.mem_finRange origin, hit⟩
  change (extraTree n (.root r) || ((List.finRange (n + 1)).any (incidence (extraTree n) r))) = true
  simp [seen]

private theorem extraIsTree (n : Nat) : tree (extraTree n) := by
  refine ⟨⟨extraReaches n, ?_⟩, ?_⟩
  · intro r _
    let e : Fin (n + 1) := ⟨0, by omega⟩
    have hit : incidence (extraTree n) r e = true := by rw [extraIncidence]; simp [e]
    exact Reach.toRow (extraReaches n _) hit
  · have pair : List.finRange 2 = [0, 1] := by decide
    change card (List.finRange 2) (fun r => extraTree n (.root r)) + incidenceCount (extraTree n) =
      card (List.finRange 2) (active (extraTree n)) + (n + 1)
    rw [extraCount, pair]
    rw [show active (extraTree n) = fun _ => true from funext (extraActive n)]
    simp [card, extraTree, Nat.add_comm]
    omega

theorem smaller_penalty_extra_witness (n c : Nat) (small : c < n + 1) :
    accepts (withPenalty (obstruction n) c) (extraTree n) ∧
      ∀ w, encode (obstruction n) w ≠ extraTree n := by
  constructor
  · refine ⟨extraIsTree n, ?_⟩
    change rootCost (extraTree n) + incidenceCount (extraTree n) * c ≤ (n + 1) * (c + 1)
    rw [extraRootCost, extraCount, Nat.mul_add, Nat.mul_one]
    have arithmetic : (n + 2) * c = (n + 1) * c + c := by
      simpa only [Nat.one_mul] using Nat.add_mul (n + 1) 1 c
    rw [arithmetic]
    omega
  · intro w same
    let e : Fin (n + 1) := ⟨0, by omega⟩
    have present : (obstruction n).has 1 e = true := by simp [obstruction]
    have off : w 1 = false := congrFun same (.root 1)
    have on : w 1 = true := congrFun same (.incidence 1 e present)
    simp [off] at on

end NPFormal.SteinerBridge
