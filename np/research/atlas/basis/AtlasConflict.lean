import NPFormal.CSP.StarTupleBounds
import NPFormal.PalomarBridge
import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasConflict
open FirstTrueStar

/-- Charge each obligation to a distinct output row. A row can discharge
    at most one obligation. Other rows, including duplicates, may be free. -/
theorem charge {α β : Type} (hits : α → β → Prop) (price : β → Nat) (floor : Nat)
    (xs : List α) (ys : List β) (distinct : xs.Nodup)
    (cover : ∀ a ∈ xs, ∃ b ∈ ys, hits a b)
    (unique : ∀ a c b, hits a b → hits c b → a = c)
    (cost : ∀ a b, hits a b → floor ≤ price b) :
    xs.length * floor ≤ (ys.map price).sum := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨unused, tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨b, hb, hit⟩ := cover a List.mem_cons_self
    have remain := ih (ys.erase b) tail (by
      intro c hc
      obtain ⟨d, hd, ok⟩ := cover c (List.mem_cons_of_mem _ hc)
      have ne : d ≠ b := by
        intro same
        subst d
        exact unused ((unique c a b ok hit) ▸ hc)
      exact ⟨d,(List.mem_erase_of_ne ne).mpr hd,ok⟩)
    have sums : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
      intro l r e
      induction e with
      | nil => rfl
      | cons _ _ h => simp [h]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ h k => exact h.trans k
    rw [sums ((List.perm_cons_erase hb).map price), List.map_cons, List.sum_cons,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (cost a b hit) remain

variable {n : Nat}
abbrev Edge (n : Nat) := StrictPair n
abbrev Row (n : Nat) := List (Literal n)
abbrev Word (n : Nat) := Fin n → Bool

def legal (edges : List (Edge n)) (w : Word n) : Prop :=
  ∀ e ∈ edges, w e.val.1 = false ∨ w e.val.2 = false

def row (e : Edge n) : Row n := [⟨e.val.1,false⟩, ⟨e.val.2,false⟩]
def clauses (edges : List (Edge n)) := edges.map row

def holds (cs : List (Row n)) (w : Word n) := (CNF.mk n cs).Satisfied w

theorem holds_iff (cs : List (Row n)) (w : Word n) :
    holds cs w ↔ ∀ r ∈ cs, ∃ l ∈ r, l.eval w = true := by
  rw [holds, PalomarBridge.satisfied_iff_all]
  simp only [List.all_eq_true, List.any_eq_true]

theorem correct (edges : List (Edge n)) (w : Word n) :
    holds (clauses edges) w ↔ legal edges w := by
  rw [holds_iff]
  have one (e : Edge n) : (∃ l ∈ row e, l.eval w = true) ↔
      (w e.val.1 = false ∨ w e.val.2 = false) := by
    simp [row,Literal.eval]
  constructor
  · intro h e he
    exact (one e).mp (h (row e) (List.mem_map.mpr ⟨e,he,rfl⟩))
  · intro h c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    exact (one e).mpr (h e he)

def problem (k : Nat) : Problem where
  Instance := List (Edge k)
  Witness _ := Word k
  valid := legal

def compile (k : Nat) : ParsimoniousReduction (problem k) NumericRoutes.threeSatProblem where
  map edges := ⟨⟨k,clauses edges⟩,by
    intro r hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.le_succ 2⟩
  witnesses edges := (WitnessEquiv.refl _).restrict _ _ (fun w => (correct edges w).symm)

theorem counts (edges : List (Edge n))
    [BEq (Solutions satProblem ⟨n,clauses edges⟩)] [LawfulBEq (Solutions satProblem ⟨n,clauses edges⟩)]
    (src : Enumeration (Solutions (problem n) edges))
    (dst : Enumeration (Solutions satProblem ⟨n,clauses edges⟩)) :
    src.values.length = dst.values.length :=
  witness_count_eq (B := Solutions satProblem ⟨n,clauses edges⟩) ((compile n).witnesses edges) src dst

def singletonWord (v : Fin n) : Word n := fun i => decide (i = v)
def pairWord (e : Edge n) : Word n := fun i => decide (i = e.val.1 ∨ i = e.val.2)

theorem one_legal (edges : List (Edge n)) (v : Fin n) : legal edges (singletonWord v) := by
  intro e _
  have lt := e.property
  simp only [singletonWord, decide_eq_false_iff_not]
  omega

def rejects (e : Edge n) (r : Row n) := ∀ l ∈ r, l.eval (pairWord e) = false
def charged (e : Edge n) (r : Row n) := rejects e r ∧ row e ⊆ r

/-- A clause separating a pair from either singleton must contain the
    negation of the bit removed from the pair. -/
theorem forced (e : Edge n) (r : Row n) (bad : rejects e r)
    (good : ∀ v, ∃ l ∈ r, l.eval (singletonWord v) = true) : row e ⊆ r := by
  have force (a b : Fin n) (spec : ∀ i, i = e.val.1 ∨ i = e.val.2 ↔ i = a ∨ i = b) :
      Literal.mk a false ∈ r := by
    obtain ⟨⟨i,sign⟩,mem,ok⟩ := good b
    have fail := bad _ mem
    cases sign <;> simp [Literal.eval,pairWord,singletonWord,spec] at ok fail
    · have h : i = a := Classical.byContradiction (fun h => ok (fail h))
      exact h ▸ mem
    · exact False.elim (fail.2 ok)
  intro l mem
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact force _ _ (fun _ => Iff.rfl)
  · exact force _ _ (fun _ => or_comm)

theorem unique (e f : Edge n) (r : Row n) (he : charged e r) (hf : charged f r) : e = f := by
  have l := hf.1 _ (he.2 (List.mem_cons_self))
  have h := hf.1 _ (he.2 (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Literal.eval,pairWord] at l h
  have p := e.property
  have q := f.property
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

theorem cost (e : Edge n) (r : Row n) (he : charged e r) : 2 ≤ r.length := by
  have clean : (row e).Nodup := by
    have h := e.property
    simp [row]
    omega
  exact clean.length_le_of_subset he.2

/-- No width restriction, no repeated-edge charge, and no subsumption
    hypothesis on the competing formula. Only the original variables exist. -/
theorem minimum (edges : List (Edge n)) (distinct : edges.Nodup)
    (cs : List (Row n)) (same : ∀ w, holds cs w ↔ legal edges w) :
    edges.length ≤ cs.length ∧ edges.length*2 ≤ (cs.map List.length).sum := by
  have cover : ∀ e ∈ edges, ∃ r ∈ cs, charged e r := by
    intro e mem
    have no : ¬ holds cs (pairWord e) := by
      intro accepts
      have fail := (same _).mp accepts e mem
      simp [pairWord] at fail
    rw [holds_iff] at no
    obtain ⟨r,reject⟩ := Classical.not_forall.mp no
    have hr : r ∈ cs := by
      apply Classical.byContradiction
      intro absent
      exact reject (fun h => False.elim (absent h))
    have bad : rejects e r := by
      intro l hl
      cases h : l.eval (pairWord e)
      · rfl
      · exact False.elim (reject (fun _ => ⟨l,hl,h⟩))
    exact ⟨r, hr, bad, forced e r bad (fun v =>
      (holds_iff _ _).mp ((same _).mpr (one_legal edges v)) r hr)⟩
  have ones : ∀ xs : List (Row n), (xs.map (fun _ => 1 : Row n → Nat)).sum = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih,Nat.add_comm]
  have count := charge charged (fun _ => 1) 1 edges cs distinct cover unique (by intros; exact Nat.le_refl _)
  rw [Nat.mul_one,ones] at count
  exact ⟨count,charge charged List.length 2 edges cs distinct cover unique cost⟩

theorem attained (edges : List (Edge n)) :
    (clauses edges).length = edges.length ∧
    ((clauses edges).map List.length).sum = edges.length*2 := by
  constructor
  · exact List.length_map row
  · induction edges with
    | nil => rfl
    | cons _ _ h =>
      simp only [clauses,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      rw [h,Nat.add_comm]
      rfl

def allEdges (n : Nat) := (strictPairs n).values

def atMostOne (w : Word n) := ∀ i j, w i = true → w j = true → i = j

theorem amo (w : Word n) : legal (allEdges n) w ↔ atMostOne w := by
  constructor
  · intro h i j wi wj
    have notBoth (a b : Fin n) (ha : w a = true) (hb : w b = true) (lt : a.val < b.val) : False := by
      let e : Edge n := ⟨(a,b),lt⟩
      rcases h e ((strictPairs n).complete e) with l|r
      · exact Bool.noConfusion (ha.symm.trans l)
      · exact Bool.noConfusion (hb.symm.trans r)
    exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (notBoth j i wj wi))
      (Nat.le_of_not_gt (notBoth i j wi wj)))
  · intro h e _
    have lt := e.property
    cases l : w e.val.1 <;> cases r : w e.val.2 <;> simp
    have eq := h _ _ l r
    omega

theorem amo_minimum (cs : List (Row n)) (same : ∀ w, holds cs w ↔ atMostOne w) :
    n*(n-1)/2 ≤ cs.length ∧ n*(n-1)/2*2 ≤ (cs.map List.length).sum := by
  rw [← strictPairs_length]
  exact minimum (allEdges n) (strictPairs n).nodup cs (fun w => (same w).trans (amo w).symm)

end NPFormal.AtlasConflict
