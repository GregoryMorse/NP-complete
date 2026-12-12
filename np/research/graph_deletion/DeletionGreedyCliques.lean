import DeletionCliqueBudget
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionGreedyCliques
open TightCoverBudget (Edges)
open DeletionCliqueBudget (adjacent cliques)

def fits {V : Type} (edge : V → V → Bool) (v : V) (block : List V) : Bool :=
  block.all (edge v)

def word {n : Nat} : List (Fin n) → Nat
  | [] => 0
  | v :: tail => 2^v.val ||| word tail

theorem word_bits {n : Nat} (block : List (Fin n)) (i : Nat) :
    (word block).testBit i = true ↔ ∃ v ∈ block, v.val = i := by
  induction block with
  | nil => simp [word]
  | cons v tail ih =>
    simp only [word, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih]
    constructor
    · rintro (eq | ⟨u, member, eq⟩)
      · exact ⟨v, List.mem_cons_self, eq⟩
      · exact ⟨u, List.mem_cons_of_mem _ member, eq⟩
    · rintro ⟨u, member, eq⟩
      rcases List.mem_cons.mp member with same | member
      · exact Or.inl (same ▸ eq)
      · exact Or.inr ⟨u, member, eq⟩

theorem row_bit {n : Nat} (edge : Fin n → Fin n → Bool) (v u : Fin n) :
    (word ((List.finRange n).filter (edge v))).testBit u.val = edge v u := by
  cases joined : edge v u with
  | true =>
    exact (word_bits _ _).mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange _, joined⟩, rfl⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨w, present, eq⟩ := (word_bits _ _).mp found
    have same := Fin.ext eq
    subst w
    have adjacent := (List.mem_filter.mp present).2
    simp [joined] at adjacent

/-- In the block word only the first n bits can be live, so a bounded
    complement gives the same subset test as an unbounded complement. -/
theorem fits_by_mask {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (block : List (Fin n)) :
    fits edge v block = true ↔
      (word block &&& ((2^n-1) ^^^ word ((List.finRange n).filter (edge v)))) = 0 := by
  constructor
  · intro agrees
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases set : (word block).testBit i with
    | false => simp
    | true =>
      obtain ⟨u, member, eq⟩ := (word_bits _ _).mp set
      have adjacent := List.all_eq_true.mp agrees u member
      subst i
      simp [u.isLt, row_bit, adjacent]
  · intro subset
    apply List.all_eq_true.mpr
    intro u member
    have set := (word_bits block u.val).mpr ⟨u, member, rfl⟩
    have bit := congrArg (fun mask : Nat => mask.testBit u.val) subset
    simpa [set, u.isLt, row_bit] using bit

/-- Internal block order does not affect the first compatible block.
    Adding at the head avoids a traversal of the chosen block. -/
def insert {V : Type} (edge : V → V → Bool) (v : V) : List (List V) → List (List V)
  | [] => [[v]]
  | block :: blocks =>
    if fits edge v block then (v :: block) :: blocks
    else block :: insert edge v blocks

theorem first_compatible {V : Type} (edge : V → V → Bool) (v : V)
    (before after : List (List V)) (block : List V)
    (skipped : ∀ b ∈ before, fits edge v b = false) (hit : fits edge v block = true) :
    insert edge v (before ++ block :: after) = before ++ (v :: block) :: after := by
  induction before with
  | nil => simp [insert, hit]
  | cons b rest ih =>
    have bad := skipped b List.mem_cons_self
    have noLater := fun c h => skipped c (List.mem_cons_of_mem _ h)
    simp [insert, bad, ih noLater]

theorem no_compatible {V : Type} (edge : V → V → Bool) (v : V)
    (blocks : List (List V)) (skipped : ∀ b ∈ blocks, fits edge v b = false) :
    insert edge v blocks = blocks ++ [[v]] := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    have bad := skipped b List.mem_cons_self
    have noLater := fun c h => skipped c (List.mem_cons_of_mem _ h)
    simp [insert, bad, ih noLater]

theorem insert_perm {V : Type} (edge : V → V → Bool) (v : V) (blocks : List (List V)) :
    (insert edge v blocks).flatten.Perm (v :: blocks.flatten) := by
  induction blocks with
  | nil => simp [insert]
  | cons block rest ih =>
    cases hit : fits edge v block with
    | true => simp [insert, hit]
    | false =>
      simp only [insert, hit, Bool.false_eq_true, ite_false, List.flatten_cons]
      exact (ih.append_left block).trans List.perm_middle

def Good {V : Type} (edge : V → V → Bool) (blocks : List (List V)) : Prop :=
  ∀ block ∈ blocks, block ≠ [] ∧
    ∀ a ∈ block, ∀ b ∈ block, a ≠ b → edge a b = true

theorem good_insert {V : Type} (edge : V → V → Bool)
    (symmetric : ∀ a b, edge a b = edge b a) (v : V) (blocks : List (List V))
    (valid : Good edge blocks) : Good edge (insert edge v blocks) := by
  induction blocks with
  | nil =>
    intro block member
    have eq : block = [v] := List.mem_singleton.mp member
    subst block
    simp
  | cons block rest ih =>
    have tail : Good edge rest := fun b h => valid b (List.mem_cons_of_mem _ h)
    have head := valid block List.mem_cons_self
    cases hit : fits edge v block with
    | false =>
      intro b member
      simp only [insert, hit, Bool.false_eq_true, ite_false, List.mem_cons] at member
      exact member.elim (fun h => h ▸ head) (ih tail b)
    | true =>
      intro b member
      simp only [insert, hit, ite_true, List.mem_cons] at member
      rcases member with rfl | there
      · refine ⟨by simp, ?_⟩
        have joined := List.all_eq_true.mp hit
        intro a ha b hb diff
        rcases List.mem_cons.mp ha with same | ha
        · subst a
          rcases List.mem_cons.mp hb with same | hb
          · subst b
            exact (diff rfl).elim
          · exact joined b hb
        · rcases List.mem_cons.mp hb with same | hb
          · subst b
            rw [symmetric a v]
            exact joined a ha
          · exact head.2 a ha b hb diff
      · exact tail b there

def scan {V : Type} (edge : V → V → Bool) (labels : List V)
    (initial : List (List V)) : List (List V) :=
  labels.foldl (fun blocks v => insert edge v blocks) initial

theorem scan_perm {V : Type} (edge : V → V → Bool) (labels : List V)
    (initial : List (List V)) : (scan edge labels initial).flatten.Perm
      (labels.reverse ++ initial.flatten) := by
  induction labels generalizing initial with
  | nil => simp [scan]
  | cons v rest ih =>
    simpa only [scan, List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ((ih (insert edge v initial)).trans ((insert_perm edge v initial).append_left rest.reverse))

theorem good_scan {V : Type} (edge : V → V → Bool)
    (symmetric : ∀ a b, edge a b = edge b a) (labels : List V)
    (initial : List (List V)) (valid : Good edge initial) : Good edge (scan edge labels initial) := by
  induction labels generalizing initial with
  | nil => exact valid
  | cons v rest ih => exact ih _ (good_insert edge symmetric v initial valid)

theorem block_count_le {V : Type} (edge : V → V → Bool) (blocks : List (List V))
    (valid : Good edge blocks) : blocks.length ≤ blocks.flatten.length := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
    have head := List.length_pos_iff.mpr (valid block List.mem_cons_self).1
    have tail := ih (fun b h => valid b (List.mem_cons_of_mem _ h))
    simp only [List.flatten_cons, List.length_cons, List.length_append]
    omega

def edgeBool {n : Nat} (edges : Edges n) (a b : Fin n) : Bool :=
  decide (adjacent edges a b)

theorem edge_symm {n : Nat} (edges : Edges n) (a b : Fin n) :
    edgeBool edges a b = edgeBool edges b a := by
  simp [edgeBool, adjacent, or_comm]

def partition {n : Nat} (edges : Edges n) : List (List (Fin n)) :=
  scan (edgeBool edges) (List.finRange n) []

theorem partition_perm {n : Nat} (edges : Edges n) :
    (partition edges).flatten.Perm (List.finRange n) := by
  have folded : (partition edges).flatten.Perm (List.finRange n).reverse := by
    simpa only [partition, List.flatten_nil, List.append_nil] using
      scan_perm (edgeBool edges) (List.finRange n) []
  exact folded.trans (List.reverse_perm _)

theorem partition_good {n : Nat} (edges : Edges n) : Good (edgeBool edges) (partition edges) :=
  good_scan _ (edge_symm edges) _ _ (by simp [Good])

theorem partition_fits {n : Nat} (edges : Edges n) : (partition edges).length ≤ n := by
  have size := (partition_perm edges).length_eq
  rw [List.length_finRange] at size
  have groups := block_count_le _ _ (partition_good edges)
  omega

def locate {V : Type} [DecidableEq V] (v : V) (blocks : List (List V))
    (present : v ∈ blocks.flatten) : { i : Fin blocks.length // v ∈ blocks.get i } :=
  match blocks with
  | [] => False.elim (List.not_mem_nil present)
  | block :: rest =>
    if here : v ∈ block then ⟨0, here⟩
    else
      let later := locate v rest ((List.mem_append.mp present).resolve_left here)
      ⟨later.val.succ, later.property⟩

theorem vertex_present {n : Nat} (edges : Edges n) (v : Fin n) :
    v ∈ (partition edges).flatten :=
  (partition_perm edges).mem_iff.mpr (List.mem_finRange v)

def owner {n : Nat} (edges : Edges n) (v : Fin n) : Fin (partition edges).length :=
  (locate v (partition edges) (vertex_present edges v)).val

theorem owner_cliques {n : Nat} (edges : Edges n) : cliques edges (owner edges) := by
  intro a b diff same
  let block := (partition edges).get (owner edges a)
  have hasA : a ∈ block := (locate a _ (vertex_present edges a)).property
  have hasB : b ∈ (partition edges).get (owner edges b) :=
    (locate b _ (vertex_present edges b)).property
  rw [← same] at hasB
  have group := partition_good edges block (List.get_mem _ _)
  exact of_decide_eq_true (group.2 a hasA b hasB diff)

end NPFormal.DeletionGreedyCliques
