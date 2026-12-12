import DeletionBitmapCheck
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionBitmapProtection
open TightCoverBudget (Edges)
open DeletionCliqueBudget (adjacent protectedEdge)
open DeletionGreedyCliques (word word_bits edgeBool owner)
open DeletionBitmapCliques (rowWord mem_bit subset_bits)

theorem locate_get {V : Type} [DecidableEq V] (v : V) (blocks : List (List V))
    (distinct : blocks.flatten.Nodup) (present : v ∈ blocks.flatten)
    (i : Fin blocks.length) (member : v ∈ blocks.get i) :
    (DeletionGreedyCliques.locate v blocks present).val = i := by
  induction blocks with
  | nil => exact Fin.elim0 i
  | cons first rest ih =>
    cases i using Fin.cases with
    | zero =>
      have here : v ∈ first := member
      simp [DeletionGreedyCliques.locate, here]
    | succ i =>
      have there : v ∈ rest.get i := member
      have inRest : v ∈ rest.flatten :=
        List.mem_flatten.mpr ⟨rest.get i, List.get_mem _ _, there⟩
      have info := List.nodup_append.mp distinct
      have absent : v ∉ first := fun f => info.2.2 _ f _ inRest rfl
      have recovered := ih info.2.1 inRest i there
      simpa only [DeletionGreedyCliques.locate, dite_eq_right absent] using
        congrArg Fin.succ recovered

def groupWord {n : Nat} (edges : Edges n) (i : Fin (DeletionGreedyCliques.partition edges).length) : Nat :=
  word ((DeletionGreedyCliques.partition edges).get i)

theorem group_bit {n : Nat} (edges : Edges n) (i : Fin (DeletionGreedyCliques.partition edges).length)
    (v : Fin n) : (groupWord edges i).testBit v.val = true ↔ owner edges v = i := by
  unfold groupWord
  rw [mem_bit]
  let groups := DeletionGreedyCliques.partition edges
  have unique : groups.flatten.Nodup :=
    (DeletionGreedyCliques.partition_perm edges).nodup_iff.mpr (List.nodup_finRange n)
  let present := DeletionGreedyCliques.vertex_present edges v
  constructor
  · intro found
    exact locate_get v groups unique present i found
  · intro eq
    have there : v ∈ groups.get (owner edges v) :=
      (DeletionGreedyCliques.locate v groups present).property
    rwa [eq] at there

theorem group_word_injective {n : Nat} (edges : Edges n) : Function.Injective (groupWord edges) := by
  intro i j words
  let block := (DeletionGreedyCliques.partition edges).get i
  have live : block ≠ [] :=
    (DeletionGreedyCliques.partition_good edges block (List.get_mem _ _)).1
  obtain ⟨v, found⟩ : ∃ v, v ∈ block := by
    cases shape : block with
    | nil => exact (live shape).elim
    | cons v rest => exact ⟨v, List.mem_cons_self⟩
  have present : (groupWord edges i).testBit v.val = true := (mem_bit block v).mpr found
  have first := (group_bit edges i v).mp present
  rw [words] at present
  exact first.symm.trans ((group_bit edges j v).mp present)

def containingWord {n : Nat} (edges : Edges n) (v : Fin n) : Nat :=
  DeletionBitmapCliques.containing v (DeletionBitmapCliques.partition edges)

theorem containing_owner {n : Nat} (edges : Edges n) (v : Fin n) :
    containingWord edges v = groupWord edges (owner edges v) := by
  unfold containingWord groupWord
  rw [DeletionBitmapCliques.partition_agrees]
  exact DeletionBitmapCliques.containing_agrees v _ (DeletionGreedyCliques.vertex_present edges v)

theorem same_block {n : Nat} (edges : Edges n) (u v : Fin n) :
    containingWord edges u = containingWord edges v ↔ owner edges u = owner edges v := by
  rw [containing_owner, containing_owner]
  exact ⟨fun same => group_word_injective edges same, congrArg (groupWord edges)⟩

def neighbors {n : Nat} (edges : Edges n) (e : Fin n × Fin n) : Nat :=
  rowWord (edgeBool edges) e.1 ||| rowWord (edgeBool edges) e.2

theorem neighbor_bit {n : Nat} (edges : Edges n) (e : Fin n × Fin n) (v : Fin n) :
    (neighbors edges e).testBit v.val = true ↔ adjacent edges e.1 v ∨ adjacent edges e.2 v := by
  simp only [neighbors, Nat.testBit_or, rowWord, DeletionGreedyCliques.row_bit, edgeBool,
    Bool.or_eq_true, decide_eq_true_eq]

def protectedCheck {n : Nat} (edges : Edges n) (e : Fin n × Fin n) : Bool :=
  (DeletionBitmapCliques.partition edges).any (fun block =>
    decide (block ≠ containingWord edges e.1 ∧ block &&& neighbors edges e = block))

theorem protected_check_iff {n : Nat} (edges : Edges n) (e : Fin n × Fin n) :
    protectedCheck edges e = true ↔ protectedEdge edges (owner edges) e := by
  unfold protectedCheck protectedEdge
  simp only [List.any_eq_true, decide_eq_true_eq, DeletionBitmapCliques.partition_agrees, List.mem_map]
  constructor
  · rintro ⟨wordMask, ⟨block, member, packed⟩, separate, subset⟩
    obtain ⟨i, bound, atIndex⟩ := List.mem_iff_getElem.mp member
    let group : Fin (DeletionGreedyCliques.partition edges).length := ⟨i, bound⟩
    have mask : groupWord edges group = wordMask := congrArg word atIndex |>.trans packed
    refine ⟨group, ?_, ?_⟩
    · intro same
      apply separate
      rw [← mask, containing_owner, same]
    · intro v inGroup
      have set := (group_bit edges group v).mpr inGroup
      rw [mask] at set
      exact (neighbor_bit edges e v).mp ((subset_bits _ _).mp subset v.val set)
  · rintro ⟨group, separate, meets⟩
    refine ⟨groupWord edges group, ⟨_, List.get_mem _ group, rfl⟩, ?_, ?_⟩
    · rw [containing_owner]
      exact fun same => separate (group_word_injective edges same)
    · apply (subset_bits _ _).mpr
      intro index bit
      obtain ⟨v, _, rfl⟩ := (word_bits _ _).mp bit
      exact (neighbor_bit edges e v).mpr (meets v ((group_bit edges group v).mp bit))

end NPFormal.DeletionBitmapProtection
