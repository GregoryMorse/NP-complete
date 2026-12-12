import DeletionBitmapCliques
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionBitmapCheck
open TightCoverBudget (Edges)
open DeletionGreedyCliques (Good word word_bits)
open DeletionBitmapCliques (full labels rowWord mem_bit subset_bits word_append word_full word_labels)

def blockCheck {n : Nat} (row : Fin n → Nat) (seen block : Nat) : Bool :=
  decide (block ≠ 0) &&
  decide (block &&& full n = block) &&
  decide (block &&& seen = 0) &&
  (labels n block).all (fun v => decide (block &&& (row v ||| 2^v.val) = block))

def checkFrom {n : Nat} (row : Fin n → Nat) (seen : Nat) : List Nat → Bool
  | [] => decide (seen = full n)
  | block :: blocks =>
    blockCheck row seen block && checkFrom row (seen ||| block) blocks

theorem disjoint_words {n : Nat} (a b : List (Fin n)) (different : ∀ v ∈ a, v ∉ b) :
    word a &&& word b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases set : (word a).testBit i with
  | false => simp
  | true =>
    obtain ⟨v, member, rfl⟩ := (word_bits _ _).mp set
    have clear : (word b).testBit v.val = false := Bool.eq_false_iff.mpr
      (fun hit => different v member ((mem_bit b v).mp hit))
    simp [clear]

theorem nonzero_word {n : Nat} (block : List (Fin n)) (live : block ≠ []) : word block ≠ 0 := by
  have present : ∃ v, v ∈ block := by
    cases block with
    | nil => exact (live rfl).elim
    | cons v tail => exact ⟨v, List.mem_cons_self⟩
  obtain ⟨v, member⟩ := present
  intro zero
  have bit := (mem_bit block v).mpr member
  simp [zero] at bit

theorem word_within {n : Nat} (block : List (Fin n)) : word block &&& full n = word block := by
  apply (subset_bits _ _).mpr
  intro i bit
  obtain ⟨v, _, rfl⟩ := (word_bits _ _).mp bit
  simp [full, v.isLt]

theorem block_check {n : Nat} (edge : Fin n → Fin n → Bool) (seen block : List (Fin n))
    (live : block ≠ []) (fresh : ∀ v ∈ seen, v ∉ block)
    (clique : ∀ a ∈ block, ∀ b ∈ block, a ≠ b → edge a b = true) :
    blockCheck (rowWord edge) (word seen) (word block) = true := by
  have apart : word block &&& word seen = 0 := by
    rw [Nat.and_comm]
    exact disjoint_words seen block fresh
  have rows : (labels n (word block)).all (fun v =>
      decide (word block &&& (rowWord edge v ||| 2^v.val) = word block)) = true := by
    apply List.all_eq_true.mpr
    intro v found
    have vin := (mem_bit block v).mp (List.mem_filter.mp found).2
    apply decide_eq_true
    apply (subset_bits _ _).mpr
    intro i hit
    obtain ⟨u, member, rfl⟩ := (word_bits _ _).mp hit
    by_cases same : v = u
    · subst u
      simp
    · have connected := clique v vin u member same
      have row := DeletionGreedyCliques.row_bit edge v u
      change (rowWord edge v).testBit u.val = edge v u at row
      simp [row, connected]
  simp [blockCheck, nonzero_word block live, word_within, apart, rows]

theorem check_from {n : Nat} (edge : Fin n → Fin n → Bool) (seen : List (Fin n))
    (blocks : List (List (Fin n))) (separate : (seen ++ blocks.flatten).Nodup)
    (complete : word (seen ++ blocks.flatten) = full n) (cliques : Good edge blocks) :
    checkFrom (rowWord edge) (word seen) (blocks.map word) = true := by
  induction blocks generalizing seen with
  | nil => simpa [checkFrom] using complete
  | cons block rest ih =>
    have nextSeparate : ((seen ++ block) ++ rest.flatten).Nodup := by
      simpa only [List.flatten_cons, List.append_assoc] using separate
    have nextComplete : word ((seen ++ block) ++ rest.flatten) = full n := by
      simpa only [List.flatten_cons, List.append_assoc] using complete
    have prior := (List.nodup_append.mp nextSeparate).1
    have distinct := (List.nodup_append.mp prior).2.2
    have fresh : ∀ v ∈ seen, v ∉ block := fun v left right => distinct v left v right rfl
    have head := cliques block List.mem_cons_self
    have valid := block_check edge seen block head.1 fresh head.2
    have next := ih (seen ++ block) nextSeparate nextComplete
      (fun b found => cliques b (List.mem_cons_of_mem _ found))
    rw [word_append] at next
    simp only [List.map_cons, checkFrom, valid, next] <;> rfl

theorem decode_block {n : Nat} (edge : Fin n → Fin n → Bool) (seen block : Nat)
    (accepted : blockCheck (rowWord edge) seen block = true) :
    let vertices := labels n block
    word vertices = block ∧ block &&& seen = 0 ∧ vertices ≠ [] ∧
      ∀ a ∈ vertices, ∀ b ∈ vertices, a ≠ b → edge a b = true := by
  have tests : block ≠ 0 ∧ block &&& full n = block ∧ block &&& seen = 0 ∧
      (labels n block).all (fun v =>
        decide (block &&& (rowWord edge v ||| 2^v.val) = block)) = true := by
    simpa only [blockCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using accepted
  let vertices := labels n block
  have packed := word_labels block tests.2.1
  refine ⟨packed, tests.2.2.1, ?_, ?_⟩
  · intro empty
    exact tests.1 (packed.symm.trans (congrArg (word (n:=n)) empty))
  · intro a aIn b bIn distinct
    have row := of_decide_eq_true (List.all_eq_true.mp tests.2.2.2 a aIn)
    have bit := (mem_bit vertices b).mpr bIn
    change (word vertices).testBit b.val = true at bit
    rw [show word vertices = block from packed] at bit
    have reaches := (subset_bits _ _).mp row b.val bit
    have different : a.val ≠ b.val := fun same => distinct (Fin.ext same)
    have rowBit := DeletionGreedyCliques.row_bit edge a b
    change (rowWord edge a).testBit b.val = edge a b at rowBit
    simpa [different, Nat.testBit_two_pow, rowBit] using reaches

theorem disjoint_from_words {n : Nat} (a b : List (Fin n))
    (apart : word b &&& word a = 0) : ∀ u ∈ a, ∀ v ∈ b, u ≠ v := by
  intro u left v right same
  subst v
  have bit := congrArg (fun mask : Nat => mask.testBit u.val) apart
  simp [(mem_bit a u).mpr left, (mem_bit b u).mpr right] at bit

theorem decode_check {n : Nat} (edge : Fin n → Fin n → Bool) (seen : List (Fin n))
    (input : List Nat) (distinct : seen.Nodup)
    (accepted : checkFrom (rowWord edge) (word seen) input = true) :
    let blocks := input.map (labels n)
    blocks.map word = input ∧ (seen ++ blocks.flatten).Nodup ∧
      word (seen ++ blocks.flatten) = full n ∧ Good edge blocks := by
  induction input generalizing seen with
  | nil =>
    have complete : word seen = full n := of_decide_eq_true accepted
    exact ⟨rfl, by simpa using distinct, by simpa using complete, by simp [Good]⟩
  | cons block rest ih =>
    let vertices := labels n block
    change (blockCheck (rowWord edge) (word seen) block &&
      checkFrom (rowWord edge) (word seen ||| block) rest) = true at accepted
    obtain ⟨head, tail⟩ := (Bool.and_eq_true _ _).mp accepted
    obtain ⟨packed, separate, live, clique⟩ := decode_block edge (word seen) block head
    have here : vertices.Nodup := (List.nodup_finRange n).filter _
    have apart : word vertices &&& word seen = 0 := by rw [show word vertices = block from packed, separate]
    have nextDistinct : (seen ++ vertices).Nodup :=
      List.nodup_append.mpr ⟨distinct, here, disjoint_from_words seen vertices apart⟩
    have remaining : checkFrom (rowWord edge) (word (seen ++ vertices)) rest = true := by
      rwa [word_append, show word vertices = block from packed]
    obtain ⟨restWords, restDistinct, complete, validRest⟩ :=
      ih (seen ++ vertices) nextDistinct remaining
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, packed, restWords]
    · simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using restDistinct
    · simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using complete
    · intro group found
      rcases List.mem_cons.mp found with rfl | later
      · exact ⟨live, clique⟩
      · exact validRest group later

theorem checker_iff {n : Nat} (edge : Fin n → Fin n → Bool) (input : List Nat) :
    checkFrom (rowWord edge) 0 input = true ↔
      let blocks := input.map (labels n)
      blocks.map word = input ∧ blocks.flatten.Nodup ∧
        word blocks.flatten = full n ∧ Good edge blocks := by
  constructor
  · intro accepted
    simpa only [List.nil_append] using decode_check edge [] input (by simp) accepted
  · rintro ⟨packed, distinct, complete, cliques⟩
    have accepted := check_from edge [] (input.map (labels n)) distinct complete cliques
    simpa only [word, packed] using accepted

theorem partition_valid {n : Nat} (edges : Edges n) :
    checkFrom (rowWord (DeletionGreedyCliques.edgeBool edges)) 0
      (DeletionBitmapCliques.partition edges) = true := by
  let groups := DeletionGreedyCliques.partition edges
  have perm := DeletionGreedyCliques.partition_perm edges
  have nodup : groups.flatten.Nodup := perm.nodup_iff.mpr (List.nodup_finRange n)
  have whole : word groups.flatten = full n :=
    word_full _ (fun v => perm.mem_iff.mpr (List.mem_finRange v))
  rw [DeletionBitmapCliques.partition_agrees]
  exact check_from _ [] groups nodup whole (DeletionGreedyCliques.partition_good edges)

def checkedPartition {n : Nat} (edges : Edges n) : Option (List Nat × List Nat) :=
  let blocks := DeletionBitmapCliques.partition edges
  let rows := rowWord (DeletionGreedyCliques.edgeBool edges)
  if checkFrom rows 0 blocks then
    some (blocks, (List.finRange n).map (fun v => DeletionBitmapCliques.containing v blocks))
  else none

theorem checked_agrees {n : Nat} (edges : Edges n) :
    checkedPartition edges = some (
      (DeletionGreedyCliques.partition edges).map word,
      (List.finRange n).map (fun v =>
        word ((DeletionGreedyCliques.partition edges).get (DeletionGreedyCliques.owner edges v)))) := by
  have found :
      (List.finRange n).map (fun v => DeletionBitmapCliques.containing v
        (DeletionBitmapCliques.partition edges)) =
      (List.finRange n).map (fun v =>
        word ((DeletionGreedyCliques.partition edges).get (DeletionGreedyCliques.owner edges v))) := by
    rw [DeletionBitmapCliques.partition_agrees]
    apply List.map_congr_left
    intro v _
    exact DeletionBitmapCliques.containing_agrees v _ (DeletionGreedyCliques.vertex_present edges v)
  calc
    checkedPartition edges = some (DeletionBitmapCliques.partition edges,
        (List.finRange n).map (fun v => DeletionBitmapCliques.containing v
          (DeletionBitmapCliques.partition edges))) := by
      simp [checkedPartition, partition_valid]
    _ = _ := congrArg some (Prod.ext (DeletionBitmapCliques.partition_agrees edges) found)

end NPFormal.DeletionBitmapCheck
