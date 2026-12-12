import DeletionGreedyCliques
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionBitmapCliques
open TightCoverBudget (Edges)
open DeletionGreedyCliques (word word_bits)

def full (n : Nat) : Nat := 2^n - 1

def labels (n : Nat) (active : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun v => active.testBit v.val)

theorem full_labels (n : Nat) : labels n (full n) = List.finRange n := by
  apply List.filter_eq_self.mpr
  intro v _
  simp [full, v.isLt]

def rowWord {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  word ((List.finRange n).filter (edge v))

def insert {n : Nat} (row : Fin n → Nat) (v : Fin n) : List Nat → List Nat
  | [] => [2^v.val]
  | block :: blocks =>
    if block &&& (full n ^^^ row v) = 0 then (block ||| 2^v.val) :: blocks
    else block :: insert row v blocks

theorem insert_agrees {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (blocks : List (List (Fin n))) :
    insert (rowWord edge) v (blocks.map word) =
      (DeletionGreedyCliques.insert edge v blocks).map word := by
  induction blocks with
  | nil => simp [insert, DeletionGreedyCliques.insert, word]
  | cons block rest ih =>
    have reflected := DeletionGreedyCliques.fits_by_mask edge v block
    change (DeletionGreedyCliques.fits edge v block = true ↔
      word block &&& (full n ^^^ rowWord edge v) = 0) at reflected
    by_cases hit : DeletionGreedyCliques.fits edge v block = true
    · simp [insert, DeletionGreedyCliques.insert, hit, reflected.mp hit, word, Nat.or_comm]
    · have skip : ¬ (word block &&& (full n ^^^ rowWord edge v) = 0) :=
        fun h => hit (reflected.mpr h)
      simp [insert, DeletionGreedyCliques.insert, hit, skip, ih]

def scan {n : Nat} (row : Fin n → Nat) (vertices : List (Fin n))
    (initial : List Nat) : List Nat :=
  vertices.foldl (fun blocks v => insert row v blocks) initial

theorem scan_agrees {n : Nat} (edge : Fin n → Fin n → Bool)
    (vertices : List (Fin n)) (initial : List (List (Fin n))) :
    scan (rowWord edge) vertices (initial.map word) =
      (DeletionGreedyCliques.scan edge vertices initial).map word := by
  induction vertices generalizing initial with
  | nil => rfl
  | cons v rest ih =>
    change scan (rowWord edge) rest (insert (rowWord edge) v (initial.map word)) =
      (DeletionGreedyCliques.scan edge rest (DeletionGreedyCliques.insert edge v initial)).map word
    rw [insert_agrees]
    exact ih _

def partition {n : Nat} (edges : Edges n) : List Nat :=
  scan (rowWord (DeletionGreedyCliques.edgeBool edges)) (labels n (full n)) []

theorem partition_agrees {n : Nat} (edges : Edges n) :
    partition edges = (DeletionGreedyCliques.partition edges).map word := by
  unfold partition DeletionGreedyCliques.partition
  rw [full_labels]
  exact scan_agrees _ _ []

theorem mem_bit {n : Nat} (block : List (Fin n)) (v : Fin n) :
    (word block).testBit v.val = true ↔ v ∈ block := by
  rw [word_bits]
  constructor
  · rintro ⟨u, member, same⟩
    have eq : u = v := Fin.ext same
    exact eq ▸ member
  · intro member
    exact ⟨v, member, rfl⟩

theorem word_append {n : Nat} (a b : List (Fin n)) :
    word (a ++ b) = word a ||| word b := by
  induction a with
  | nil => simp [word]
  | cons v rest ih => simp only [List.cons_append, word, ih, Nat.or_assoc]

theorem word_full {n : Nat} (vertices : List (Fin n)) (all : ∀ v, v ∈ vertices) :
    word vertices = full n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < n
  · have yes := (word_bits vertices i).mpr ⟨⟨i, inside⟩, all _, rfl⟩
    simp [full, yes, inside]
  · have no : (word vertices).testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro set
      obtain ⟨v, _, rfl⟩ := (word_bits _ _).mp set
      exact inside v.isLt
    simp [full, no, inside]

theorem subset_bits (a b : Nat) :
    a &&& b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro subset i set
    have same := congrArg (fun m : Nat => m.testBit i) subset
    simpa [Nat.testBit_and, set] using same
  · intro subset
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases set : a.testBit i
    · rfl
    · simp [subset i set]

theorem word_labels {n : Nat} (mask : Nat) (bounded : mask &&& full n = mask) :
    word (labels n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < n
  · let v : Fin n := ⟨i, inside⟩
    have agrees : (word (labels n mask)).testBit i = true ↔ mask.testBit i = true := by
      change (word (labels n mask)).testBit v.val = true ↔ mask.testBit v.val = true
      rw [mem_bit]
      simp [labels]
    cases set : mask.testBit i
    · simpa [set] using agrees
    · exact agrees.mpr set
  · have noWord : (word (labels n mask)).testBit i = false := Bool.eq_false_iff.mpr (fun bit => by
      obtain ⟨v, _, rfl⟩ := (word_bits _ _).mp bit
      exact inside v.isLt)
    have noMask : mask.testBit i = false := Bool.eq_false_iff.mpr (fun bit => by
      have fullBit := (subset_bits _ _).mp bounded i bit
      simp [full, inside] at fullBit)
    rw [noWord, noMask]

def containing {n : Nat} (v : Fin n) : List Nat → Nat
  | [] => 0
  | block :: blocks =>
    if block.testBit v.val then block else containing v blocks

theorem containing_agrees {n : Nat} (v : Fin n) (blocks : List (List (Fin n)))
    (present : v ∈ blocks.flatten) :
    containing v (blocks.map word) =
      word (blocks.get (DeletionGreedyCliques.locate v blocks present).val) := by
  induction blocks with
  | nil => exact False.elim (List.not_mem_nil present)
  | cons block rest ih =>
    by_cases found : v ∈ block
    · have set := (mem_bit block v).mpr found
      simp [containing, DeletionGreedyCliques.locate, found, set]
    · have clear := Bool.eq_false_iff.mpr (fun set => found ((mem_bit block v).mp set))
      have later := (List.mem_append.mp present).resolve_left found
      simpa [containing, DeletionGreedyCliques.locate, found, clear] using ih later

end NPFormal.DeletionBitmapCliques
