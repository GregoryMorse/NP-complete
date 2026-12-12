import LaminarGreedy
import NPFormal.SupportCompression

/- The source word factors into one selected row per minimum support and free bits. -/

namespace NPFormal.LaminarSlots

open LaminarSupports LaminarGreedy PermutationMatrix

def usedB {n : Nat} (columns : List (Support n)) (i : Fin n) : Bool :=
  columns.any (fun column => column i)

def freeB {n : Nat} (columns : List (Support n)) (i : Fin n) : Bool :=
  !usedB columns i

def zeroB {n : Nat} (columns blocks : List (Support n)) (i : Fin n) : Bool :=
  usedB columns i && !(usedB blocks i)

theorem used_iff {n : Nat} (columns : List (Support n)) (i : Fin n) :
    usedB columns i = true ↔ ∃ c ∈ columns, c i = true := List.any_eq_true

theorem outside_iff {n : Nat} (columns : List (Support n)) (i : Fin n) :
    usedB columns i = false ↔ outside columns i := by
  rw [usedB, List.any_eq_false]
  exact ⟨fun h a ha => Bool.eq_false_iff.mpr (h a ha),
    fun h a ha => Bool.eq_false_iff.mp (h a ha)⟩

theorem free_iff {n : Nat} (columns : List (Support n)) (i : Fin n) :
    freeB columns i = true ↔ outside columns i := by
  simp [freeB, outside_iff]

theorem zero_iff {n : Nat} (columns blocks : List (Support n)) (i : Fin n) :
    zeroB columns blocks i = true ↔ (∃ c ∈ columns, c i = true) ∧ outside blocks i := by
  simp [zeroB, used_iff, outside_iff]

abbrev Point {n : Nat} (column : Support n) := {i : Fin n // column i = true}
abbrev Block {n : Nat} (blocks : List (Support n)) := {b : Support n // b ∈ blocks}
abbrev Choices {n : Nat} (blocks : List (Support n)) := (b : Block blocks) → Point b.val
abbrev FreeBits {n : Nat} (columns : List (Support n)) := Point (freeB columns) → Bool
abbrev SlotData {n : Nat} (columns blocks : List (Support n)) := Choices blocks × FreeBits columns
abbrev Projected {n : Nat} (columns blocks : List (Support n)) :=
  {w : Fin n → Bool // LaminarSupports.holds blocks w ∧ forcedZero columns blocks w}

private def firstTrue {n : Nat} (column : Support n) (one : ExactlyOne column) : Point column :=
  let entries := SupportCompression.selected column
  entries.index.decode ⟨0, by
    obtain ⟨i, hit⟩ := one.1
    exact List.length_pos_of_mem (entries.complete ⟨i, hit⟩)⟩

def readPoint {n : Nat} (column : Support n) (word : Fin n → Bool)
    (one : ExactlyOne (selected column word)) : Point column :=
  let i := firstTrue (selected column word) one
  ⟨i.val, ((selected_iff column word i.val).mp i.property).1⟩

theorem readPoint_hit {n : Nat} (column : Support n) (word : Fin n → Bool)
    (one : ExactlyOne (selected column word)) :
    selected column word (readPoint column word one).val = true :=
  (firstTrue (selected column word) one).property

def readSlots {n : Nat} {columns blocks : List (Support n)}
    (word : Projected columns blocks) : SlotData columns blocks :=
  (fun block => readPoint block.val word.val (word.property.1 block.val block.property),
    fun row => word.val row.val)

def picked {n : Nat} {blocks : List (Support n)} (choices : Choices blocks) (i : Fin n) : Bool :=
  blocks.attach.any (fun block => (choices block).val == i)

theorem picked_iff {n : Nat} {blocks : List (Support n)} (choices : Choices blocks) (i : Fin n) :
    picked choices i = true ↔ ∃ block, (choices block).val = i := by
  rw [picked, List.any_eq_true]
  constructor
  · rintro ⟨block, _, yes⟩
    exact ⟨block, by simpa using yes⟩
  · rintro ⟨block, yes⟩
    exact ⟨block, by simp, by simp [yes]⟩

def writeSlots {n : Nat} {columns blocks : List (Support n)}
    (data : SlotData columns blocks) (i : Fin n) : Bool :=
  if available : freeB columns i = true then data.2 ⟨i, available⟩ else picked data.1 i

private theorem block_used {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (block : Block blocks) (i : Fin n)
    (hit : block.val i = true) : ¬ freeB columns i = true := by
  intro free
  have excluded := (free_iff columns i).mp free block.val (cert.included block.property)
  rw [hit] at excluded
  contradiction

theorem write_block_selected {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (data : SlotData columns blocks)
    (block : Block blocks) (i : Fin n) :
    selected block.val (writeSlots data) i = true ↔ i = (data.1 block).val := by
  rw [selected_iff]
  constructor
  · rintro ⟨inBlock, bit⟩
    have taken : picked data.1 i = true := by
      simpa only [writeSlots, dite_eq_right (block_used cert block i inBlock)] using bit
    obtain ⟨other, eq⟩ := (picked_iff data.1 i).mp taken
    have hOther : other.val i = true := eq ▸ (data.1 other).property
    by_cases same : other.val = block.val
    · have eqBlock : other = block := Subtype.ext same
      subst other
      exact eq.symm
    · have impossible := cert.apart other.val other.property block.val block.property same i hOther
      rw [inBlock] at impossible
      contradiction
  · intro eq
    subst i
    refine ⟨(data.1 block).property, ?_⟩
    rw [writeSlots, dite_eq_right (block_used cert block _ (data.1 block).property), picked_iff]
    exact ⟨block, rfl⟩

theorem written_projection {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (data : SlotData columns blocks) :
    LaminarSupports.holds blocks (writeSlots data) ∧ forcedZero columns blocks (writeSlots data) := by
  constructor
  · intro column member
    let b : Block blocks := ⟨column, member⟩
    have truth := write_block_selected cert data b
    exact ⟨⟨(data.1 b).val, (truth _).mpr rfl⟩,
      fun i j hi hj => ((truth i).mp hi).trans ((truth j).mp hj).symm⟩
  · rintro i ⟨column, member, yes⟩ out
    have fixed : ¬ freeB columns i = true := by
      intro free
      have no := (free_iff columns i).mp free column member
      rw [yes] at no
      contradiction
    rw [writeSlots, dite_eq_right fixed]
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨block, row⟩ := (picked_iff data.1 i).mp hit
    have yes : block.val i = true := row ▸ (data.1 block).property
    have no := out block.val block.property
    rw [yes] at no
    contradiction

theorem write_read_slots {n : Nat} {columns blocks : List (Support n)}
    (word : Projected columns blocks) : writeSlots (readSlots word) = word.val := by
  classical
  funext i
  by_cases free : freeB columns i = true
  · simp [writeSlots, readSlots, free]
  · rw [writeSlots, dite_eq_right free]
    apply Bool.eq_iff_iff.mpr
    rw [picked_iff]
    constructor
    · rintro ⟨block, eq⟩
      have hit := readPoint_hit block.val word.val (word.property.1 block.val block.property)
      exact eq ▸ ((selected_iff block.val word.val _).mp hit).2
    · intro wi
      have used : usedB columns i = true := by
        cases h : usedB columns i
        · exact (free (by simp [freeB, h])).elim
        · rfl
      by_cases existsBlock : ∃ b ∈ blocks, b i = true
      · obtain ⟨b, member, inBlock⟩ := existsBlock
        let block : Block blocks := ⟨b, member⟩
        have one := word.property.1 b member
        have pickedRow := readPoint_hit b word.val one
        have selectedRow := (selected_iff b word.val i).mpr ⟨inBlock, wi⟩
        exact ⟨block, one.2 _ _ pickedRow selectedRow⟩
      · have out : outside blocks i := by
          intro b member
          exact Bool.eq_false_iff.mpr (fun hit => existsBlock ⟨b, member, hit⟩)
        have off := word.property.2 i ((used_iff columns i).mp used) out
        rw [wi] at off
        contradiction

def slotEquiv {n : Nat} {columns blocks : List (Support n)} (cert : Certificate columns blocks) :
    WitnessEquiv (Projected columns blocks) (SlotData columns blocks) where
  encode := readSlots
  decode data := ⟨writeSlots data, written_projection cert data⟩
  decode_encode word := Subtype.ext (write_read_slots word)
  encode_decode data := by
    apply Prod.ext
    · funext block
      apply Subtype.ext
      exact (write_block_selected cert data block _).mp
        (readPoint_hit block.val (writeSlots data) ((written_projection cert data).1 block.val block.property))
    · funext row
      simp [readSlots, writeSlots, row.property]

end NPFormal.LaminarSlots
