import LaminarAnalyze
import LaminarSlots
import LaminarRadix
import NPFormal.FiniteCNF

/- Rank every ordinary source witness through the verified block and free-bit layout. -/

namespace NPFormal.LaminarRank

open LaminarSupports LaminarGreedy LaminarAnalyze LaminarSlots LaminarRadix

def blockWidths {n : Nat} (blocks : List (Support n)) : List Nat :=
  blocks.map SupportCompression.size

def freeWidth {n : Nat} (columns : List (Support n)) : Nat :=
  SupportCompression.size (freeB columns)

def sourceCount {n : Nat} (columns blocks : List (Support n)) : Nat :=
  (blockWidths blocks).prod * 2 ^ freeWidth columns

private def splitChoices {n : Nat} (head : Support n) (tail : List (Support n))
    (fresh : head ∉ tail) : WitnessEquiv (Choices (head :: tail)) (Point head × Choices tail) where
  encode picks :=
    (picks ⟨head, by simp⟩, fun b => picks ⟨b.val, List.mem_cons.mpr (Or.inr b.property)⟩)
  decode pair b :=
    if same : b.val = head then same.symm ▸ pair.1
    else pair.2 ⟨b.val, (List.mem_cons.mp b.property).resolve_left same⟩
  decode_encode picks := by
    funext b
    obtain ⟨value, member⟩ := b
    dsimp
    by_cases same : value = head
    · subst value
      simp
    · simp [same]
  encode_decode pair := by
    apply Prod.ext
    · simp
    · funext b
      have notHead : b.val ≠ head := fun equal => fresh (equal ▸ b.property)
      simp [notHead]

private def emptyChoices {n : Nat} (T : Type) : WitnessEquiv (Choices ([] : List (Support n)) × T) T where
  encode pair := pair.2
  decode value := (fun b => (List.not_mem_nil b.property).elim, value)
  decode_encode pair := by
    apply Prod.ext
    · funext b
      exact (List.not_mem_nil b.property).elim
    · rfl
  encode_decode _ := rfl

def choicesCode {n : Nat} (free : Nat) : (blocks : List (Support n)) → blocks.Nodup →
    WitnessEquiv (Choices blocks × (Fin free → Bool)) (Digits free (blockWidths blocks))
  | [], _ => emptyChoices _
  | head :: tail, distinct =>
    let distinctTail := List.nodup_cons.mp distinct
    (((splitChoices head tail distinctTail.1).product (WitnessEquiv.refl _)).trans (WitnessEquiv.assoc _ _ _)).trans
      (((SupportCompression.selected head).index).product (choicesCode free tail distinctTail.2))

def freeSlotsCode {n : Nat} (columns : List (Support n)) :
    WitnessEquiv (FreeBits columns) (Fin (freeWidth columns) → Bool) :=
  FiniteCNF.assignments ((SupportCompression.selected (freeB columns)).index)

theorem positive_widths {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (live : Live columns) :
    ∀ k ∈ blockWidths blocks, 0 < k := by
  intro k member
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, hit⟩ := live b (cert.included hb)
  exact List.length_pos_of_mem ((SupportCompression.selected b).complete ⟨i, hit⟩)

private theorem positive_product (widths : List Nat)
    (live : ∀ k ∈ widths, 0 < k) : 0 < widths.prod := by
  induction widths with
  | nil => simp
  | cons k rest ih =>
    exact Nat.mul_pos (live k (by simp)) (ih (fun l member => live l (by simp [member])))

theorem sourceCount_positive {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (live : Live columns) :
    0 < sourceCount columns blocks :=
  Nat.mul_pos (positive_product _ (positive_widths cert live)) (Nat.two_pow_pos _)

def rankedSlots {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (live : Live columns) :
    WitnessEquiv (Projected columns blocks) (Fin (sourceCount columns blocks)) :=
  (slotEquiv cert).trans
    (((WitnessEquiv.refl _).product (freeSlotsCode columns)).trans
      ((choicesCode (freeWidth columns) blocks cert.distinct).trans
        ((mixedCode (freeWidth columns) (blockWidths blocks) (positive_widths cert live)).trans
          (WitnessEquiv.finCast (capacity_product _ _)))))

def sourceRank {n : Nat} {columns blocks : List (Support n)}
    (cert : Certificate columns blocks) (live : Live columns) (laminar : Laminar columns) :
    WitnessEquiv {w : Fin n → Bool // LaminarSupports.holds columns w} (Fin (sourceCount columns blocks)) :=
  (witnesses columns blocks cert.included (certified_projects cert live laminar)).trans
    (rankedSlots cert live)

def indexedRank (p : IndexedExactCover.Instance) (blocks : List (Support p.rows))
    (cert : Certificate (indexedColumns p) blocks) (live : Live (indexedColumns p))
    (laminar : Laminar (indexedColumns p)) :
    WitnessEquiv (Solutions IndexedExactCover.problem p) (Fin (sourceCount (indexedColumns p) blocks)) :=
  (indexedWitnesses p blocks cert.included (certified_projects cert live laminar)).trans
    (rankedSlots cert live)

def analyzedRank {n : Nat} (columns blocks : List (Support n)) (order : Ascending columns)
    (ranked : analyzeOrdered columns = .ranked blocks) :
    WitnessEquiv {w : Fin n → Bool // LaminarSupports.holds columns w} (Fin (sourceCount columns blocks)) := by
  have valid := analyzeOrdered_spec columns order
  rw [ranked] at valid
  exact sourceRank valid.2.2 valid.1 valid.2.1

end NPFormal.LaminarRank
