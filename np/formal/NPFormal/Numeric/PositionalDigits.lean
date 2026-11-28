import NPFormal.BitCodes
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PositionalDigits

def slackBits (k : Nat) : Nat := if k≤1 then 0 else BinaryWidths.width (k-1)
def cap (k : Nat) : Nat := 2^slackBits k
def base (k : Nat) : Nat := max 3 (k+cap k)

theorem cap_bound (k : Nat) : k≤cap k := by
  unfold cap slackBits
  split
  · simpa using ‹k≤1›
  · have fit := BinaryWidths.fits (k-1)
    omega

theorem base_positive (k : Nat) : 0<base k := by
  have bound := Nat.le_max_left 3 (k+cap k)
  unfold base
  omega

theorem cap_fits (k : Nat) : cap k<base k := by
  by_cases zero : k=0
  · subst k
    decide
  · have bound := Nat.le_max_right 3 (k+cap k)
    unfold base
    omega

theorem slackBits_minimum (k q : Nat) (cover : k≤2^q) : slackBits k≤q := by
  unfold slackBits
  split
  · exact Nat.zero_le _
  · have positive : 0<q := by
      cases q with
      | zero => simp at cover; omega
      | succ q => omega
    exact BinaryWidths.minimum (k-1) q positive (by omega)

def witnessSlack {q : Nat} (count : Nat) (positive : 0<count) :
    Fin q → Bool :=
  (BitCodes.equivalence q).decode ⟨2^q-count,by have := Nat.two_pow_pos q; omega⟩

theorem slack_iff {q : Nat} (count : Nat) (fits : count≤2^q) (w : Fin q → Bool) :
    count + BitCodes.encode q w = 2^q ↔ ∃ positive : 0<count, w = witnessSlack count positive := by
  constructor
  · intro hits
    have encoded := BitCodes.encode_lt q w
    have positive : 0<count := by omega
    refine ⟨positive,?_⟩
    rw [← (BitCodes.equivalence q).decode_encode w]
    congr 1
    apply Fin.ext
    change BitCodes.encode q w = 2^q-count
    omega
  · rintro ⟨positive,rfl⟩
    have decoded := (BitCodes.equivalence q).encode_decode ⟨2^q-count,by omega⟩
    have bits := congrArg Fin.val decoded
    change BitCodes.encode q (witnessSlack count positive) = 2^q-count at bits
    omega

theorem slack_sum_fits {q k : Nat} (count : Nat) (fits : count≤k) (w : Fin q → Bool) :
    count + BitCodes.encode q w < max 3 (k+2^q) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt fits (BitCodes.encode_lt q w)) (Nat.le_max_right _ _)

def oneHot (b : Bool) : Bool → Bool := fun side => b == side

def choiceCount (choice : Bool → Bool) : Nat :=
  (if choice false then 1 else 0) + (if choice true then 1 else 0)

theorem choice_iff (choice : Bool → Bool) : choiceCount choice=1 ↔ choice=oneHot (choice true) := by
  have equation : choice=oneHot (choice true) ↔ choice false = !(choice true) := by
    constructor
    · intro same
      have atFalse := congrFun same false
      cases ht : choice true <;> simpa [oneHot, ht] using atFalse
    · intro opposite
      funext b
      cases b <;> cases ht : choice true <;> simp [oneHot, ht] at opposite ⊢ <;> exact opposite
  rw [equation]
  cases f : choice false <;> cases t : choice true <;> simp [choiceCount, f, t]

end NPFormal.PositionalDigits
