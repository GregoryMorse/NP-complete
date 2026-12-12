import SelectorTraversal

namespace NPFormal.SelectorPrefix

def bit (value : Bool) : Nat := if value then 1 else 0

def bitSum : List Bool → Nat
  | [] => 0
  | b :: rest => bit b + bitSum rest

def exactOne (a b c : Bool) : Prop := bit a + bit b + bit c = 1

/-- The repeated zero literal in the production selector forces zero to false. -/
theorem zero_false (z : Bool) : exactOne z z (!z) ↔ z = false := by
  cases z <;> simp [exactOne, bit]

def outputs (initial : Bool) : List Bool → List Bool
  | [] => []
  | b :: rest => (initial || b) :: outputs (initial || b) rest

/-- Exact-one clauses for the middle choices, followed by the last choice. -/
def valid (initial last : Bool) : List Bool → List Bool → Prop
  | [], [] => exactOne initial last false
  | b :: rest, out :: remaining =>
      exactOne initial b (!out) ∧ valid out last rest remaining
  | _, _ => False

/-- No choices are lost and the prefix values have exactly one extension. -/
theorem prefix_extension (initial last : Bool) (middle states : List Bool) :
    valid initial last middle states ↔
      bit initial + bitSum middle + bit last = 1 ∧ states = outputs initial middle := by
  induction middle generalizing initial states with
  | nil =>
    cases states <;> simp [valid, outputs, exactOne, bitSum, bit]
  | cons b rest ih =>
    cases states with
    | nil => simp [valid, outputs]
    | cons out remaining =>
      cases initial <;> cases b <;> cases out <;>
        simp [valid, outputs, exactOne, bitSum, bit, ih] <;> omega

end NPFormal.SelectorPrefix
