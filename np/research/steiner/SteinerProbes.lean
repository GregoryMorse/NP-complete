import SteinerBridge
import NPFormal.Testing.ExactCoverRouteProbes

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerProbes
open Lean CSPRouteProbes SteinerBridge

theorem edge_mem {p : IndexedExactCover.Instance} (edge : Edge p) : edge ∈ edges p := by
  cases edge with
  | root r =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
  | incidence r e on =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨r, List.mem_finRange r, List.mem_filterMap.mpr ⟨e, List.mem_finRange e, ?_⟩⟩
      simp [on]

def data (q : Network) : Json :=
  let p := q.cover
  let tape := edges p
  let b_w := BinaryWidths.width (maximumWeight q)
  let b_B := BinaryWidths.width q.budget
  Json.mkObj [
    ("n_v", toJson (1 + p.rows + p.elements)),
    ("m_e", toJson tape.length),
    ("r", toJson (p.elements + 1)),
    ("B", toJson q.budget),
    ("b_w", toJson b_w),
    ("b_B", toJson b_B),
    ("integer_payload_bits", toJson (tape.length * b_w + b_B)),
    ("witness_bits", toJson tape.length),
    ("edges", toJson (tape.map endpoints)),
    ("terminals", toJson (0 :: (List.finRange p.elements).map (fun e => 1 + p.rows + e.val))),
    ("weights", toJson (tape.map (weight q)))]

def readWord (p : IndexedExactCover.Instance) (mask : Nat) (edge : Edge p) : Bool :=
  mask.testBit ((edges p).idxOf edge)

def codeWord (p : IndexedExactCover.Instance) (word : Edge p → Bool) : Nat :=
  BitCodes.encode (edges p).length (fun i => word ((edges p).get i))

def acceptedMask (q : Network) (mask : Nat) : Option (Solutions problem q) := do
  if budget : q.budget = q.cover.elements * (q.penalty + 1) then
    let word := readWord q.cover mask
    let code := decode word
    letI := ExactCoverRouteProbes.validDecision q.cover code
    if good : IndexedExactCover.valid q.cover code then
      if same : (edges q.cover).all (fun edge => encode q.cover code edge == word edge) = true then
        let recovered : encode q.cover code = word := funext (fun e =>
          eq_of_beq (List.all_eq_true.mp same e (edge_mem e)))
        let accepted : accepts q word := by
          rw [← recovered]
          have h := encode_accepts q.cover q.penalty code good
          exact ⟨h.1, by simpa [cost, withPenalty, budget] using h.2⟩
        some ⟨word, accepted⟩
      else none
    else none
  else none

def view : View problem where
  samples := []
  data := data
  worlds q := 2 ^ (edges q.cover).length
  models q := (List.range (2 ^ (edges q.cover).length)).filterMap (acceptedMask q)
  word q w := toJson (codeWord q.cover w.val)

def direct : View IndexedExactCover.problem :=
  { ExactCoverRouteProbes.coverView with samples :=
      (show List IndexedExactCover.Instance from ExactCoverRouteProbes.coverView.samples) ++
        [ExactCoverRouteProbes.fromRows 3 [[0, 1, 2]],
         ExactCoverRouteProbes.fromRows 1 [[0]],
         ExactCoverRouteProbes.fromRows 2 [[0], [1], []]] }

end NPFormal.SteinerProbes
