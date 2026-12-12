import DisjointILP
import RankedILPMinimum

/- Product of ordinary signed rank words, in least-significant-first block order. -/
namespace NPFormal.RankedProductILP

open BinaryILP

def emit : List Nat → Instance
  | [] => trueInstance
  | d :: rest => DisjointILP.join (RankedILPInterval.emit d) (emit rest)

def code : (radices : List Nat) → (∀ d ∈ radices, 0 < d) →
    WitnessEquiv (Fin radices.prod) (Solutions problem (emit radices))
  | [], _ =>
    { encode := fun _ => ⟨emptyWord, true_accepts emptyWord⟩
      decode := fun _ => ⟨0, by decide⟩
      decode_encode := fun r => Fin.ext (by
        have below : r.val < 1 := r.isLt
        change 0 = r.val
        omega)
      encode_decode := fun w => (true_unique w).symm }
  | d :: rest, live =>
    (RankedProductCNF.splitRank d rest.prod (live d (by simp))).trans
      (((RankedILPInterval.code d).product
        (code rest (fun j hm => live j (List.mem_cons_of_mem _ hm)))).trans
        (DisjointILP.code _ _))

theorem count_of_codec {p : Instance} {count : Nat}
    (codec : WitnessEquiv (Fin count) (Solutions problem p)) :
    ILPCountBounds.models p = count := by
  let entries := ILPCountBounds.modelEnumeration p
  calc
    _ = entries.values.length := (ILPCountBounds.modelEnumeration_length _).symm
    _ = (finEnumeration count).values.length := witness_count_eq codec.symm entries (finEnumeration count)
    _ = count := by simp [finEnumeration]

theorem count (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) :
    ILPCountBounds.models (emit radices) = radices.prod :=
  count_of_codec (code radices live)

def active (radix : Nat) : Nat := (CountRecoverySearch.splitTwos radix).2

def rowCount (radix : Nat) : Nat := if active radix = 1 then 0 else 1

def nonzeroCount (radix : Nat) : Nat := OrdinalBits.width (active radix)

def fieldWidth (radix : Nat) : Nat := RankedILPFields.coefficientWidth (active radix)

theorem digit_fields (d : Nat) (positive : 0 < d) :
    (RankedILPInterval.emit d).rows.length = rowCount d ∧
      nonzeros (RankedILPInterval.emit d) = nonzeroCount d ∧
      (RankedILPInterval.emit d).coefficientBits = fieldWidth d ∧
      (RankedILPInterval.emit d).rhsBits = 1 := by
  let parts := CountRecoverySearch.splitTwos d
  have parity := (CountRecoverySearch.splitTwos_spec d positive).2
  have oddPositive : 0 < parts.2 := by
    change 0 < (CountRecoverySearch.splitTwos d).2
    omega
  have sizes := RankedILPMinimum.positive_parameters parts.1 parts.2 oddPositive
  rw [RankedILPInterval.emit, ite_eq_left positive]
  exact ⟨sizes.2.1, sizes.2.2.1, sizes.2.2.2.1, sizes.2.2.2.2.1⟩

def maxField : List Nat → Nat
  | [] => 1
  | d :: rest => max (fieldWidth d) (maxField rest)

theorem fields (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) :
    (emit radices).n = (radices.map OrdinalBits.width).sum ∧
      (emit radices).rows.length = (radices.map rowCount).sum ∧
      nonzeros (emit radices) = (radices.map nonzeroCount).sum ∧
      (emit radices).coefficientBits = maxField radices ∧
      (emit radices).rhsBits = 1 := by
  induction radices with
  | nil =>
    obtain ⟨n, m, nz, coeff, rhs, _⟩ := true_parameters
    exact ⟨n, m, nz, coeff, rhs⟩
  | cons d rest ih =>
    obtain ⟨n, m, nz, coeff, rhs⟩ := ih (fun j hm => live j (List.mem_cons_of_mem _ hm))
    obtain ⟨dm, dnz, dc, db⟩ := digit_fields d (live d (by simp))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (RankedILPInterval.emit d).n + (emit rest).n = _
      rw [RankedILPInterval.vars, n]
      rfl
    · rw [emit, DisjointILP.join_rows, dm, m]
      rfl
    · rw [emit, DisjointILP.join_nonzeros, dnz, nz]
      rfl
    · change max (RankedILPInterval.emit d).coefficientBits (emit rest).coefficientBits = _
      rw [dc, coeff]
      rfl
    · change max (RankedILPInterval.emit d).rhsBits (emit rest).rhsBits = 1
      rw [db, rhs] <;> decide

theorem payload_formula (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) :
    payload (emit radices) =
      (radices.map OrdinalBits.width).sum * (radices.map rowCount).sum * maxField radices +
        (radices.map rowCount).sum := by
  obtain ⟨n, m, _, coeff, rhs⟩ := fields radices live
  rw [payload, m, coeff, rhs, Nat.mul_one, n]

end NPFormal.RankedProductILP
