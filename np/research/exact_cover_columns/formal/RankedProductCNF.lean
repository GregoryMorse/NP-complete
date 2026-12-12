import DisjointCNF
import RankedCNF

/- The mixed-radix encoding places the least-significant digit first. -/

namespace NPFormal.RankedProductCNF

open GadgetSubstitution DisjointCNF LaminarRadix

def width : List Nat → Nat
  | [] => 0
  | d :: rest => OrdinalBits.width d + width rest

theorem width_sum (radices : List Nat) : width radices = (radices.map OrdinalBits.width).sum := by
  induction radices <;> simp [width, *]

def rows : (radices : List Nat) → Formula (Fin (width radices))
  | [] => []
  | d :: rest => join (RankedCNF.rows d) (rows rest)

def emit (radices : List Nat) : CNF := FiniteCNF.formula (width radices) (rows radices)

private def digitCode (radix : Nat) : WitnessEquiv (Fin radix) (Models (RankedCNF.rows radix)) :=
  (RankedCNF.exactCode radix).trans (FiniteCNF.formulaWitnesses _ _).symm

private def exchange (A B : Type) : WitnessEquiv (A × B) (B × A) where
  encode p := (p.2, p.1)
  decode p := (p.2, p.1)
  decode_encode _ := rfl
  encode_decode _ := rfl

def splitRank (radix rest : Nat) (positive : 0 < radix) :
    WitnessEquiv (Fin (radix * rest)) (Fin radix × Fin rest) :=
  (WitnessEquiv.finCast (Nat.mul_comm radix rest)).trans
    ((WitnessEquiv.finProduct rest radix positive).symm.trans (exchange _ _))

theorem rank_low (radix rest : Nat) (positive : 0 < radix) (r : Fin (radix * rest)) :
    ((splitRank radix rest positive).encode r).1.val = r.val % radix := by
  simp [splitRank, WitnessEquiv.trans, WitnessEquiv.symm, WitnessEquiv.finProduct, exchange]

theorem rank_high (radix rest : Nat) (positive : 0 < radix) (r : Fin (radix * rest)) :
    ((splitRank radix rest positive).encode r).2.val = r.val / radix := by
  simp [splitRank, WitnessEquiv.trans, WitnessEquiv.symm, WitnessEquiv.finProduct, exchange]

theorem rank_join (radix rest : Nat) (positive : 0 < radix) (p : Fin radix × Fin rest) :
    ((splitRank radix rest positive).decode p).val = p.2.val * radix + p.1.val := by
  simp [splitRank, WitnessEquiv.trans, WitnessEquiv.symm, WitnessEquiv.finProduct, exchange]

def rawCode : (radices : List Nat) → (∀ d ∈ radices, 0 < d) →
    WitnessEquiv (Fin radices.prod) (Models (rows radices))
  | [], _ => digitCode 1
  | d :: rest, live =>
    (splitRank d rest.prod (live d (by simp))).trans
      (((digitCode d).product (rawCode rest (fun j hm => live j (List.mem_cons_of_mem _ hm)))).trans
        (witnessJoin (RankedCNF.rows d) (rows rest)))

def code (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) :
    WitnessEquiv (Fin radices.prod) (Solutions satProblem (emit radices)) :=
  (rawCode radices live).trans (FiniteCNF.formulaWitnesses (width radices) (rows radices))

theorem encode_head (d : Nat) (rest : List Nat) (live : ∀ j ∈ d :: rest, 0 < j)
    (r : Fin (d :: rest).prod) (bit : Fin (OrdinalBits.width d)) :
    ((rawCode (d :: rest) live).encode r).val (bit.castAdd (width rest)) = (r.val % d).testBit bit.val := by
  let pair := (splitRank d rest.prod (live d (by simp))).encode r
  let liveRest := fun j hm => live j (List.mem_cons_of_mem _ hm)
  change ((witnessJoin (RankedCNF.rows d) (rows rest)).encode
    ((digitCode d).encode pair.1, (rawCode rest liveRest).encode pair.2)).val
      (bit.castAdd (width rest)) = _
  rw [DisjointCNF.encode_left]
  change ((RankedCNF.exactCode d).encode pair.1).val bit = _
  rw [RankedCNF.exactBit]
  exact congrArg (fun digit : Nat => digit.testBit bit.val) (rank_low d rest.prod (live d (by simp)) r)

theorem encode_tail (d : Nat) (rest : List Nat) (live : ∀ j ∈ d :: rest, 0 < j)
    (r : Fin (d :: rest).prod) (bit : Fin (width rest)) :
    ((rawCode (d :: rest) live).encode r).val (bit.natAdd (OrdinalBits.width d)) =
      ((rawCode rest (fun j hm => live j (List.mem_cons_of_mem _ hm))).encode
        ((splitRank d rest.prod (live d (by simp))).encode r).2).val bit := by
  let pair := (splitRank d rest.prod (live d (by simp))).encode r
  let liveRest := fun j hm => live j (List.mem_cons_of_mem _ hm)
  change ((witnessJoin (RankedCNF.rows d) (rows rest)).encode
    ((digitCode d).encode pair.1, (rawCode rest liveRest).encode pair.2)).val
      (bit.natAdd (OrdinalBits.width d)) = _
  rw [DisjointCNF.encode_right]

theorem decode_step (d : Nat) (rest : List Nat) (live : ∀ j ∈ d :: rest, 0 < j)
    (model : Models (rows (d :: rest))) :
    let slice := (witnessJoin (RankedCNF.rows d) (rows rest)).decode model
    ((rawCode (d :: rest) live).decode model).val =
      ((rawCode rest (fun j hm => live j (List.mem_cons_of_mem _ hm))).decode slice.2).val * d +
        packSum slice.1.val := by
  dsimp only
  change ((splitRank d rest.prod (live d (by simp))).decode (_, _)).val = _
  rw [rank_join] <;> rfl

def lengths (radices : List Nat) : List Nat :=
  radices.flatMap (fun d => if d = 0 then [0] else RankedCNF.cutoffLengths (OrdinalBits.width d) (d-1))

theorem row_lengths (radices : List Nat) : (rows radices).map List.length = lengths radices := by
  induction radices with
  | nil => rfl
  | cons d rest ih =>
    have head : (RankedCNF.rows d).map List.length =
        if d = 0 then [0] else RankedCNF.cutoffLengths (OrdinalBits.width d) (d-1) := by
      by_cases zero : d = 0 <;> simp [RankedCNF.rows, zero, RankedCNF.cutoff_lengths]
    change (join (RankedCNF.rows d) (rows rest)).map List.length = _
    rw [DisjointCNF.join_lengths (RankedCNF.rows d) (rows rest), head, ih] <;> rfl

theorem emitted_lengths (radices : List Nat) :
    (emit radices).clauses.map List.length = lengths radices := by
  simpa [emit, FiniteCNF.formula, List.map_map, Function.comp_def] using row_lengths radices

theorem emitted_count (radices : List Nat) (live : ∀ d ∈ radices, 0 < d) :
    CountCubes.count (evaluate .cnf (rows radices)) = radices.prod := by
  let entries := FiniteModels.filterEnumeration (CanonicalColumns.columns (width radices))
    (evaluate .cnf (rows radices))
  calc
    _ = entries.values.length := (FiniteModels.filterEnumeration_length _ _).symm
    _ = (finEnumeration radices.prod).values.length :=
      witness_count_eq (rawCode radices live).symm entries (finEnumeration radices.prod)
    _ = radices.prod := by simp [finEnumeration]

end NPFormal.RankedProductCNF
