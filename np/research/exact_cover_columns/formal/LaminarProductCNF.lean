import LaminarCNFRoute
import RankedProductCNF

/- Retain the source block digits as contiguous target bit fields. -/

namespace NPFormal.LaminarProductCNF

open LaminarSupports LaminarAnalyze LaminarRank LaminarSparseRank

def radices (p : SparseCover.Instance) (blocks : List (Support p.rows.length)) : List Nat :=
  blockWidths blocks ++ [2 ^ freeWidth (indexedColumns (SparseCover.indexed p))]

theorem radix_product (p : SparseCover.Instance) (blocks : List (Support p.rows.length)) :
    (radices p blocks).prod = LaminarCNFRoute.count p blocks := by
  simp [radices, LaminarCNFRoute.count, sourceCount, List.prod_append] <;> rfl

theorem positive_radices (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) : ∀ d ∈ radices p blocks, 0 < d := by
  have valid := analyzeSparse_spec p
  rw [ranked] at valid
  intro d member
  rcases List.mem_append.mp member with inBlock | free
  · exact positive_widths valid.2.2 valid.1 d inBlock
  · have eq := List.mem_singleton.mp free
    rw [eq]
    exact Nat.two_pow_pos _

def exactRanked (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) :
    WitnessEquiv (Solutions SparseCover.problem p)
      (Solutions satProblem (RankedProductCNF.emit (radices p blocks))) :=
  (sparseRank p blocks ranked).trans
    ((WitnessEquiv.finCast (radix_product p blocks).symm).trans
      (RankedProductCNF.code (radices p blocks) (positive_radices p blocks ranked)))

def compile (p : SparseCover.Instance) :
    Option (Σ target : CNF, WitnessEquiv (Solutions SparseCover.problem p) (Solutions satProblem target)) :=
  match h : analyzeSparse p with
  | .infeasible => some ⟨RankedCNF.emit 0, LaminarCNFRoute.exactInfeasible p h⟩
  | .crossing => none
  | .ranked blocks => some ⟨RankedProductCNF.emit (radices p blocks), exactRanked p blocks h⟩

end NPFormal.LaminarProductCNF
