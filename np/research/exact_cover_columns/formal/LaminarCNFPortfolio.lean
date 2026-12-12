import LaminarProductCNF
import RankedCNFPortfolio

/- Ordinary sparse Exact Cover witnesses for every retained candidate. -/

namespace NPFormal.LaminarCNFPortfolio

open LaminarSupports LaminarAnalyze LaminarRank LaminarSparseRank

structure Compiled (p : SparseCover.Instance) where
  count : Nat
  rank : WitnessEquiv (Solutions SparseCover.problem p) (Fin count)
  portfolio : RankedCNFPortfolio.Portfolio count

def compile (p : SparseCover.Instance) (budget : Nat) : Option (Compiled p) :=
  match h : analyzeSparse p with
  | .infeasible =>
    some ⟨0, (LaminarCNFRoute.exactInfeasible p h).trans (RankedCNF.exactCode 0).symm,
      RankedCNFPortfolio.infeasible⟩
  | .crossing => none
  | .ranked blocks =>
    let radices := LaminarProductCNF.radices p blocks
    some ⟨radices.prod,
      (sparseRank p blocks h).trans (WitnessEquiv.finCast (LaminarProductCNF.radix_product p blocks).symm),
      RankedCNFPortfolio.compile radices (LaminarProductCNF.positive_radices p blocks h) budget⟩

def target {d : Nat} (c : RankedCNFPortfolio.Layout d) : CNF :=
  FiniteCNF.formula c.n c.rows

def exactCodec {p : SparseCover.Instance} (plan : Compiled p)
    (c : RankedCNFPortfolio.Layout plan.count) :
    WitnessEquiv (Solutions SparseCover.problem p) (Solutions satProblem (target c)) :=
  plan.rank.trans (c.codec.trans (FiniteCNF.formulaWitnesses c.n c.rows))

def taggedCodec {p : SparseCover.Instance} (plan : Compiled p)
    (c : RankedCNFPortfolio.Tagged plan.count) :
    WitnessEquiv (Solutions SparseCover.problem p × Fin c.factor)
      (Solutions satProblem (target c.layout)) :=
  (plan.rank.product (WitnessEquiv.refl _)).trans
    (c.codec.trans (FiniteCNF.formulaWitnesses c.layout.n c.layout.rows))

end NPFormal.LaminarCNFPortfolio
