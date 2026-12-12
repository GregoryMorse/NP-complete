import LaminarProductCNF
import LaminarILPInterval
import RankedILPMenu

/- Typed sparse Exact Cover witnesses for the signed binary ILP portfolio. -/
namespace NPFormal.LaminarILPPortfolio

open LaminarSupports LaminarAnalyze LaminarRank LaminarSparseRank

structure Compiled (p : SparseCover.Instance) where
  count : Nat
  rank : WitnessEquiv (Solutions SparseCover.problem p) (Fin count)
  portfolio : RankedILPPortfolio.Portfolio count

def compile (p : SparseCover.Instance) (budget : Nat) : Option (Compiled p) :=
  match h : analyzeSparse p with
  | .infeasible =>
    some ⟨0, (LaminarCNFRoute.exactInfeasible p h).trans (RankedCNF.exactCode 0).symm,
      ⟨[RankedILPPortfolio.interval 0], none⟩⟩
  | .crossing => none
  | .ranked blocks =>
    let radices := LaminarProductCNF.radices p blocks
    some ⟨radices.prod,
      (sparseRank p blocks h).trans (WitnessEquiv.finCast (LaminarProductCNF.radix_product p blocks).symm),
      RankedILPMenu.compile radices (LaminarProductCNF.positive_radices p blocks h) budget⟩

def exactCodec {p : SparseCover.Instance} (plan : Compiled p)
    (c : RankedILPPortfolio.Layout plan.count) :
    WitnessEquiv (Solutions SparseCover.problem p) (Solutions BinaryILP.problem c.target) :=
  plan.rank.trans c.codec

def taggedCodec {p : SparseCover.Instance} (plan : Compiled p)
    (c : RankedILPPortfolio.Tagged plan.count) :
    WitnessEquiv (Solutions SparseCover.problem p × Fin c.factor)
      (Solutions BinaryILP.problem c.layout.target) :=
  (plan.rank.product (WitnessEquiv.refl _)).trans c.codec

theorem exact_count {p : SparseCover.Instance} (plan : Compiled p)
    (c : RankedILPPortfolio.Layout plan.count) :
    ILPCountBounds.models c.target = plan.count :=
  RankedProductILP.count_of_codec c.codec

theorem tagged_count {p : SparseCover.Instance} (plan : Compiled p)
    (c : RankedILPPortfolio.Tagged plan.count) :
    ILPCountBounds.models c.layout.target = plan.count * c.factor ∧
      ILPCountBounds.models c.layout.target / c.factor = plan.count :=
  ⟨RankedProductILP.count_of_codec c.layout.codec, c.recover⟩

end NPFormal.LaminarILPPortfolio
