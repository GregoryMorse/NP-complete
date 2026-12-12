"""Strict graph-subset layouts that eliminate every edge at counts 15 and 30."""

from np.classic import ExactCover, VertexSubset
from np.families.set_matching import SetPacking, ThreeMatching
from np.graphs import Graph
from np.reductions import Reduction

from . import fifteen
from .fifteen_subset import _threshold_codec
from ..long_walks.ranked_fifteen import exponent


def build(source, *, kind='independent-set'):
    """Keep the seven-vertex edge-free point on the small strict frontier."""
    if kind not in ('independent-set', 'vertex-cover'):
        raise ValueError('the edge-free strict frontier is for Independent Set or Vertex Cover')
    if not isinstance(source, (ExactCover, VertexSubset, SetPacking, ThreeMatching)):
        raise ValueError('expected a ranked choice source with 15 or 30 witnesses')
    source_id, plan, negate = fifteen.analyze(source)
    b = exponent(plan.count)
    if b > 1:
        raise ValueError('the seven-vertex target requires 15 or 30 source witnesses')
    factor = 8 >> b
    covers = kind == 'vertex-cover'
    target = VertexSubset(Graph(7, (), False), 5 if covers else 2, kind)
    unrank, rank = _threshold_codec(7, 2)

    def orient(mask, complement):
        return tuple(not bit for bit in mask) if complement else mask

    def encode(w, tag):
        if not source.accepts(w):
            raise ValueError('invalid source witness')
        i = plan.rank(orient(w, negate))
        return orient(unrank(i * factor + tag), covers)

    def decode(w):
        if not target.accepts(w):
            raise ValueError('invalid graph subset witness')
        i, tag = divmod(rank(orient(w, covers)), factor)
        return orient(plan.unrank(i), negate), tag

    return Reduction(f'{source_id}:ranked-fifteen:{kind}:edge-free-strict', source_id,
                     kind, source, target, 'constant_factor', target.size,
                     lambda w: decode(w)[0], lambda w: encode(w, 0), {'count_factor': factor},
                     encode, decode)
