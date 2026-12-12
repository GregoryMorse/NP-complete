"""Direct ranked 3-coloring targets with labeled and normalized witnesses."""

from itertools import product

from np.classic import ExactCover, VertexSubset
from np.families.coloring import Coloring
from np.families.set_matching import SetPacking, ThreeMatching
from np.graphs import Graph
from np.reductions import Reduction

from . import fifteen
from ..long_walks import complete_rank, ranked_fifteen


_CYCLE = ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4))
_LABELED = tuple(
    w for w in (digits[::-1] for digits in product(range(3), repeat=5))
    if all(w[u] != w[v] for u, v in _CYCLE)
)
_NORMALIZED = tuple(w for w in _LABELED if w[:2] == (0, 1))


def codec(b, *, normalized, contract):
    """Return the target, uniform factor and both ordinal maps."""
    kind = 'normalized-3-coloring' if normalized else '3-coloring'
    if contract == 'decision':
        return Coloring(Graph(0, (), False), 3, kind=kind), 1, lambda i, t: (), lambda w: (0, 0)
    if contract not in ('exact', 'strict_division'):
        raise ValueError('unknown counting contract')
    strict = contract == 'strict_division'
    if b == 0 and not normalized and not strict:
        raise ValueError('a labeled 3-coloring cannot have exactly fifteen witnesses')

    table = _NORMALIZED if normalized else _LABELED
    leaves = b if normalized else max(0, b - 1)
    factor = (2 if not normalized and b == 0 else 3) if strict else 1
    n = 5 + leaves + normalized + (factor == 3)
    target = Coloring(Graph(n, _CYCLE + tuple((0, 5 + j) for j in range(leaves)), False), 3, kind=kind)

    def encode(index, tag):
        extra = ()
        if factor == 2:
            index = 2 * index + tag
        if normalized:
            index, color = divmod(index, 3)
            extra = (color,)
        if factor == 3:
            extra += (tag,)
        digit, bits = divmod(index, 1 << leaves)
        core = table[digit]
        tail = tuple((core[0] + 1 + (bits >> j & 1)) % 3 for j in reversed(range(leaves)))
        return core + tail + extra

    def decode(word):
        core = word[:5]
        index = table.index(core)
        for color in word[5:5 + leaves]:
            index = 2 * index + (color - core[0] - 1) % 3
        if normalized:
            index = 3 * index + word[5 + leaves]
        if factor == 2:
            return divmod(index, 2)
        return index, word[-1] if factor == 3 else 0

    return target, factor, encode, decode


def _reduce(source, source_id, count, rank, unrank, normalized, contract):
    target, factor, encode_index, decode_index = codec(
        ranked_fifteen.exponent(count), normalized=normalized, contract=contract
    )
    decision = contract == 'decision'

    def encode(w, tag):
        if not source.accepts(w):
            raise ValueError('invalid source witness')
        return encode_index(0 if decision else rank(w), tag)

    def decode(w):
        if not target.accepts(w):
            raise ValueError('invalid coloring witness')
        i, tag = decode_index(w)
        return unrank(i), tag

    counting = 'decision_only' if decision else 'bijective' if factor == 1 else 'constant_factor'
    return Reduction(f'{source_id}:ranked-fifteen:{target.kind}:{contract}', source_id,
                     target.kind, source, target, counting, target.size,
                     lambda w: decode(w)[0], lambda w: encode(w, 0),
                     {'count_factor': factor} if factor > 1 else None,
                     encode if factor > 1 else None, decode if factor > 1 else None)


def build(source, *, normalized=False, contract='exact'):
    """Reduce a guarded ranked choice, walk, cycle or tour."""
    if isinstance(source, (ExactCover, VertexSubset, SetPacking, ThreeMatching)):
        source_id, plan, negate = fifteen.analyze(source)

        def convert(mask):
            return tuple(not bit for bit in mask) if negate else mask

        return _reduce(source, source_id, plan.count, lambda w: plan.rank(convert(w)),
                       lambda i: convert(plan.unrank(i)), normalized, contract)
    source_id, walk = ranked_fifteen._walk_view(source)
    return _reduce(source, source_id, complete_rank.count(walk),
                   lambda w: complete_rank._rank(walk, w),
                   lambda i: complete_rank._unrank(walk, i), normalized, contract)
