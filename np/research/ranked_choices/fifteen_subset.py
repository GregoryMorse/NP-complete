"""Use guarded ranks to build minimum-order graph subset instances."""

from itertools import combinations
from math import comb

from np.classic import KINDS, ExactCover, VertexSubset
from np.families.set_matching import SetPacking, ThreeMatching
from np.graphs import Graph
from np.reductions import Reduction

from . import fifteen
from ..long_walks import complete_rank, ranked_fifteen


_EDGES = ((0, 1), (2, 3), (2, 4))
_CORE = tuple(mask for mask in range(32) if all(not (mask >> u & mask >> v & 1) for u, v in _EDGES))


def _boundary(exponent):
    n = exponent + 4
    expected = 15 << exponent
    total = 0
    for k in range(n, -1, -1):
        total += comb(n, k)
        if total == expected:
            return k
        if total > expected:
            break
    return None


def _threshold_codec(n, k):
    # Each row ends with zero, the count immediately above its maximum threshold.
    counts = [(1, 0)]
    for width in range(1, n + 1):
        previous = counts[-1]
        counts.append((1 << width, *(previous[j] + previous[j - 1] for j in range(1, width + 1)), 0))

    def unrank(index):
        required = k
        bits = []
        for width in range(n - 1, -1, -1):
            without = counts[width][required] if required <= width else 0
            take = index >= without
            bits.append(take)
            if take:
                index -= without
                required = max(0, required - 1)
        return tuple(bits)

    def rank(word):
        required = k
        index = 0
        for width, take in zip(range(n - 1, -1, -1), word, strict=True):
            if take:
                if required <= width:
                    index += counts[width][required]
                required = max(0, required - 1)
        return index

    return unrank, rank


def _inactive_codec(exponent):
    def unrank(index):
        digit, rest = divmod(index, 1 << exponent)
        return (tuple(bool(_CORE[digit] >> i & 1) for i in range(5))
                + tuple(bool(rest >> i & 1) for i in range(exponent)))

    def rank(word):
        mask = sum(1 << i for i, bit in enumerate(word[:5]) if bit)
        rest = sum(1 << i for i, bit in enumerate(word[5:]) if bit)
        return (_CORE.index(mask) << exponent) | rest

    return unrank, rank


def codec(b, *, kind, layout, contract):
    """Return one graph layout and its two indexed witness maps."""
    if kind not in KINDS or layout not in ('order', 'inactive'):
        raise ValueError('unknown graph subset target or layout')
    if contract == 'decision':
        return VertexSubset(Graph(0, (), False), 0, kind), 1, lambda i, t: (), lambda w: (0, 0)
    if contract not in ('exact', 'strict_division'):
        raise ValueError('unknown counting contract')

    strict = contract == 'strict_division'
    exponent = b + strict
    threshold = _boundary(exponent) if layout == 'order' else None
    if threshold is None:
        n, threshold, conflicts = exponent + 5, 0, _EDGES
        encode_index, decode_index = _inactive_codec(exponent)
    else:
        n, conflicts = exponent + 4, ()
        encode_index, decode_index = _threshold_codec(n, threshold)

    if kind == 'clique':
        excluded = set(conflicts)
        edges = tuple(e for e in combinations(range(n), 2) if e not in excluded)
    else:
        edges = conflicts
    covers = kind == 'vertex-cover'
    target = VertexSubset(Graph(n, edges, False), n - threshold if covers else threshold, kind)
    factor = 2 if strict else 1

    def orient(word):
        return tuple(not bit for bit in word) if covers else word

    def encode(index, tag):
        return orient(encode_index(index * factor + tag))

    def decode(word):
        return divmod(decode_index(orient(word)), factor)

    return target, factor, encode, decode


def _reduce(source, source_id, count, rank, unrank, kind, layout, contract):
    target, factor, encode_index, decode_index = codec(
        ranked_fifteen.exponent(count), kind=kind, layout=layout, contract=contract
    )
    decision = contract == 'decision'

    def encode(w, tag):
        if not source.accepts(w):
            raise ValueError('invalid source witness')
        return encode_index(0 if decision else rank(w), tag)

    def decode(w):
        if not target.accepts(w):
            raise ValueError('invalid graph subset witness')
        i, tag = decode_index(w)
        return unrank(i), tag

    counting = 'decision_only' if decision else 'bijective' if factor == 1 else 'constant_factor'
    return Reduction(f'{source_id}:ranked-fifteen:{kind}:{layout}:{contract}', source_id,
                     kind, source, target, counting, target.size,
                     lambda w: decode(w)[0], lambda w: encode(w, 0),
                     {'count_factor': factor} if factor > 1 else None,
                     encode if factor > 1 else None, decode if factor > 1 else None)


def build(source, *, kind='independent-set', layout='order', contract='exact'):
    """Reduce a guarded ranked choice, walk, cycle or tour."""
    if isinstance(source, (ExactCover, VertexSubset, SetPacking, ThreeMatching)):
        source_id, plan, negate = fifteen.analyze(source)

        def convert(mask):
            return tuple(not bit for bit in mask) if negate else mask

        return _reduce(source, source_id, plan.count, lambda w: plan.rank(convert(w)),
                       lambda i: convert(plan.unrank(i)), kind, layout, contract)
    source_id, walk = ranked_fifteen._walk_view(source)
    return _reduce(source, source_id, complete_rank.count(walk),
                   lambda w: complete_rank._rank(walk, w),
                   lambda i: complete_rank._unrank(walk, i), kind, layout, contract)
