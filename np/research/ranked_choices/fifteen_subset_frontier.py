"""Vertex and edge frontiers for the guarded 15-times-power-of-two counts."""

from dataclasses import dataclass
from itertools import product

from np.classic import ExactCover, VertexSubset
from np.families.set_matching import SetPacking, ThreeMatching
from np.graphs import Graph
from np.reductions import Reduction

from . import fifteen, fifteen_subset
from ..long_walks import complete_rank, ranked_fifteen


_SHAPES = ((), ((0, 1),), ((0, 1), (0, 2)), ((0, 1), (2, 3)))
_CORES = tuple(
    tuple(bits for bits in product((False, True), repeat=width)
          if all(not (bits[a] and bits[b]) for a, b in edges))
    for edges, width in zip(_SHAPES, (0, 2, 3, 4), strict=True)
)
_WEIGHTS = tuple(tuple(map(sum, words)) for words in _CORES)


@dataclass(frozen=True)
class Layout:
    n: int
    threshold: int
    factor: int
    shape: int | None

    @property
    def edges(self):
        return fifteen_subset._EDGES if self.shape is None else _SHAPES[self.shape]


def _tails(limit):
    rows = [(1, 0)]
    for n in range(1, limit + 1):
        prev = rows[-1]
        rows.append((1 << n, *(prev[k] + prev[k-1] for k in range(1, n+1)), 0))
    return rows


def layouts(b, max_vertices, *, strict=False):
    """Return all undominated size points through the given vertex budget."""
    if b < 0 or max_vertices < 0:
        raise ValueError('exponent and vertex budget must be nonnegative')
    source_count = 15 << b
    minimum = b + 4 + strict
    if max_vertices < minimum:
        return ()
    rows = _tails(max_vertices)
    best_edges = 4
    answer = []
    for n in range(minimum, max_vertices + 1):
        candidates = [Layout(n, 0, 2 if strict else 1, None)] if n == minimum + 1 else []
        for shape, (words, weights, edges) in enumerate(zip(_CORES, _WEIGHTS, _SHAPES, strict=True)):
            if len(edges) >= best_edges:
                break
            free = n - len(words[0])
            row = rows[free]
            for k in range(n + 1):
                count = sum(row[need] for weight in weights if (need := max(k-weight, 0)) <= free)
                factor, remainder = divmod(count, source_count)
                if remainder == 0 and (factor > 1 if strict else factor == 1):
                    candidates.append(Layout(n, k, factor, shape))
        if candidates:
            edge_count = min(len(layout.edges) for layout in candidates)
            if edge_count < best_edges:
                answer.extend(layout for layout in candidates if len(layout.edges) == edge_count)
                best_edges = edge_count
            if best_edges == 0:
                break
    return tuple(answer)


def _sparse_codec(layout):
    words = _CORES[layout.shape]
    weights = _WEIGHTS[layout.shape]
    free = layout.n - len(words[0])
    counts = _tails(free)[free]
    requirements = tuple(max(layout.threshold - weight, 0) for weight in weights)
    codecs = {need: fifteen_subset._threshold_codec(free, need)
              for need in set(requirements) if need <= free}
    offsets = {}
    blocks = []
    end = 0
    for prefix, need in zip(words, requirements, strict=True):
        if need in codecs:
            unrank, rank = codecs[need]
            offsets[prefix] = end, rank
            end += counts[need]
            blocks.append((end, prefix, unrank))

    def unrank(index):
        start = 0
        for stop, prefix, suffix in blocks:
            if index < stop:
                return prefix + suffix(index - start)
            start = stop
        raise ValueError('graph witness index out of range')

    def rank(word):
        width = layout.n - free
        start, suffix = offsets[word[:width]]
        return start + suffix(word[width:])

    return unrank, rank


def build(source, *, kind='independent-set', max_vertices, contract='exact'):
    """Emit one counted reduction for each retained layout under the vertex budget."""
    if kind not in ('independent-set', 'vertex-cover'):
        raise ValueError('the physical-edge frontier is for Independent Set or Vertex Cover')
    if contract not in ('exact', 'strict_division'):
        raise ValueError('expected an exact or strict-division counting contract')
    if isinstance(source, (ExactCover, VertexSubset, SetPacking, ThreeMatching)):
        source_id, plan, negate = fifteen.analyze(source)

        def orient(word):
            return tuple(not bit for bit in word) if negate else word

        count = plan.count
        rank = lambda w: plan.rank(orient(w))
        unrank = lambda i: orient(plan.unrank(i))
    else:
        source_id, walk = ranked_fifteen._walk_view(source)
        count = complete_rank.count(walk)
        rank = lambda w: complete_rank._rank(walk, w)
        unrank = lambda i: complete_rank._unrank(walk, i)
    b = ranked_fifteen.exponent(count)
    return tuple(_reduce(source, source_id, rank, unrank, kind, layout)
                 for layout in layouts(b, max_vertices, strict=contract == 'strict_division'))


def _reduce(source, source_id, rank, unrank, kind, layout):
    covers = kind == 'vertex-cover'
    n, k, factor = layout.n, layout.threshold, layout.factor
    target = VertexSubset(Graph(n, layout.edges, False), n-k if covers else k, kind)
    if layout.shape is None:
        encode_index, decode_index = fifteen_subset._inactive_codec(n-5)
    else:
        encode_index, decode_index = _sparse_codec(layout)

    def orient(word):
        return tuple(not bit for bit in word) if covers else word

    def encode(w, tag):
        if not source.accepts(w):
            raise ValueError('invalid source witness')
        return orient(encode_index(rank(w)*factor + tag))

    def decode(w):
        if not target.accepts(w):
            raise ValueError('invalid graph subset witness')
        i, tag = divmod(decode_index(orient(w)), factor)
        return unrank(i), tag

    shape = 'baseline' if layout.shape is None else str(layout.shape)
    return Reduction(f'{source_id}:ranked-fifteen:{kind}:frontier:{n}.{shape}.{k}.{factor}', source_id, kind,
                     source, target, 'bijective' if factor == 1 else 'constant_factor',
                     target.size, lambda w: decode(w)[0], lambda w: encode(w, 0),
                     {'count_factor': factor} if factor > 1 else None,
                     encode if factor > 1 else None, decode if factor > 1 else None)
