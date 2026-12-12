"""Exact native and chained width-three routes for the LW02 family."""

from dataclasses import replace
from math import comb

from np.model import CNF
from np.reductions import cnf_to_3cnf
from np.research.mixed_radix import guarded_prefix
from np.transforms.walks import longest_walk_to_cnf


RECIPES = ('compact', 'guarded', 'full')
OBJECTIVES = ('n', 'm', 'L', 'k')


def size(reduction):
    q = reduction.target.parameters
    return tuple(q[k] for k in OBJECTIVES)


def _through(prefix, suffix):
    return replace(suffix, source=prefix.source, source_id=prefix.source_id,
                   encode=lambda word: suffix.encode(prefix.encode(word)),
                   decode=lambda word: prefix.decode(suffix.decode(word)))


def plans(source):
    """Use the native route as fallback when the raw CNF cannot use the short chain."""
    compact = longest_walk_to_cnf(source, width_three=True, domain_encoding='compact')
    raw = longest_walk_to_cnf(source)
    if source.graph.edges and guarded_prefix.has_pair_guards(raw.target):
        guarded = _through(raw, guarded_prefix.build(raw.target))
    else:
        guarded = compact
    full = _through(raw, cnf_to_3cnf(raw.target))
    return dict(compact=compact, guarded=guarded, full=full)


def frontier(costs):
    """Keep every route whose completed size vector is nondominated."""
    return tuple(k for k, s in costs.items() if not any(
        t != s and all(x <= y for x, y in zip(t, s, strict=True)) for t in costs.values()))


def row_totals(source):
    """On the live branch, return exact auxiliary and clause-gap totals."""
    n = source.graph.nvertices
    lower = source.minimum
    arities = ((lower, n), (n - lower, n + 1))
    return (sum(c * max(d - 3, 0) for c, d in arities),
            sum(c * comb(max(d - 3, 0), 2) for c, d in arities))


def factor_two(exact):
    """Append one unconstrained tag while retaining the ordinary prefix codec."""
    if exact.counting != 'bijective':
        raise ValueError('the independent tag requires an exact reduction')
    target = CNF(exact.target.nvars + 1, exact.target.clauses)

    def encode_tagged(word, tag):
        return (*exact.encode(word), bool(tag))

    def decode_tagged(word):
        if not target.accepts(word):
            raise ValueError('invalid tagged target witness')
        return exact.decode(word[:-1]), int(word[-1])

    return replace(exact, id=f'{exact.id}:tag2', target=target, predicted_size=target.size,
                   counting='constant_factor', metadata={'count_factor': 2},
                   encode=lambda word: encode_tagged(word, 0), decode=lambda word: decode_tagged(word)[0],
                   encode_tagged=encode_tagged, decode_tagged=decode_tagged)
