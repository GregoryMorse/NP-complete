"""Compare both prefix variants and their complete tiny witness sets."""
from collections import Counter
from itertools import product
import json

from np.model import CNF
from np.reductions import cnf_to_3cnf
from np.formal.check_sat_subset_sum import bits, code


def cases():
    for k in range(6):
        for row in product((-1, 1, -2, 2), repeat=k):
            yield 2, (row,)
    yield from [(0, ()), (0, ((),)), (0, ((), ())), (3, ())]
    all_eight = tuple(tuple(i if not mask & (1 << (i - 1)) else -i for i in range(1, 4))
                      for mask in range(8))
    yield 3, all_eight
    yield 3, all_eight[:7]
    yield 4, ((1, 2, 3, 4),)
    yield 4, ((1, 2, 3, 4), (-1, -2, -3, -4))


def check(output):
    rows = [json.loads(line) for line in output.splitlines()]
    profiles = tuple(cases())
    assert len(rows) == len(profiles)
    stats = dict(profiles=len(rows), source_worlds=0, target_worlds_each_variant=0,
                 positive_exact=0, positive_strict_increase=0, false_profiles=0,
                 nonuniform_fiber_profiles=0, or4_counts=[])
    for row, (n, clauses) in zip(rows, profiles):
        source = CNF(n, clauses)
        decision = cnf_to_3cnf(source, parsimonious=False)
        exact = cnf_to_3cnf(source, parsimonious=True)
        assert row['n'] == n and row['source'] == [list(c) for c in clauses]
        assert row['target_n'] == decision.target.nvars == exact.target.nvars
        assert row['decision_rows'] == [list(c) for c in decision.target.clauses]
        assert row['exact_rows'] == [list(c) for c in exact.target.clauses]
        assert decision.target.size == decision.predicted_size
        assert exact.target.size == exact.predicted_size
        originals = [u for u in range(2**n) if source.accepts(bits(u, n))]
        assert row['source_models'] == originals
        width = row['target_n']
        exact_models = []
        projections = []
        for v in range(2**width):
            target_word = bits(v, width)
            if exact.target.accepts(target_word):
                old = exact.decode(target_word)
                assert exact.encode(old) == target_word
                exact_models.append(v)
            if decision.target.accepts(target_word):
                old = decision.decode(target_word)
                assert source.accepts(old)
                projections.append([v, code(old)])
        assert row['exact_models'] == exact_models
        assert row['projections'] == projections
        assert {u for _, u in projections} == set(originals)
        assert {code(exact.encode(bits(u, n))) for u in originals} == set(exact_models)
        fibers = Counter(u for _, u in projections)
        stats['source_worlds'] += 2**n
        stats['target_worlds_each_variant'] += 2**width
        stats['positive_exact'] += bool(originals)
        stats['false_profiles'] += not originals
        stats['positive_strict_increase'] += len(projections) > len(originals) > 0
        stats['nonuniform_fiber_profiles'] += len(set(fibers.values())) > 1
        if clauses == ((1, 2, 3, 4),):
            stats['or4_counts'] = [len(originals), len(exact_models), len(projections)]
    assert stats['or4_counts'] == [15, 15, 24]
    return stats
