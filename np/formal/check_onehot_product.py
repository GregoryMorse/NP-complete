"""Compare the concrete rectangular compiler with its Python emitter."""

import json
from itertools import product

from np.formal.check_indexed_cover import mask, word
from np.formal.check_numeric_ilp import strict_equal
from np.research.exact_cover_columns.onehot_product import block, product_cost


def cases():
    for d, r, c in product(range(6), range(1, 4), range(1, 4)):
        if d <= r * c:
            yield d, r, c
    yield from ((3, 4, 5), (7, 4, 4), (17, 4, 5), (63, 7, 9), (64, 8, 8), (65, 8, 9))


def write_fixtures(path):
    path.write_text(json.dumps([[d, [r, c]] for d, r, c in cases()]), encoding='utf-8')
    return path


def replay(output):
    lines = iter(output.splitlines())
    stats = dict(profiles=0, source_units=0, target_worlds=0, forward=0, reverse=0)
    for d, r, c in cases():
        native = block(d, (r, c))
        f = native.cnf
        n = f.nvars
        want = product_cost(d, r, c)
        assert (n, f.size.clauses, f.size.literals) == (d + want.helpers, want.clauses, want.literals)
        source = []
        for i in range(d):
            x = word(d, 1 << i)
            out = native.extend(x)
            assert f.accepts(out) and out[:d] == x
            source.append([1 << i, mask(out), 1 << i])
        complete = (1 << n) if n <= 14 else 0
        target = []
        for i in range(complete):
            v = word(n, i)
            if f.accepts(v):
                x = v[:d]
                assert sum(x) == 1 and native.extend(x) == v
                target.append([i, mask(x), i])
        if complete:
            assert sorted(target) == sorted([b, a, b] for a, b, _ in source)
        expected = dict(clauses=list(map(list, f.clauses)), size=[n, want.clauses, want.literals, f.parameters['k']],
                        source=source, target=target, target_worlds=complete)
        strict_equal(json.loads(next(lines)), expected)
        stats['profiles'] += 1
        stats['source_units'] += d
        stats['target_worlds'] += complete
        stats['forward'] += len(source)
        stats['reverse'] += len(target)
    assert next(lines, None) is None
    return stats
