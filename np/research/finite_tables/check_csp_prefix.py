"""Compare the C06 prefix migration with the registered Boolean tables."""
from itertools import product
import json
from pathlib import Path
import sys

from np.formal.check_sat_subset_sum import bits, code
from np.model import CNF
from np.reductions import count_factor
from np.research.boolean_tables.verify import sources as short_sources
from np.transforms.constraints import sat_to_csp


def inputs():
    yield from short_sources()
    alphabet = (-2, -1, 1, 2)
    for width in (4, 5):
        for row in product(alphabet, repeat=width):
            yield CNF(2, (row,))
    yield from (
        CNF(4, ()),
        CNF(4, ((),)),
        CNF(4, ((1, 2, 3, 4), (-1, -2, -3, -4))),
        CNF(4, ((1, 1, -2, -2, 4, 3), (1, -1, 2), (-3,), (1, 1, -2, -2, 4, 3))),
    )


def check(text):
    observed = [json.loads(line) for line in text.splitlines()]
    formulas = list(inputs())
    assert len(observed) == len(formulas)
    stats = dict(profiles=len(formulas), source_worlds=0, target_worlds=0, inverse_pairs=0)
    for p, (n, domains, tables, forward, backward) in zip(formulas, observed):
        reference = sat_to_csp(p)
        target = reference.target
        assert count_factor(reference) == 1
        assert n == len(target.domains) and domains == [list(d) for d in target.domains]
        assert [(tuple(scope), tuple(map(tuple, rows))) for scope, rows in tables] == list(target.tables)
        assert reference.predicted_size == target.size
        helper_count = sum(max(0, len(row)-2) for row in p.clauses)
        assert n == p.nvars+helper_count and len(tables) == len(p.clauses)+helper_count
        assert all(len(scope) <= 3 for scope, _ in tables)
        good_source = []
        for u in range(2**p.nvars):
            w = bits(u, p.nvars)
            if p.accepts(w):
                lifted = reference.encode(w)
                assert target.accepts(lifted) and reference.decode(lifted) == w
                good_source.append([u, list(lifted), u])
        good_target = []
        for u in range(2**n):
            w = tuple(map(int, bits(u, n)))
            if target.accepts(w):
                recovered = reference.decode(w)
                assert p.accepts(recovered) and reference.encode(recovered) == w
                good_target.append([u, code(recovered), list(w)])
        assert forward == good_source and backward == good_target
        assert len(forward) == len(backward)
        stats['source_worlds'] += 2**p.nvars
        stats['target_worlds'] += 2**n
        stats['inverse_pairs'] += len(forward)
    return stats


if __name__ == '__main__':
    action, filename = sys.argv[1:]
    path = Path(filename)
    if action == 'inputs':
        path.write_text(json.dumps([[row.nvars, row.clauses] for row in inputs()]), encoding='utf-8')
    elif action == 'check':
        print(check(path.read_text(encoding='utf-8')))
    else:
        raise ValueError(action)
