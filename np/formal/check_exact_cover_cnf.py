"""Independent accounting and witness replay for the six registered Cover encoders."""

import json
from itertools import product
from math import comb

from np.classic import ExactCover
from np.formal.check_indexed_cover import mask, word
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.exact_cover_columns.check import incidence_cases
from np.solvers import models


MODES = ('auto', 'direct', 'counter')


def cases():
    yield from incidence_cases()
    for frequency in range(5, 11):
        yield ExactCover(1, ((0,),) * frequency)
        yield ExactCover(2, ((0, 1),) * (frequency - 1) + ((1,), ()))
        yield ExactCover(3, ((0,),) * frequency)
    yield ExactCover(129, (tuple(range(129)), (128,), (128, 128), ()))
    wide = (1 << 512) - 1
    yield ExactCover(wide, ((0, wide - 1), (), (wide - 1,)))


def write_fixtures(path):
    path.write_text(json.dumps([[p.universe, p.sets] for p in cases()]), encoding='utf-8')
    return path


def expected_size(p, three, mode):
    if len({e for row in p.sets for e in row}) < p.universe:
        return [0, 1, 0, 0, 1, 0]
    n, m, literals, width = len(p.sets), 0, 0, 0
    for element in range(p.universe):
        present = sum(element in row for row in p.sets)
        if present > 3 and (three or mode == 'counter' or (mode == 'auto' and present >= 7)):
            n += present - 3
            m += 4 * present - 8
            literals += 9 * present - 18
            width = max(width, 3)
        else:
            m += 1 + comb(present, 2)
            literals += present ** 2
            width = max(width, present)
    return [n, m, literals, width, max(1, n.bit_length()), n]


def profile(p, three, mode, source):
    key = f'X02-{"3sat" if three else "sat"}' + (f'-{mode}' if mode != 'auto' else '')
    r = build_reduction(key, p)
    q = r.target
    size = [q.parameters[k] for k in ('n', 'm', 'L', 'k', 'variable_id_bits', 'witness_bits')]
    assert size == expected_size(p, three, mode)
    assert not three or q.is_3cnf
    forward = []
    images = set()
    for a in source:
        b = r.encode(a)
        assert q.accepts(b) and r.decode(b) == a and b not in images
        images.add(b)
        forward.append([mask(a), mask(b), mask(r.decode(b))])
    n = q.nvars
    target_worlds = (1 << n) if n <= 12 else 0
    expected = (word(n, i) for i in range(target_worlds)) if target_worlds else models(q)
    accepted = {w for w in expected if q.accepts(w)}
    assert accepted == images
    reverse = []
    for b in sorted(accepted, key=mask):
        a = r.decode(b)
        assert p.accepts(a) and r.encode(a) == b
        if target_worlds:
            reverse.append([mask(b), mask(a), mask(r.encode(a))])
    return dict(clauses=list(map(list, q.clauses)), size=size, source=forward, target=reverse,
                target_worlds=target_worlds)


def replay(output=None):
    observed = iter(output.splitlines()) if output is not None else None
    stats = dict(profiles=0, source_worlds=0, target_worlds=0, forward=0, reverse=0, whole_solver_profiles=0)
    for p in cases():
        source = [w for i in range(1 << len(p.sets)) if p.accepts(w := word(len(p.sets), i))]
        narrow = []
        for three, mode in product((False, True), MODES):
            row = profile(p, three, mode, source)
            if observed is not None:
                strict_equal(json.loads(next(observed)), row)
            if three:
                narrow.append(row)
            stats['profiles'] += 1
            stats['source_worlds'] += 1 << len(p.sets)
            stats['target_worlds'] += row['target_worlds']
            stats['forward'] += len(row['source'])
            stats['reverse'] += len(row['target'])
            stats['whole_solver_profiles'] += row['target_worlds'] == 0
        assert narrow[0] == narrow[1] == narrow[2]
    if observed is not None:
        assert next(observed, None) is None
    return stats


if __name__ == '__main__':
    limit_memory(90)
    print(replay(), peak_memory(), flush=True)
