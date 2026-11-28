"""Replay the indexed exact-cover compilers against registered Python reductions."""

import json

from np.formal.check_numeric_ilp import strict_equal
from np.registry import build_reduction
from np.research.exact_cover_columns.check import cases, clause_layout, incidence_cases, paired_ilp


def write_fixtures(path):
    clauses = [[p.nvars, [[(abs(x) - 1, x > 0) for x in row] for row in p.clauses]] for p in cases()]
    covers = [[p.universe, p.sets] for p in incidence_cases()]
    path.write_text(json.dumps((clauses, covers)), encoding="utf-8")
    return path


def word(width, number):
    return tuple(bool(number & (1 << i)) for i in range(width))


def mask(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


def data(p):
    return [p.universe, [list(row) for row in p.sets]]


def sat_profile(p):
    r = build_reduction("X01", p)
    compact, _ = clause_layout(p, True)
    target = r.target
    forward = []
    for i in range(1 << p.nvars):
        a = word(p.nvars, i)
        if p.accepts(a):
            b = r.encode(a)
            forward.append([i, mask(b), mask(r.decode(b))])
    reverse = []
    width = len(target.sets)
    replayed = (1 << width) if width <= 11 else 0
    for i in range(replayed):
        b = word(width, i)
        if target.accepts(b):
            a = r.decode(b)
            reverse.append([i, mask(a), mask(r.encode(a))])
    return dict(cover=data(target), compact=data(compact),
                incidences=[target.size.incidences, compact.size.incidences],
                forward=forward, reverse=reverse), replayed


def ilp_profile(p):
    q = paired_ilp(p)
    width = len(p.sets)
    fields = q.parameters
    return dict(fields=[fields[key] for key in ("n", "m", "nnz", "b_A", "b_rhs", "integer_payload_bits")],
                rows=[[list(row), rhs] for row, rhs in zip(q.matrix, q.rhs)],
                source=[i for i in range(1 << width) if p.accepts(word(width, i))],
                target=[i for i in range(1 << width) if q.accepts(word(width, i))])


def check_fixtures(output):
    actual = iter(output.splitlines())
    sat = dict(profiles=0, source_worlds=0, target_worlds=0, forward=0, reverse=0)
    ilp = dict(profiles=0, source_worlds=0, target_worlds=0, accepted=0)
    for p in cases():
        expected, target_worlds = sat_profile(p)
        strict_equal(json.loads(next(actual)), expected)
        sat['profiles'] += 1
        sat['source_worlds'] += 1 << p.nvars
        sat['target_worlds'] += target_worlds
        sat['forward'] += len(expected['forward'])
        sat['reverse'] += len(expected['reverse'])
    for p in incidence_cases():
        expected = ilp_profile(p)
        assert expected['source'] == expected['target']
        strict_equal(json.loads(next(actual)), expected)
        ilp['profiles'] += 1
        ilp['source_worlds'] += 1 << len(p.sets)
        ilp['target_worlds'] += 1 << len(p.sets)
        ilp['accepted'] += len(expected['source'])
    if next(actual, None) is not None:
        raise AssertionError("unexpected extra indexed cover fixtures")
    return dict(sat=sat, ilp=ilp)
