"""Verify the sparse Lean preflight without scanning the declared universe."""

import json

from np.classic import ExactCover
from np.families.exact_cover import count, models
from np.formal.check_indexed_cover import mask, word
from np.formal.check_numeric_ilp import strict_equal
from np.registry import build_reduction


def cases():
    yield ExactCover(0, ())
    yield ExactCover(0, ((), ()))
    yield ExactCover(1, ((0,), (), (0,)))
    yield ExactCover(2, ((0,), (1,), (0, 1)))
    for u in (129, 1 << 128, (1 << 512) - 1):
        yield ExactCover(u, ())
        yield ExactCover(u, ((),))
        yield ExactCover(u, ((0, u - 1), (), (u - 1, u - 1)))


def write_fixtures(path):
    path.write_text(json.dumps([[p.universe, p.sets] for p in cases()]), encoding='utf-8')
    return path


def replay(output):
    lines = iter(output.splitlines())
    stats = dict(profiles=0, canonical_false=0, source_models=0)
    for p in cases():
        omitted = len({e for row in p.sets for e in row}) < p.universe
        sat = build_reduction('X02-sat', p).target
        ilp = build_reduction('X03', p).target
        fields = ilp.parameters
        sat_models = [i for i in range(1 << sat.nvars) if sat.accepts(word(sat.nvars, i))]
        ilp_models = [i for i in range(1 << ilp.nvars) if ilp.accepts(word(ilp.nvars, i))]
        assert len(sat_models) == len(ilp_models) == count(p)
        assert ilp_models == sorted(mask(w) for w in models(p))
        expected = dict(omitted=omitted, sat=[sat.parameters[k] for k in ('n', 'm', 'L', 'k')],
                        ilp=[fields[k] for k in ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits')],
                        sat_models=sat_models, ilp_models=ilp_models)
        strict_equal(json.loads(next(lines)), expected)
        stats['profiles'] += 1
        stats['canonical_false'] += int(omitted)
        stats['source_models'] += len(sat_models)
    assert next(lines, None) is None
    return stats
