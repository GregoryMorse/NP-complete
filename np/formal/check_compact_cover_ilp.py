"""Compare compact ILP rows, fields and both witness maps with Python."""

import json

from np.formal.check_indexed_cover import word
from np.formal.check_numeric_ilp import strict_equal
from np.registry import build_reduction
from np.research.exact_cover_columns.check import incidence_cases, private_ilp


def write_fixtures(path):
    path.write_text(json.dumps([[p.universe, p.sets] for p in incidence_cases()]), encoding='utf-8')
    return path


def replay(output):
    lines = iter(output.splitlines())
    counts = dict(profiles=0, source_worlds=0, target_worlds=0, forward=0, reverse=0, strict_savings=0)
    for p in incidence_cases():
        reduction = build_reduction('X03', p)
        q = reduction.target
        assert q == private_ilp(p)
        n, m = len(p.sets), q.nvars
        fields = q.parameters
        source = [i for i in range(1 << n) if p.accepts(word(n, i))]
        target = [i for i in range(1 << m) if q.accepts(word(m, i))]
        assert source == target
        assert n == m or not source
        for i in source:
            w = word(n, i)
            assert reduction.encode(w) == reduction.decode(w) == w
        expected = dict(fields=[fields[k] for k in ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits')],
                        rows=[[list(row), rhs] for row, rhs in zip(q.matrix, q.rhs)],
                        source=[[i, i, i] for i in source], target=[[i, i, i] for i in target])
        strict_equal(json.loads(next(lines)), expected)
        counts['profiles'] += 1
        counts['source_worlds'] += 1 << n
        counts['target_worlds'] += 1 << m
        counts['forward'] += len(source)
        counts['reverse'] += len(target)
        counts['strict_savings'] += len(q.matrix) < 2 * p.universe
    assert next(lines, None) is None
    return counts
