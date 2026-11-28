"""Compare canonical finite-table constructors and codecs against Python."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

from np.families.csp import FiniteCSP
from np.research.finite_tables.check_csp_cnf import check as check_cnf, fixtures as cnf_fixtures
from np.research.finite_tables.check_csp_prefix import check, inputs
from np.research.finite_tables.check_hidden_tables import check_hidden, hidden_inputs
from np.research.finite_tables.star_tables import row_tables


def check_star(output):
    cases = [json.loads(line) for line in output.splitlines()]
    assert [(k, q) for k, q, _, _ in cases] == [(k, q) for k in range(9) for q in (1, 2, 3)]
    valuations = accepted = source = 0
    for k, q, tables, words in cases:
        expected_tables = row_tables(tuple(range(1, k + 1)), k, q)
        assert [sorted(map(tuple, t)) for t in tables] == [sorted(rows) for _, rows in expected_tables]
        p = FiniteCSP(((0, 1),) * k + (tuple(range(k*q)),), expected_tables, "binary-csp")
        assert p.parameters["T"] == q*(k*k+k*(k-1)//2)
        assert len(words) == 2**k
        for code, lean_models in enumerate(words):
            word = tuple((code >> i) & 1 for i in range(k))
            tags = [l for l in range(k*q) if p.accepts(word + (l,))]
            expected = [[l, word.index(1), l % q, l] for l in tags]
            assert lean_models == expected
            assert len(tags) == (q if code else 0)
            accepted += len(tags)
        source += 2**k
        valuations += 2**k * k * q
    return dict(profiles=len(cases), source_worlds=source, target_worlds=valuations,
                inverse_pairs=accepted)


def check_replays(run, root):
    scratch = root.parent / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='csp-replay-', dir=scratch) as directory:
        fixtures = Path(directory)
        csp = fixtures / 'prefix.json'
        csp.write_text(json.dumps([[p.nvars, p.clauses] for p in inputs()]), encoding='utf-8')
        hidden = fixtures / 'hidden.json'
        hidden.write_text(json.dumps([[p.domains, p.tables] for p in hidden_inputs()]), encoding='utf-8')
        cnf = fixtures / 'reverse.json'
        cnf.write_text(json.dumps([[p.domains, [p.tables, q == '3sat']] for p, q in cnf_fixtures()]), encoding='utf-8')
        return dict(
            prefix=check(run('env', 'lean', '--run', 'CSPPrefixFixtures.lean', str(csp), timeout=450)),
            hidden=check_hidden(run('env', 'lean', '--run', 'HiddenTableFixtures.lean', str(hidden), timeout=180),
                                ordered=True),
            reverse=check_cnf(run('env', 'lean', '--run', 'CSPCNFFixtures.lean', str(cnf), timeout=360)),
            one_hidden_or=check_star(run('env', 'lean', '--run', 'StarTableFixtures.lean', timeout=120)),
        )
