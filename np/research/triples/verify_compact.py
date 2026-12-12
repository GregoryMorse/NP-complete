"""Audit the compact alias cases and replay their original-label witnesses."""

import json
from itertools import product
from pathlib import Path

from np.families.boolean import TripleFormula
from np.formal.check_csp_routes import accepted, normalize, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.research.lean_checked_replay import checked_build
from np.research.set_cover_ilp.verify import rows
from np.transforms.boolean import triple_to_cnf

from .compact import compact_triple_to_cnf
from .routes import KINDS
from .verify import packet, samples


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = tuple('NPFormal.TripleCompact.' + name for name in (
    'local_semantics', 'row_parameters', 'total_parameters', 'solve', 'three', 'narrow',
))


def fixtures(kind):
    return samples(kind, direct=True)


def expected(kind, source):
    built = compact_triple_to_cnf(source, width_three=True)
    target = built.target
    assert target.is_3cnf and target.size == built.predicted_size and count_factor(built) == 1
    forward = rows(source, target, built.encode, built.decode)
    reverse = rows(target, source, built.decode, built.encode)
    assert sorted([image, word, image] for word, image, _ in forward) == reverse
    return dict(route='compact-' + kind, source=packet(source), target=packet(target), factors=[1],
                source_worlds=world_count(source), target_worlds=world_count(target), complete=True,
                forward=forward, reverse=reverse)


def exhaustive():
    cases = []
    for kind in KINDS:
        positive = 'positive' in kind
        distinct = positive and 'nae' in kind
        for n in range(4):
            alphabet = tuple(range(1, n + 1)) + (() if positive else tuple(range(-n, 0)))
            cases.extend(TripleFormula(n, (c,), kind) for c in product(alphabet, repeat=3)
                         if not distinct or len(set(c)) == 3)
        cases.extend(fixtures(kind))
    counts = dict(profiles=len(cases), smaller_clauses=0, smaller_occurrences=0, smaller_width=0,
                  disappearing_tapes=0, clause_savings=0, occurrence_savings=0)
    for source in cases:
        before = triple_to_cnf(source, width_three=True).target
        built = compact_triple_to_cnf(source, width_three=True)
        target = built.target
        actual = set(accepted(source))
        assert actual == set(accepted(before)) == set(accepted(target))
        assert {built.decode(built.encode(w)) for w in actual} == actual
        small, large = target.parameters, before.parameters
        assert small['n'] == large['n'] and all(small[k] <= large[k] for k in ('m', 'L', 'k'))
        counts['smaller_clauses'] += small['m'] < large['m']
        counts['smaller_occurrences'] += small['L'] < large['L']
        counts['smaller_width'] += small['k'] < large['k']
        counts['disappearing_tapes'] += not small['m'] and bool(large['m'])
        counts['clause_savings'] += large['m'] - small['m']
        counts['occurrence_savings'] += large['L'] - small['L']
    return counts


def main():
    memory = limit_memory(1450)
    set_cover = ROOT / 'research/set_cover_ilp'
    imports = ('TripleCompact', 'TripleProbes', 'SetCoverProbes')
    with checked_build(
        ROOT, modules=imports, local_roots=(HERE, set_cover),
        inputs=('research/triples/verify_compact.py', 'research/triples/compact.py',
                'transforms/boolean.py', 'families/boolean.py'),
        receipts=('results/triple-routes-lean.json',),
        namespace='TripleCompactAudit', generated='import TripleCompact\n', declarations=THEOREMS,
    ) as (replay, metadata):
        prelude = ''.join(f'import {name}\n' for name in imports)
        prelude += 'open NPFormal NPFormal.CSPRouteProbes\n'
        calls = [f'  SetCoverProbes.primitive "compact-{source}" (TripleCompact.three .{kind})'
                 f' (TripleProbes.view .{kind} true) (ofBoolean NumericRouteProbes.three)'
                 for source, kind in KINDS.items()]
        observed = replay(prelude, calls, 6)
        reference = [expected(kind, p) for kind in KINDS for p in fixtures(kind)]
        strict_equal([normalize(row) for row in observed], reference)
        checks = dict(profiles=len(reference), forward_pairs=sum(len(r['forward']) for r in reference),
                      exhaustive=exhaustive())
    report = dict(successful=True, replay=checks, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/triple-compact-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(checks, flush=True)


if __name__ == '__main__':
    main()
