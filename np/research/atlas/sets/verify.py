"""Audit minimum set obligations, incidence matrices and identity on witnesses."""
from collections import Counter
import csv
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from np.atlas.constructions import make_step
from np.classic import ExactCover
from np.families.set_matching import SetPacking
from np.set_cover import BoundedSetSystem
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.atlas import verify as atlas
from np.research.atlas.terminal import optimize
from np.research.lean_checked_replay import checked_build
from np.testing.fixtures import boundary_examples

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = 'results/atlas-sets-lean.json'


def entries():
    with (HERE.parent/'comparisons.csv').open(encoding='utf-8', newline='') as source:
        return [r for r in csv.DictReader(source) if r['class'] == 'sets']


def terminal_inputs():
    rows = entries()
    sources = [boundary_examples(False), boundary_examples(True),
               atlas.worked((r['source'], r['target']) for r in rows)]
    for row in rows:
        path = row['steps'].split()
        for sample in sources:
            p = sample[row['source']]
            for step in path[:-1]:
                p = make_step(step, p).target
            q = build_reduction(path[-1].removeprefix('AT-min-'), p).target
            assert optimize(q, row['target']) == make_step(path[-1], p).target
            yield row, q


KINDS = ('set-cover', 'hitting-set', 'exact-cover', 'set-packing')


def examples():
    # Every Boolean incidence matrix through 3 by 3. Axes are independent.
    for n, u in product(range(4), repeat=2):
        for xs in product(range(1 << n), repeat=u):
            groups = tuple(tuple(i for i in range(n) if x >> i & 1) for x in xs)
            rows = tuple(tuple(j for j, a in enumerate(groups) if i in a) for i in range(n))
            yield KINDS[2], ExactCover(u, rows)
            for k in range(-1, n+2):
                yield KINDS[0], BoundedSetSystem(u, rows, k)
                yield KINDS[1], BoundedSetSystem(n, groups, k, KINDS[1])
                yield KINDS[3], SetPacking(u, rows, k)


def groups(kind, p):
    if kind == 'hitting-set':
        return list(map(list, p.sets))
    return [[i for i, row in enumerate(p.sets) if e in row] for e in range(p.universe)]


def packet(kind, p):
    return [KINDS.index(kind), p.parameters['witness_bits'], getattr(p, 'threshold', 0)+1,
            *(sum(1 << i for i in row) for row in groups(kind, p))]


def expected(kind, xs):
    unique = set(map(frozenset, xs))
    if kind == 'set-packing':
        unique = {a for a in unique if len(a) >= 2 and not any(a < b for b in unique)}
    elif kind != 'exact-cover':
        unique = {a for a in unique if not any(a > b for b in unique)}
    return sorted(map(sorted, unique))


def check(kind, q, observed, report):
    out = optimize(q, kind)
    n = q.parameters['witness_bits']
    assert observed['n'] == out.parameters['witness_bits'] == n
    assert getattr(out, 'threshold', None) == getattr(q, 'threshold', None)
    inp, actual = groups(kind, q), groups(kind, out)
    assert sorted(observed['groups']) == sorted(actual) == expected(kind, inp)
    assert observed['size'] == [len(actual), out.parameters['I']]
    assert optimize(out, kind) == out
    accepted = []
    for mask in range(1 << n):
        word = tuple(bool(mask >> i & 1) for i in range(n))
        good = q.accepts(word)
        assert good == out.accepts(word)
        if good:
            accepted.append(mask)
    assert observed['words'] == accepted
    report['programs'] += 1
    report['words'] += 1 << n
    report['models'] += len(accepted)
    report['reduced'] += int(len(actual) < len(inp))
    report['dropped_rows'] += len(inp) - len(actual)
    report['dropped_incidences'] += q.parameters['I'] - out.parameters['I']
    report['empty_after'] += int(not actual)
    report['empty_obligation'] += int([] in actual)
    report['largest'] = max(report['largest'], n)
    report[kind] += 1


DECLARATIONS = [
    *('NPFormal.SetBasis.' + name for name in (
        'sub_iff', 'equal_support', 'one_iff', 'laws', 'antisymm', 'active', 'attains',
        'mandatory', 'minimum', 'size')),
    *('NPFormal.SetMaps.' + name for name in (
        'indexed', 'stored', 'cover_data', 'covered', 'hit', 'exact_data', 'unique_hit',
        'packing_data', 'two', 'overlap_rows', 'conflicts', 'packed', 'optimize',
        'output', 'minimum', 'append', 'counts')),
    'NPFormal.SetProbes.packet',
]


def fixtures():
    plans, programs = {}, {}
    for row, q in terminal_inputs():
        key = (row['target'], q)
        plans.setdefault(row['atlas_id'], []).append(programs.setdefault(key, len(programs)))
    assert len(plans) == 10 and all(len(indices) == 3 for indices in plans.values())
    for key in examples():
        programs.setdefault(key, len(programs))
    return plans, list(programs)


def main():
    memory = limit_memory(1450)
    plans, programs = fixtures()
    namespace = 'AuditedSetObligations'
    report = Counter()
    with checked_build(
        ROOT, modules=('SetProbes',), inputs=[*atlas.inputs(), 'research/atlas/sets/verify.py'],
        receipts=(), local_roots=(HERE, HERE.parent/'basis'),
        namespace=namespace, generated='import SetProbes\n', declarations=DECLARATIONS,
    ) as (run, metadata), TemporaryDirectory(dir=ROOT/'tmp', prefix='atlas-sets-') as tmp:
        path = Path(tmp)/'sets.json'
        path.write_text(json.dumps([packet(*p) for p in programs]), encoding='utf-8')
        calls = [f'  NPFormal.SetProbes.replay "{path.resolve().as_posix()}"']
        for (kind, q), seen in zip(programs, run('import '+namespace, calls, 1), strict=True):
            check(kind, q, seen, report)
    result = dict(successful=True, plans=plans, replay=report, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(report, len(plans), result['peak_job_commit_bytes'], flush=True)


if __name__ == '__main__':
    main()
