"""Audit strict two-terminal minima, compact Max Cut output and exact witness maps."""
from collections import Counter
import csv
from itertools import combinations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from np.atlas.constructions import make_step
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.atlas import verify as atlas
from np.research.atlas.terminal import compact_cut, cut_dimensions, cut_recipe
from np.research.lean_checked_replay import checked_build
from np.testing.fixtures import boundary_examples

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = 'results/atlas-square-lean.json'


def entries():
    with (HERE.parent/'comparisons.csv').open(encoding='utf-8', newline='') as source:
        return [r for r in csv.DictReader(source) if r['class'] == 'square']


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
            yield row, p


def examples():
    # All non-tautological clause sets on two bits, including the empty clause.
    clauses = [tuple(i*x for i, x in enumerate(signs, 1) if x)
               for signs in product((-1, 0, 1), repeat=2)]
    for mask in range(1 << len(clauses)):
        yield CNF(2, tuple(row for i, row in enumerate(clauses) if mask & (1 << i)))
    for n, rows in [(0, ()), (0, ((),)), (1, ((1, 1),)), (1, ((1, -1),)), (1, ((-1, -1),)),
                    (2, ((1, 2),)*2), (3, ((1, -2, 3),)), (4, ((1, 2, 3, 4),)),
                    (4, ((-3,), (-1,), (-1,), (2,))), (3, ((1,), (-1,), (2, 3))),
                    (3, tuple(product((-1, 1), (-2, 2), (-3, 3))))]:
        yield CNF(n, rows)


def census():
    """Enumerate every labelled guard with at most three helpers independently."""
    report = Counter()
    for n in range(4):
        pairs = list(combinations(range(2+n), 2))
        words = list(product((0, 1), repeat=n))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
            report['graphs'] += 1
            def best(b, c):
                return max(sum(w[i] != w[j] for i, j in edges) for w in ((b, c, *x) for x in words))
            for neg, name in enumerate(('copy', 'invert')):
                if all(best(b, b ^ neg) > 1+best(b, b ^ neg ^ 1) for b in (0, 1)):
                    assert n >= 2 and len(edges) >= 4
                    report[name] += 1
                    if len(edges) == 4:
                        assert ((0, 1) in edges) == bool(neg)
                        if n == 2:
                            report['tight_' + name] += 1
    assert report['tight_copy'] == 1 and report['tight_invert'] == 2
    return report


def count_by_projection(q, base):
    """Count all cut witnesses by conditioning on the prefix, including the gate bits.

    Infer the private blocks from the actual graph. For each fixed prefix the
    threshold must be an upper bound. Only local maxima can contribute, and
    their multiplicities multiply. Do not assume a unique local optimum.
    """
    assert (q.graph.nvertices-base) % 3 == 0
    blocks = [[] for _ in range((q.graph.nvertices-base)//3)]
    direct = []
    for edge in q.graph.edges:
        indices = {(i-base)//3 for i in edge if i >= base}
        if indices:
            assert len(indices) == 1
            blocks[indices.pop()].append(edge)
        else:
            direct.append(edge)
    tables = []
    for j, edges in enumerate(blocks):
        pins = sorted({i for e in edges for i in e if i < base})
        assert len(pins) == 2 and len(edges) == 5
        table = {}
        for bits in product((False, True), repeat=2):
            values = dict(zip(pins, bits))
            scores = []
            for local in product((False, True), repeat=3):
                values.update(enumerate(local, base+3*j))
                scores.append(sum(values[i] != values[k] for i, k in edges))
            table[bits] = max(scores), scores.count(max(scores))
        tables.append((*pins, table))
    total = 0
    for tail in product((False, True), repeat=base-1):
        w = (False, *tail)
        score, count = sum(w[i] != w[k] for i, k in direct), 1
        for i, k, table in tables:
            points, ways = table[w[i], w[k]]
            score += points
            count *= ways
        assert score <= q.threshold
        if score == q.threshold:
            total += count
    return total


def check(p, observed, report):
    reduction = compact_cut(p, 'sat')
    q = reduction.target
    n, edges = q.graph.nvertices, q.graph.edges
    assert observed['original'] == dict(n=p.nvars, clauses=list(map(list, p.clauses)))
    assert observed['vertices'] == n and observed['threshold'] == q.threshold
    assert observed['edges'] == list(map(list, edges))
    recipe = cut_recipe(p)
    report[recipe['case']] += 1
    if recipe['case'] == 'general':
        v, m, copies = cut_dimensions(recipe)
        assert v == n and m == len(edges) and copies == reduction.metadata['copies']
        report['squares'] += copies
    report['cases'] += 1
    report['largest'] = max(n, report['largest'])
    report['edges'] += len(edges)
    masks = range(1 << p.nvars) if p.nvars <= 4 else (0, (1 << p.nvars)-1)
    images = set()
    for mask, item in zip(masks, observed['trials'], strict=True):
        word = tuple(bool(mask & (1 << j)) for j in range(p.nvars))
        report['trials'] += 1
        if not p.accepts(word):
            assert item is None
            continue
        y = reduction.encode(word)
        assert item == dict(cut=list(y), back=list(word))
        assert reduction.decode(y) == word and q.accepts(y) and y not in images
        images.add(y)
        report['roundtrips'] += 1
    if p.nvars <= 4 and recipe['case'] == 'general' and recipe['variables'] <= 11:
        assert count_by_projection(q, 1+recipe['variables']) == len(images)
        report['projected'] += 1
        report['prefix_words'] += 1 << recipe['variables']
        report['projected_models'] += len(images)
    if p.nvars <= 4 and n <= 14:
        actual = {bits for bits in product((False, True), repeat=n) if q.accepts(bits)}
        assert images == actual
        report['exhaustive'] += 1
        report['cut_words'] += 1 << n
        report['models'] += len(images)


DECLARATIONS = [
    *('NPFormal.ContactGuards.' + name for name in (
        'flip', 'degree', 'terminals_opposite', 'minimum', 'tight_shape', 'attained')),
    *('NPFormal.SquareBlock.' + name for name in (
        'take_fill', 'complete', 'local_score', 'exact_block', 'keep', 'put')),
    *('NPFormal.SquarePlan.' + name for name in (
        'costs', 'maximum', 'block_keys', 'build_keys', 'balance', 'unit_value', 'plan_score',
        'score_output', 'anchor_retained', 'accepted_iff', 'witnesses', 'simple', 'dimensions')),
    *('NPFormal.SquareCut.' + name for name in (
        'generalWitnesses', 'witnesses', 'sat', 'three', 'simple', 'counts')),
    *('NPFormal.SquareMinimum.' + name for name in (
        'charge', 'minimum', 'sharp', 'pinned', 'unit_minimum', 'optimum', 'pin_ok', 'feasible')),
    'NPFormal.SquareProbes.packet', 'NPFormal.SquareProbes.trial',
]


def main():
    memory = limit_memory(1480)
    report = Counter()
    plans = {}
    inputs = list(examples())
    for row, p in terminal_inputs():
        key = row['steps'].split()[-1]
        assert key in ('AT-min-K25-cut-sat', 'AT-min-K25-cut-3sat')
        assert make_step(key, p).target == compact_cut(p, 'sat').target
        plans.setdefault(row['atlas_id'], []).append(len(inputs))
        inputs.append(p)
    assert len(plans) == 49 and all(len(indices) == 3 for indices in plans.values())
    cases = list(dict.fromkeys(inputs))
    index = {p: i for i, p in enumerate(cases)}
    plans = {k: [index[inputs[j]] for j in js] for k, js in plans.items()}
    guards = census()
    namespace = 'AuditedSquareCuts'
    with checked_build(
        ROOT, modules=('SquareProbes',), inputs=[*atlas.inputs(), 'research/atlas/square/verify.py'],
        receipts=(), local_roots=(HERE, HERE.parent, ROOT/'research/cuts', ROOT/'research/quadratic'),
        namespace=namespace, generated='import SquareProbes\n', declarations=DECLARATIONS,
    ) as (run, metadata), TemporaryDirectory(dir=ROOT/'tmp', prefix='atlas-square-') as tmp:
        path = Path(tmp)/'cases.json'
        calls = [f'  NPFormal.SquareProbes.replay "{path.resolve().as_posix()}"']
        path.write_text(json.dumps([(p.nvars, p.clauses) for p in cases]), encoding='utf-8')
        for p, seen in zip(cases, run('import '+namespace, calls, 1), strict=True):
            check(p, seen, report)
    result = dict(successful=True, plans=plans, replay=report, guards=guards, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(report, guards, len(plans), result['peak_job_commit_bytes'], flush=True)


if __name__ == '__main__':
    main()
