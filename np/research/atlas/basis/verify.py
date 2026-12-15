"""Replay computed subsumption minima on tiny CNFs and actual atlas terminal inputs."""

from collections import Counter
import csv
from itertools import combinations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from np.atlas.constructions import make_step
from np.classic import BinaryILP
from np.families.linear import PseudoBoolean
from np.families.steiner import SteinerTree
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.atlas import verify as atlas
from np.research.circuits.asserted import asserted_cnf
from np.research.atlas.terminal import core, _bounds, _star
from np.research.lean_checked_replay import checked_build
from np.testing.fixtures import boundary_examples
from np.transforms.boolean import sat_to_circuit
from np.transforms.constraints import sat_to_qubo
from np.transforms.partitions import sat_to_clique_partition

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = 'results/atlas-basis-lean.json'
CLASSES = ('clauses', 'gates', 'penalties', 'palette', 'bounds')
DECLARATIONS = [
    *('NPFormal.AtlasBasis.' + name for name in ('computed', 'distinct', 'match_cost', 'minimum')),
    *('NPFormal.AtlasCNF.' + name for name in (
        'sub_iff', 'laws', 'no_duplicates', 'width', 'satisfied', 'exactSat', 'exactThree', 'counts',
        'attains', 'minimum_cost', 'length_minimum', 'size_minimum', 'between', 'false_branch',
        'true_branch', 'negative_mem', 'shared_minimum', 'frontend_minima')),
    *('NPFormal.AtlasConflict.' + name for name in (
        'charge', 'holds_iff', 'correct', 'compile', 'counts', 'one_legal', 'forced', 'unique',
        'cost', 'minimum', 'attained', 'amo', 'amo_minimum')),
    'NPFormal.AtlasBasisProbes.conflictPacket', 'NPFormal.AtlasBasisProbes.packet', 'NPFormal.AtlasLinearProbes.packet',
    *('NPFormal.AtlasLinear.' + name for name in (
        'iff_stronger', 'chain', 'laws', 'antisymm', 'sound', 'valid', 'output_valid',
        'exactPB', 'upper_valid', 'exactILP', 'additive_minimum', 'minima')),
]


def entries():
    with (HERE.parent/'comparisons.csv').open(encoding='utf-8', newline='') as source:
        return [r for r in csv.DictReader(source) if r['class'] in CLASSES]


def examples():
    # All subsets of the nine distinct non-tautological clauses on two bits.
    clauses = [tuple(i*x for i, x in enumerate(signs, 1) if x)
               for signs in product((-1, 0, 1), repeat=2)]
    for mask in range(1 << len(clauses)):
        yield CNF(2, tuple(row for i, row in enumerate(clauses) if mask & (1 << i)))
    for n, rows in [(0, ()), (0, ((),)), (4, ((1, -1),)), (4, ((2, 1, 2), (1, 2), (1,))),
                    (5, ((-3, 5, 1, 4), (-3, -3, 5), (5, -3), (2, -2))),
                    (9, ((1, 2, 3, 4, 5, 6, 7, 8, 9), (8, 2))),
                    (3, tuple(product((-1, 1), (-2, 2), (-3, 3))))]:
        yield CNF(n, rows)


def terminal_inputs():
    """Recover the input of core(), which can sit on either side of the final primitive."""
    rows = entries()
    sources = [boundary_examples(False), boundary_examples(True),
               atlas.worked((r['source'], r['target']) for r in rows)]
    for r in rows:
        path = r['steps'].split()
        key = path[-1].removeprefix('AT-min-')
        for sample in sources:
            p = sample[r['source']]
            for step in path[:-1]:
                p = make_step(step, p).target
            if r['class'] == 'bounds':
                q = build_reduction(key, p).target
                assert _bounds(q) == make_step(path[-1], p).target
            elif r['class'] == 'clauses':
                if r['source'] == 'steiner-tree' and r['target'] == '3sat' and _star(p) is not None:
                    yield r, p
                    continue
                q = (asserted_cnf(p, width_three=r['target'] == '3sat') if key.startswith('AT-assert-')
                     else build_reduction(key, p)).target
                assert core(q) == make_step(path[-1], p).target
            else:
                q = p
                assert build_reduction(key, core(q)).target == make_step(path[-1], p).target
            yield r, q


def prices(q):
    gates = sat_to_circuit(q).target.parameters
    bits = sat_to_qubo(q).target.nvars
    vertices = sat_to_clique_partition(q, free_encoding='matching').target.graph.nvertices
    return [q.size.clauses, q.size.literals, gates['g'], gates['wires'], bits, vertices]


def packet(p):
    return dict(n=p.nvars, clauses=list(map(list, p.clauses)))


def check(p, observed, report):
    q = core(p)
    assert observed['original'] == packet(p)
    actual = observed['simplified']
    assert actual['n'] == q.nvars
    # The encoders may order rows and their literals differently. Preserve
    # multiplicities in both comparisons so repeated positions cannot hide.
    assert sorted(tuple(sorted(r)) for r in actual['clauses']) == sorted(q.clauses)
    assert observed['prices'] == prices(q)
    if p.nvars <= 8:
        words = [tuple(bool(i & (1 << j)) for j in range(p.nvars)) for i in range(1 << p.nvars)]
        assert observed['truth'] == list(map(q.accepts, words)) == list(map(p.accepts, words))
        report['words'] += len(words)
    else:
        assert observed['truth'] == []
    report['profiles'] += 1
    report['reduced'] += int(q.size.literals < p.size.literals or q.size.clauses < p.size.clauses)


def linear_examples():
    for coefficients in ((), (-1,), (1, -2)):
        for op in ('<=', '>=', '='):
            for rhs in product((-1, 0, 1), repeat=2):
                yield PseudoBoolean(len(coefficients), (coefficients,) * 2, (op,) * 2, rhs, 5, 6)
    yield PseudoBoolean(2, ((1, -1),)*6, ('<=','>=','=','<=','>=','='),
                        (2, -2, 0, 1, -1, 1), 8, 8)
    yield PseudoBoolean(2, (), (), (), 4, 3)
    yield BinaryILP(2, ((1, -2),)*3, (8, -3, -3), 9, 8)
    yield BinaryILP(0, ((), ()), (0, -1), 5, 4)
    yield BinaryILP(0, (), (), 4, 5)


def linear_packet(p):
    op = {'<=':0, '>=':1, '=':2}
    relations = getattr(p, 'relations', ('<=',) * len(p.rhs))
    return [[op[k], [*row, b]] for k, row, b in zip(relations, p.matrix, p.rhs, strict=True)]


def check_linear(p, observed, report):
    q = _bounds(p)
    assert observed['original'] == linear_packet(p)
    assert sorted(observed['simplified']) == sorted(linear_packet(q))
    assert observed['prices'] == [len(q.rhs), q.parameters['nnz'], q.rhs_bits]
    assert p.coefficient_bits == q.coefficient_bits and p.nvars == q.nvars
    if p.nvars <= 8:
        words = [tuple(bool(i & (1 << j)) for j in range(p.nvars)) for i in range(1 << p.nvars)]
        assert observed['truth'] == list(map(q.accepts, words)) == list(map(p.accepts, words))
        report['linear_words'] += len(words)
    else:
        assert observed['truth'] == []
    report['linear_profiles'] += 1
    report['linear_reduced'] += int(len(q.rhs) < len(p.rhs))


def conflicts():
    for n in range(9):
        size = 1 << (n*(n-1)//2)
        for mask in range(size) if n <= 5 else (0, size-1):
            yield n, mask


def check_conflicts(records, shortcuts, report):
    """All simple graphs through order five, then empty and complete graphs."""
    basic = {}
    for (n, mask), seen in zip(conflicts(), records, strict=True):
        edges = [e for k, e in enumerate(combinations(range(n), 2)) if mask >> k & 1]
        q = CNF(n, tuple((-a-1, -b-1) for a, b in edges))
        assert (n, mask) == (seen['n'], seen['mask']) and seen['formula'] == packet(q)
        words = [tuple(bool(i >> j & 1) for j in range(n)) for i in range(1 << n)]
        truth = [not any(w[a] and w[b] for a, b in edges) for w in words]
        assert truth == seen['truth'] == list(map(q.accepts, words))
        report['conflict_profiles'] += 1
        report['conflict_words'] += len(words)
        if not edges or len(edges) == n*(n-1)//2:
            basic[n, bool(edges)] = q
    def star(n, budget):
        graph = Graph(n+1, tuple((0,i+1) for i in range(n)), False)
        return SteinerTree(graph, (1,)*n, (0,), budget, 1, max(1,budget.bit_length()))
    assert len(shortcuts) == 1
    key, p = shortcuts[0]
    for problem in [p, *(star(n,b) for n in range(1,9) for b in (1,n))]:
        n = len(problem.weights)
        q = _star(problem)
        assert q == basic[n, sum(problem.weights) > problem.budget] == make_step(key, problem).target
        for word in product((False, True), repeat=n):
            assert q.accepts(word) == problem.accepts(word)
            report['star_words'] += 1
        report['star_profiles'] += 1
    assert _star(star(0,0)) is None and _star(star(257,1)) is None
    limit = _star(star(256,1))
    assert limit.nvars == 256 and len(limit.clauses) == 256*255//2
    assert limit.clauses == tuple(combinations(range(-1,-257,-1), 2))


def main():
    memory = limit_memory(1350)
    cases, linear = list(examples()), list(linear_examples())
    report = Counter()
    plans, shortcuts = {}, []
    for entry, p in terminal_inputs():
        summary = plans.setdefault(entry['atlas_id'], dict(kind=entry['class'], profiles=0, bypass=0))
        if isinstance(p, SteinerTree):
            shortcuts.append((entry['atlas_id'], p))
            summary['bypass'] += 1
        else:
            summary['profiles'] += 1
            (linear if entry['class'] == 'bounds' else cases).append(p)
    assert all(r['profiles'] and r['profiles'] + r['bypass'] == 3 for r in plans.values())
    namespace = 'AuditedAtlasBasis'
    with checked_build(
        ROOT, modules=('AtlasBasisProbes', 'AtlasLinearProbes'), inputs=[*atlas.inputs(), 'research/atlas/basis/verify.py'],
        receipts=(), local_roots=(HERE, HERE.parents[1]/'pseudo_boolean'), namespace=namespace,
        generated='import AtlasBasisProbes\nimport AtlasLinearProbes\n', declarations=DECLARATIONS,
    ) as (run, metadata), TemporaryDirectory(dir=ROOT/'tmp', prefix='atlas-rows-') as tmp:
        check_conflicts(run('import '+namespace, ['  NPFormal.AtlasBasisProbes.replayConflicts'], 1),
                        shortcuts, report)
        path = Path(tmp)/'cases.json'
        path.write_text(json.dumps([(p.nvars, p.clauses) for p in cases]), encoding='utf-8')
        calls = [f'  NPFormal.AtlasBasisProbes.replay "{path.resolve().as_posix()}"']
        for p, seen in zip(cases, run('import '+namespace, calls, 1), strict=True):
            check(p, seen, report)
        path.write_text(json.dumps([(p.nvars, linear_packet(p)) for p in linear]), encoding='utf-8')
        calls = [f'  NPFormal.AtlasLinearProbes.replay "{path.resolve().as_posix()}"']
        for p, seen in zip(linear, run('import '+namespace, calls, 1), strict=True):
            check_linear(p, seen, report)
    result = dict(successful=True, plans=plans, replay=report, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(report, len(plans), result['peak_job_commit_bytes'], flush=True)


if __name__ == '__main__':
    main()
