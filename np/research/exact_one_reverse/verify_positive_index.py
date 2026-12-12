"""Replay the dense signed-to-positive exact-one reduction."""

import json
from itertools import product
from pathlib import Path

from np.families.boolean import TripleFormula
from np.formal.check_csp_routes import normalize
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from np.research.triples.verify import expected, samples
from np.research.nae_reverse.verify import words


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IDENTIFIER = 'B04-exact-positive'
SOURCE = '1-in-3sat'
IMPORTS = 'import ExactOnePositiveIndex\nimport TripleProbes\n'
THEOREMS = tuple('NPFormal.ExactOnePositiveIndex.' + name for name in (
    'slots', 'covered', 'wire_index', 'index_wire', 'populated_witness', 'exact', 'target_size',
))
CALL = (
    f'  NPFormal.CSPRouteProbes.probes "{IDENTIFIER}" '
    '(.cons NPFormal.ExactOnePositiveIndex.exact.toUniform (.identity _)) (fun _ => rfl) '
    '(NPFormal.TripleProbes.view .exactOne true) (NPFormal.TripleProbes.view .positiveExactOne false)'
)


def small_sources():
    """Cover every ordered single triple up to three labels and every pair up to two."""
    for n in range(4):
        labels = tuple(i for i in range(-n, n + 1) if i)
        rows = list(product(labels, repeat=3))
        yield TripleFormula(n, (), SOURCE)
        for row in rows:
            yield TripleFormula(n, (row,), SOURCE)
        if n <= 2:
            for left, right in product(rows, repeat=2):
                yield TripleFormula(n, (left, right), SOURCE)


def count_replay():
    stats = dict(profiles=0, negative_cases=0, zero_counts=0, forward_pairs=0)
    for source in small_sources():
        reduced = build_reduction(IDENTIFIER, source)
        original, output = set(words(source)), set(words(reduced.target))
        negative = len({-x for row in source.clauses for x in row if x < 0})
        assert reduced.target.nvars == source.nvars + negative + 2 * bool(negative)
        assert len(reduced.target.clauses) == len(source.clauses) + negative + bool(negative)
        assert len(original) == len(output)
        assert {reduced.encode(w) for w in original} == output
        assert {reduced.decode(w) for w in output} == original
        assert all(reduced.decode(reduced.encode(w)) == w for w in original)
        assert all(reduced.encode(reduced.decode(w)) == w for w in output)
        stats['profiles'] += 1
        stats['negative_cases'] += bool(negative)
        stats['zero_counts'] += not original
        stats['forward_pairs'] += len(original)
    return stats


def main():
    memory = limit_memory(1450)
    entry = next(e for e in registry()['implementations'] if e['id'] == IDENTIFIER)
    with checked_build(
        ROOT, modules=('ExactOnePositiveIndex', 'TripleProbes'),
        local_roots=(HERE, ROOT / 'research' / 'nae_reverse', ROOT / 'research' / 'triples'),
        inputs=('research/exact_one_reverse/verify_positive_index.py', 'research/triples/verify.py',
                'transforms/boolean.py', 'encodings/boolean_sizes.py', 'families/boolean.py'),
        receipts=('results/exact-one-positive-wires-lean.json',),
        namespace='ExactOnePositiveIndexAudit', generated=IMPORTS, declarations=THEOREMS,
    ) as (replay, metadata):
        observed = replay(IMPORTS, [CALL], 1)
        reference = [expected(IDENTIFIER, source, [IDENTIFIER], entry) for source in samples(SOURCE, True)]
        for actual, wanted in zip(observed, reference, strict=True):
            strict_equal(normalize(actual), wanted)
        exhaustive = count_replay()
        report = dict(successful=True, implementation=IDENTIFIER, memory=memory,
                      peak_job_commit_bytes=peak_memory(), exhaustive=exhaustive,
                      cross_language_cases=len(reference), completed_targets=sum(r['complete'] for r in reference),
                      forward_pairs=sum(len(r['forward']) for r in reference), **metadata)
    (ROOT / 'results/exact-one-positive-index-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f'Audited {len(THEOREMS)} dense complement-wire declarations. {exhaustive}', flush=True)


if __name__ == '__main__':
    main()
