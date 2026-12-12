"""Replay the route programs that use registered coverage compression."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import registry
from np.routing import approved_count_fallback, build_route, route_registry
from np.testing.fixtures import boundary_examples
from np.verify import audit_witnesses


ROOT = Path(__file__).resolve().parents[2]
PROMOTED = {'SC02-set-cover', 'SC02-hitting-set', 'K25-dom-cover'}
INPUTS = (
    'reductions.json', 'routes.json', 'reduction_formulas.json', 'registry.py', 'routing.py',
    'counting_contracts.py', 'reductions.py', 'formulas.py', 'set_cover.py', 'set_sizes.py',
    'transforms/domination.py', 'encodings/size_maps.py', 'lab.py', 'testing/fixtures.py',
    'verify.py', 'optimality/memory.py', 'research/set_cover_ilp/verify_promotion.py',
)


def main():
    memory = limit_memory(800)
    tracked = tuple(ROOT / path for path in INPUTS) + tuple(sorted((ROOT / 'fixtures').rglob('*.json')))

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    begin = hashes()
    data = registry()
    selected = [r for r in route_registry()['routes'] if PROMOTED.intersection(r['steps'])]
    if not selected or not all(approved_count_fallback(r, data) for r in selected):
        raise AssertionError('The promoted route programs must remain admitted.')
    counts = Counter()
    inventory = {False: boundary_examples(False), True: boundary_examples(True)}
    for index, row in enumerate(selected, 1):
        for positive, fixtures in inventory.items():
            source = fixtures[row['source']]
            built = build_route(row['id'], source)
            for live, stored in zip(built.metadata['formula_program'], row['parameter_program'], strict=True):
                assert live['variant'] == stored['variant'], row['id']
                if live['variant'] in PROMOTED:
                    assert live['formula'] | {'id': stored['formula']['id']} == stored['formula'], row['id']
            checked = audit_witnesses(built, oracle_models(source), models(built.target))
            assert bool(checked.source_count) == positive, (row['id'], positive)
            if positive and row['counting'] == 'constant_factor':
                assert checked.target_count > checked.source_count, row['id']
                counts['strict_positive'] += 1
            counts['positive' if positive else 'negative'] += 1
            counts[row['counting']] += 1
            counts['source_witnesses'] += checked.source_count
            counts['target_witnesses'] += checked.target_count
        if index % 40 == 0 or index == len(selected):
            print(f'Checked both boundaries for {index} of {len(selected)} routes', flush=True)
    assert begin == hashes()
    report = dict(successful=True, routes=[r['id'] for r in selected], replay=dict(counts),
                  sha256=begin, peak_job_commit_bytes=peak_memory(), memory=memory)
    (ROOT / 'results/coverage-promotion-routes.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(dict(counts))


if __name__ == '__main__':
    main()
