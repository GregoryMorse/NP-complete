"""Check both witness directions for registered routes into positive exact-one."""

import json
from pathlib import Path

from np.formal.check_csp_routes import normalize
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.registry import registry
from np.research.lean_checked_replay import checked_build
from np.research.nae_reverse.verify import samples
from np.routing import route_registry

from .positive_routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, generate, selected
from .verify import expected
from .verify_positive_index import THEOREMS


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    module, (imports, setup, calls), declarations, identifiers = generate(data, catalogue)
    routes = selected(catalogue)
    names = [*THEOREMS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                          for suffix in ('', '_factor', '_witnesses'))]
    brief = dict(profiles=0, completed_targets=0, forward_pairs=0)
    local = ('nae_reverse', 'triples', 'color_tables', 'maxsat', 'steiner', 'cuts', 'quadratic',
             'pseudo_boolean', 'set_cover_ilp', 'dominating_set', 'graph_deletion')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT / 'research' / p for p in local)),
        inputs=('research/exact_one_reverse/verify_positive_routes.py',
                'research/exact_one_reverse/positive_routes.py'),
        receipts=('results/exact-one-reverse-routes-lean.json', 'results/exact-one-positive-index-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=names,
    ) as (replay, metadata):
        for start in range(0, len(calls), 6):
            batch = [*setup, *calls[start:start+6]]
            observed = replay(imports, batch, len(batch))
            models = (expected(route['id'], source, route['steps']) for route in routes[start:start+6]
                      for source in samples(route['source']))
            for record, model in zip(observed, models, strict=True):
                normalized = normalize(record)
                for key, value in model.items():
                    try:
                        strict_equal(normalized[key], value)
                    except AssertionError as mismatch:
                        raise AssertionError(f"{model['route']} with {model['source']}: {key}") from mismatch
                assert normalized.keys() == model.keys()
                brief['profiles'] += 1
                brief['completed_targets'] += model['complete']
                brief['forward_pairs'] += len(model['forward'])
    report = dict(successful=True, routes=identifiers, route_steps={r['id']: r['steps'] for r in routes},
                  replay=brief, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/exact-one-positive-routes-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(brief, flush=True)


if __name__ == '__main__':
    main()
