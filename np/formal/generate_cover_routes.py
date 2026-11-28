"""Compose the registry's Exact Cover routes through existing typed endpoints."""

from pathlib import Path

from np.formal.generate_subset_destinations import NODES as BASE_NODES, PRIMITIVES as BASE_STEPS, view
from np.formal.generate_typed_routes import compile_exact
from np.registry import registry
from np.routing import route_registry


COVER_STEPS = {
    'X01': ('3sat', 'exact-cover', 'threecnf_to_exact_cover', {}, 'SatExactCover.reduction'),
    'X03': ('exact-cover', 'binary-ilp', 'exact_cover_to_ilp', {}, 'CompactCoverILP.reduction'),
    **{f'X02-{target}' + ('' if mode == 'auto' else f'-{mode}'):
       ('exact-cover', target, 'exact_cover_to_cnf', {'width_three': target == '3sat', 'encoding': mode},
        f'SparseCover.{fn} .{mode}')
       for (target, fn) in (('sat', 'indexedSat'), ('3sat', 'indexedThree')) for mode in ('auto', 'direct', 'counter')},
}
NODES = BASE_NODES | {'exact-cover': 'IndexedExactCover.problem'}
PRIMITIVES = BASE_STEPS | COVER_STEPS
NAMESPACE = 'RegisteredExactCoverRoutes'
SAMPLE_COUNTS = {
    'directed-hamiltonian-cycle': 4, 'undirected-hamiltonian-cycle': 4,
    'vertex-cover': 4, 'independent-set': 4, 'clique': 4,
    'graph-homomorphism': 3, 'subgraph-isomorphism': 3, 'induced-subgraph-isomorphism': 3,
    'partition': 2, 'set-packing': 2,
}


def routes_with_cover(routes):
    return [row for row in routes['routes'] if set(row['steps']) & COVER_STEPS.keys()
            and set(row['steps']) <= PRIMITIVES.keys()]


def probe_view(problem, source):
    if problem == 'exact-cover':
        return 'ExactCoverRouteProbes.coverView'
    base = view(problem, source)
    if source and problem in SAMPLE_COUNTS:
        return f'(ExactCoverRouteProbes.firstSamples {SAMPLE_COUNTS[problem]} {base})'
    return base


def generate(data, routes):
    selected = routes_with_cover(routes)
    sources = {r['source'] for r in selected}
    setup = tuple(f'  let {stem} ← IO.ofExcept {stem}Samples' for stem in ('finite', 'binary') if f'{stem}-csp' in sources)
    return compile_exact(
        data, selected, NODES, PRIMITIVES, namespace=NAMESPACE, location=f'ExactCover.{NAMESPACE}',
        imports=('NPFormal.GraphSubset.RegisteredSubsetDestinations',
                 'NPFormal.ExactCover.TableExactCover', 'NPFormal.ExactCover.SparseCover'),
        views=probe_view, setup=setup, fixture_imports=('NPFormal.Testing.SetPackingProbes', 'NPFormal.Testing.ExactCoverRouteProbes'),
    )


if __name__ == '__main__':
    module, runner, names, keys = generate(registry(), route_registry())
    root = Path(__file__).resolve().parent
    (root / 'NPFormal/ExactCover' / f'{NAMESPACE}.lean').write_text(module, encoding='utf-8')
    (root / 'ExactCoverRouteFixtures.lean').write_text(
        runner, encoding='utf-8')
    print('Generated Exact Cover routes:', len(keys))
