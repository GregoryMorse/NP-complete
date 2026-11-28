"""Generate exact routes through the SAT-to-subset and indexed packing bridges."""

from pathlib import Path

from np.formal.generate_graph_map_routes import NODES as BASE_NODES, PRIMITIVES as BASE_STEPS, mapping_view
from np.formal.generate_subset_routes import KINDS
from np.formal.generate_typed_routes import compile_exact
from np.registry import registry
from np.routing import route_registry


INCOMING_STEPS = {
    'S01': ('3sat', 'independent-set', 'threecnf_to_independent_set', {}, 'SatIndependentSet.reduction'),
    'SM01': ('set-packing', 'independent-set', 'packing_to_independent', {}, 'SetPackingBridge.toIndependent'),
    'SM02': ('independent-set', 'set-packing', 'independent_to_packing', {}, 'SetPackingBridge.toPacking'),
}
DUALITY_STEPS = {
    f'V01-{source}-{target}': (source, target, 'subset_duality', {'target_id': target},
                              f'SubsetDuality.reduction .{KINDS[source]} .{KINDS[target]}')
    for source in KINDS for target in KINDS if source != target
}
PRIMITIVES = BASE_STEPS | DUALITY_STEPS | INCOMING_STEPS
NODES = BASE_NODES | {'set-packing': 'SetPackingBridge.problem'}
NAMESPACE = 'RegisteredSubsetDestinations'


def subset_destinations(routes):
    return [row for row in routes['routes']
            if set(row['steps']) & INCOMING_STEPS.keys() and set(row['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if problem == 'set-packing':
        return 'SetPackingProbes.packingView'
    return mapping_view(problem, source)


def compile_subset_destinations(data, routes):
    selected = subset_destinations(routes)
    sources = {r['source'] for r in selected}
    setup = tuple(f'  let {stem} ← IO.ofExcept {stem}Samples' for stem in ('finite', 'binary') if f'{stem}-csp' in sources)
    return compile_exact(
        data, selected, NODES, PRIMITIVES, namespace=NAMESPACE, location=f'GraphSubset.{NAMESPACE}',
        imports=('NPFormal.GraphSubset.ResolvedSubsetCardinality', 'NPFormal.Hamiltonian.TypedGraphRoutes',
                 'NPFormal.GraphMap.GraphMapTables', 'NPFormal.GraphMap.OrderedGraphMap',
                 'NPFormal.GraphMap.BinaryPlanCompiler', 'NPFormal.TypedCNF',
                 'NPFormal.GraphSubset.SatIndependentSet', 'NPFormal.GraphSubset.SetPackingBridge'),
        views=view, setup=setup, fixture_imports=('NPFormal.Testing.SetPackingProbes',),
    )


if __name__ == '__main__':
    module, runner, names, _ = compile_subset_destinations(registry(), route_registry())
    formal = Path(__file__).resolve().parent
    (formal/'NPFormal/GraphSubset'/f'{NAMESPACE}.lean').write_text(module, encoding='utf-8')
    (formal/'SubsetDestinationFixtures.lean').write_text(runner, encoding='utf-8')
    print('Generated subset destinations:', len(names))
