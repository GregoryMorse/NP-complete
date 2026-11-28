"""Generate the exact graph-mapping compositions admitted by the registry."""

from pathlib import Path

from np.formal.generate_subset_routes import NODES as BASE_NODES, PRIMITIVES as BASE_STEPS, view
from np.formal.generate_typed_routes import compile_exact
from np.registry import registry
from np.routing import route_registry


MODES = {'graph-homomorphism': 'homomorphism', 'subgraph-isomorphism': 'subgraph',
         'induced-subgraph-isomorphism': 'induced'}
MAP_STEPS = {
    **{f'GM05E-{source}-{target}':
           (source, target, 'csp_to_typed_map', {'source_id': source, 'target_id': target},
            f'OrderedGraphMap.{adapter} .{mode}')
       for source, adapter in (('finite-csp', 'finite'), ('binary-csp', 'binary'))
       for target, mode in MODES.items()},
    **{f'GM06-{source}':
           (source, 'binary-csp', 'graph_map_to_csp', {}, f'GraphMapTables.toBinary .{mode}')
       for source, mode in MODES.items()},
    **{f'GM07-{source}-3sat-binary-forbidden':
           (source, '3sat', 'graph_map_to_cnf',
            dict(width_three=True, domain_encoding='binary', relation_encoding='forbidden'),
            f'BinaryPlanCompiler.three false .{mode}')
       for source, mode in MODES.items()},
}
PRIMITIVES = BASE_STEPS | MAP_STEPS
NODES = BASE_NODES | {key: f'(GraphMapData.problem .{mode})' for key, mode in MODES.items()}


def graph_map_routes(routes):
    return [row for row in routes['routes']
            if set(row['steps']) & MAP_STEPS.keys() and set(row['steps']) <= PRIMITIVES.keys()]


def mapping_view(problem, source):
    if problem in MODES:
        return f'(mappingView .{MODES[problem]})'
    return view(problem, source)


def compile_graph_map_routes(data, routes):
    return compile_exact(
        data, graph_map_routes(routes), NODES, PRIMITIVES,
        namespace='RegisteredGraphMapRoutes', location='GraphMap.RegisteredGraphMapRoutes',
        imports=('NPFormal.Hamiltonian.TypedGraphRoutes', 'NPFormal.GraphMap.GraphMapTables',
                 'NPFormal.GraphMap.OrderedGraphMap', 'NPFormal.GraphMap.BinaryPlanCompiler',
                 'NPFormal.GraphSubset.ResolvedSubsetCardinality'),
        views=mapping_view,
    )


if __name__ == '__main__':
    module, runner, names, _ = compile_graph_map_routes(registry(), route_registry())
    formal = Path(__file__).parent
    (formal/'NPFormal/GraphMap/RegisteredGraphMapRoutes.lean').write_text(module, encoding='utf-8')
    (formal/'GraphMapRouteFixtures.lean').write_text(runner, encoding='utf-8')
    print('Generated typed graph-mapping routes:', len(names))
