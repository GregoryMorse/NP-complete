"""Generate graph-subset route proofs using the shared Boolean and table endpoints."""

from pathlib import Path

from np.formal.generate_csp_routes import NODES as CSP_NODES, PRIMITIVES as CSP_STEPS, probe_view
from np.formal.generate_typed_routes import compile_exact
from np.registry import registry
from np.routing import route_registry


KINDS = {'independent-set': 'independent', 'vertex-cover': 'cover', 'clique': 'clique'}
SUBSET_STEPS = {
    f'V02-{source}-{target}':
        (source, target, 'subset_to_cnf', {'width_three': target == '3sat'},
         f'ResolvedSubsetCardinality.{adapter} .{kind}')
    for source, kind in KINDS.items()
    for target, adapter in (('sat', 'reduction'), ('3sat', 'three'))
}
PRIMITIVES = CSP_STEPS | SUBSET_STEPS
NODES = CSP_NODES | {source: f'(SubsetDuality.problem .{kind})' for source, kind in KINDS.items()}


def subset_routes(routes):
    return [row for row in routes['routes']
            if row['steps'][0] in SUBSET_STEPS and set(row['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if problem in KINDS:
        return f'(subsetView .{KINDS[problem]})'
    return probe_view(problem, source)


def compile_subset_routes(data, routes):
    return compile_exact(
        data, subset_routes(routes), NODES, PRIMITIVES,
        namespace='RegisteredSubsetRoutes', location='GraphSubset.RegisteredSubsetRoutes',
        imports=('NPFormal.CSP.TableTyping', 'NPFormal.Hamiltonian.TypedGraphRoutes',
                 'NPFormal.GraphSubset.ResolvedSubsetCardinality'),
        views=view,
    )


if __name__ == '__main__':
    module, runner, names, _ = compile_subset_routes(registry(), route_registry())
    formal = Path(__file__).parent
    (formal/'NPFormal/GraphSubset/RegisteredSubsetRoutes.lean').write_text(module, encoding='utf-8')
    (formal/'SubsetRouteFixtures.lean').write_text(runner, encoding='utf-8')
    print('Generated typed graph-subset routes:', len(names))
